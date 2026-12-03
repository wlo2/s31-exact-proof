#!/usr/bin/env python3
"""Part 4, real boxes: run n31b's printer (`report`, the pinned engine as the replay builds it) on guard leaves of
merged class trees, and record each leaf's printed grid and rows with verify_band's verdict, for GuardTest.lean to
compare with bandOK; each leaf also appears with one tile swapped for another owned tile.  Each leaf is run from scratch on its full query (the replay's non-incremental path); a leaf
the engine closes is skipped.  Writes part4/real.txt in cases.txt's integer format.

Usage (from s31_marks): python3 -I lean_cover/part4/real_boxes.py runs/replay/cases.json N MASK...
"""
import json, os, sys, tempfile, time
from pathlib import Path
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"part3"))
from export import load_n31b  # noqa: E402


def main():
    cases_path, per, masks = Path(sys.argv[1]).resolve(), int(sys.argv[2]), sys.argv[3:]
    n = load_n31b()
    cases = json.load(open(cases_path))["cases"]
    table = (HERE.parent/"part2"/"initial-64").resolve()
    out, t0 = [], time.time()
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        sources, native = tmp/"source", tmp/"native"
        sources.mkdir(); native.mkdir()
        n.checked_sources(sources, (HERE.parent.parent/"third_party"/"mira").resolve())
        sys.path.insert(0, str(sources))
        os.chdir(sources)
        from verify_arc_lower import build
        build(native)
        n.diagnostic_program(native)
        for key in masks:
            mask, taken, closed = int(key, 16), 0, 0
            for b, settings, mode, path in n.tree_leaves(mask, cases[key]):
                if not isinstance(mode, tuple) or taken >= per:
                    continue
                _, axis, tiles = mode
                answer, state = n.run_native(native/"report", table, mask, list(settings), path, True)
                if answer is not None:
                    closed += 1
                    continue
                grid, boxes = state
                ok = bool(n.verify_band(grid, boxes, axis, list(tiles)))
                out.append((grid, axis, list(tiles), boxes, ok))
                # the same boxes with one tile swapped for another owned tile (usually not in the band)
                other = [t for t in sorted(boxes) if t not in tiles]
                swap = list(tiles[:5]) + [other[taken % len(other)]]
                out.append((grid, axis, swap, boxes, bool(n.verify_band(grid, boxes, axis, swap))))
                taken += 1
            print(key, "guard leaves printed", taken, "closed by the engine", closed, f"{time.time()-t0:.0f} s", flush=True)
    ints = [len(out)]
    for G, axis, tiles, boxes, ok in out:
        ints += [G, axis, len(tiles), *tiles, len(boxes)]
        for t, rows in boxes.items():
            ints += [t, len(rows)]
            for r in rows:
                ints += r
        ints.append(1 if ok else 0)
    (HERE/"real.txt").write_text(" ".join(map(str, ints)) + "\n")
    print("leaves", len(out), "verify_band accepts", sum(o[4] for o in out),
          "rows", sum(len(r) for o in out for r in o[3].values()), "grids", sorted({o[0] for o in out}))


if __name__ == "__main__":
    main()
