"""Import closure of a Lean module over lean_cover, ported/ and the prebuilt packages; core (Init/Std/Lean/Lake) left out."""
import re, sys
import os
from pathlib import Path
LC = Path(__file__).resolve().parents[2]
PKG = Path(os.environ["LEAN_PKGS"])
roots = [LC, LC/"ported"] + [p for p in PKG.iterdir() if p.is_dir()]
CORE = ("Init", "Std", "Lean", "Lake")
def src(m):
    rel = Path(*m.split(".")).with_suffix(".lean")
    for r in roots:
        if (r/rel).exists(): return r/rel
    return None
pat = re.compile(r"^\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?([\w.«»']+)")
def imports(f):
    out = []; incom = False
    for line in f.read_text().splitlines():
        t = line.split("--")[0].strip()
        if incom:
            if "-/" in t: incom = False
            continue
        if t.startswith("/-"):
            incom = "-/" not in t[2:]; continue
        if not t or t.startswith("--") or t in ("module", "prelude"): continue
        mm = pat.match(line)
        if mm: out.append(mm.group(1)); continue
        break
    return out
seen, order, missing = set(), [], set()
def visit(m):
    if m in seen: return
    seen.add(m)
    if m.split(".")[0] in CORE: return
    f = src(m)
    if f is None: missing.add(m); return
    for i in imports(f): visit(i)
    order.append((m, str(f)))
for m in sys.argv[1:]: visit(m)
print(len(order), "modules; missing", sorted(missing)[:10])
from collections import Counter
print(Counter(m.split(".")[0] for m, _ in order))
Path(sys.argv[0]).with_name("closure.txt").write_text("".join(f"{m}\t{f}\n" for m, f in order))
