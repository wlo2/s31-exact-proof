#!/usr/bin/env python3
"""n31 adaptation (band guard, make_n31g.py; box form with BOX_SMAX, make_n31b.py) of de Winter's n20.py: 31 unit squares versus side CAP, with Bentz's 33-point red set (Fig. 2).

Research direction: Joost de Winter. AI author of this n=20 work: GPT6.2 Astra.
Geometry kernel: Mira Cult's n=18 project. Marks: Wolfram Bentz, Fig. 3.
Run with Python 3.10+ from a directory in which to save the proof archive.
The first run builds the case tree. Later runs can pass --cases and reuse it.
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from urllib.request import Request, urlopen
from zipfile import ZIP_DEFLATED, ZipFile

PIN = "78bec6aacebf304d942a9225e16c2f18165778ff"
URL = f"https://raw.githubusercontent.com/Mira-Cult/math/{PIN}/notes/geometry/unit-square-packing-18/replay/"
BLOBS = {
    "adaptive_angles.py": "44f0dfe4248bc86855eb9aeb7b1b1e3ddeeeb4f6",
    "angle_split_variant.py": "e3a503d27f167bbfacf2c52c1bea6c6748ddf62a",
    "arc_pair_variant.py": "ebb64ae8009e1b694b8879280427abdbe662d22f",
    "check_stabs.py": "917281b7e47f0feac7dc3037314d25e486972819",
    "check_wall.py": "6773a2f7e716d6e7c7520d149719b0168e4616d1",
    "edgeclip.py": "9c32df6578c37b81dc889e153a622d980f029746",
    "export_lattice.py": "57a28a0d5e490f582d0f22236c605cba471ce169",
    "export_native.py": "2f1e99878c72881b9d081a372b05b0dc0fcfc686",
    "lattice_kernel.cpp": "ca71fde2d725b3b12d6036d5d7d2526f51b44571",
    "nearest_init.py": "7d4b9f1bcc72fce729063409676bd3c9fe6b9283",
    "nearest_rack.py": "b8150bb2a008f1944ded967d65f472806cc32329",
    "pair_variant.py": "20a40fb3a46595441d4a837ce0516b39d8813a40",
    "rack_lattice_input.py": "9fcb3358425fb02bb475fd097c38fbd4b028ab07",
    "ragged_half_angles.inc": "013bd20ebab238f24d412ac457db69ddb27ac8e8",
    "short_facets.py": "6d14e14dbf85a8cb61da4a3538dc13146f408f44",
    "split_variant.py": "d878eb7c229fe3ff76d42ba2a14bba260083a2e3",
    "verify_arc_lower.py": "348e679e7e0187457c85c17a4867ca9895d7dab6",
    "verify_exit_lower.py": "dafd9efbceb81a3943c9d3029b2e582b959431db",
    "verify_nearest_lower.py": "1b43a0ca8ecc615ddc5680b8e0592ffb158ff51b",
    "verify_rack_angle.py": "fb33b935fbfb7a0a15fad0b97a7f7c65de372301"
}
SIDE = F(os.environ["CAP"])
BOX_SMAX = F(os.environ["BOX_SMAX"]) if os.environ.get("BOX_SMAX") else None
BOX_OWN = os.environ.get("BOX_OWN", "closed")   # closed: owned mark in the closed unit square; smax: in the box
assert BOX_OWN in ("closed", "smax")
assert BOX_SMAX is None or (SIDE == 6 and 1 < BOX_SMAX < F(101, 100))
MAX_PATH = 32 if BOX_SMAX is None else 64   # cuts per branch; the native engine reads a path of any length
SPEC = dict(cap=os.environ["CAP"], scale=40, rows="7/8+(17/20)(i-1), i=1..6; 5,6,5,6,5,6 points",
            marks=33, erosion=os.environ.get("EROSION","1/100000"), depth=int(os.environ.get("DEPTH","18")),
            symmetry="x-reflection", **({"box_smax": os.environ["BOX_SMAX"], "box_own": os.environ.get("BOX_OWN", "closed")} if os.environ.get("BOX_SMAX") else {}))
SIZE = 33
REPLAY_PARTS = os.environ.get("REPLAY_PARTS")              # resumable replay: a directory of per-class results
REPLAY_END = float(os.environ.get("REPLAY_END", "inf"))         # epoch seconds: start no class that would end later
REPLAY_RATE = float(os.environ.get("REPLAY_RATE", "0.07"))      # seconds per tree node per worker, until measured
REPLAY_BLOCK = int(os.environ.get("REPLAY_BLOCK", "20000"))     # tree nodes per block of a class's resumable replay; 0: whole classes
SIDE_KEY = str(SIDE) + ("" if BOX_SMAX is None else " box " + BOX_OWN + " " + str(BOX_SMAX))   # progress records
N = 31

def marks(spec):
    lam = F(spec["cap"])/6
    pts = set()
    for i in range(1, 7):
        y = F(7,8) + F(17,20)*(i-1)
        xs = [F(k) for k in range(1,6)] if i % 2 else [F(2*k-1,2) for k in range(1,7)]
        pts.update((lam*x, lam*y) for x in xs)
    assert len(pts) == 33
    return sorted(pts)

def owners(mask):
    return [i for i in range(SIZE) if mask >> i & 1]

def classes():
    points = marks(SPEC)
    assert len(points) == SIZE
    perm = [[points.index((SIDE-x if rx else x, y))
             for x, y in points] for rx in range(2)]
    assert len({tuple(g) for g in perm}) == 2
    unassigned = set(combinations(range(SIZE), 2))
    result, complete = [], set()
    for pair in sorted(unassigned):
        if pair in complete:
            continue
        orbit = {tuple(sorted(g[i] for i in pair)) for g in perm}
        assert not (orbit & complete)
        complete.update(orbit)
        result.append((1 << SIZE)-1-sum(1 << i for i in pair))
    assert complete == unassigned and len(complete) == 528
    return sorted(result)

def checked_sources(target, offline):
    def copy(item):
        name, expected = item
        if offline:
            data = (offline/name).read_bytes()
        else:
            request = Request(URL+name, headers={"User-Agent": "n20-proof-replay"})
            with urlopen(request, timeout=90) as response:
                data = response.read()
        blob = b"blob " + str(len(data)).encode("ascii") + b"\0" + data
        if hashlib.sha1(blob).hexdigest() != expected:
            raise ValueError("Source differs from the pinned Git blob: " + name)
        (target/name).write_bytes(data)
    with ThreadPoolExecutor(5) as pool:
        list(pool.map(copy, BLOBS.items()))

def candidates(state, base_bins):
    fine_grid, boxes = state
    ranked = []
    for tile, rows in boxes.items():
        tw = tile_windows(fine_grid, rows)                 # min and max of columns (1,2), (3,4), (0,0), cached
        for axis, (lower, upper) in enumerate((tw[2], tw[3], tw[4])):
            if axis == 2:
                lower = lower*base_bins//fine_grid
                upper = ((upper+1)*base_bins+fine_grid-1)//fine_grid
                midpoint = (lower+upper)//2
                if not lower < midpoint < upper:
                    continue
                rank = min((upper-lower)/base_bins, .55)*.6
            else:
                if upper-lower < 1000:
                    continue
                midpoint = (lower+upper)//2
                rank = (upper-lower)/1_000_000
            ranked.append((rank, (tile, 2*axis, midpoint)))
    return [cut for _,cut in sorted(ranked, reverse=True)]

def diagnostic_program(native):
    # Read-only instrumentation exports outer boxes only to choose candidate cuts.
    # The final proof always invokes the original executable without this patch.
    source = (native/"r.cc").read_text()
    before = "int main(int ac,char**av)"
    report = r"""
void n20_boxes(const Engine &e, const vector<int> &O) {
  cout << "BOX " << e.rows[0].gi << " " << O.size() << '\n';
  for(int j:O) {
    cout << j;
    for(int k=0;k<e.B;k++) if(!e.init[k][j].empty()) {
      auto a=bbox(e.init[k][j]);
      cout << " " << e.rows[k].ki << " " << a.l << " " << a.r << " " << a.b << " " << a.t;
    }
    cout << '\n';
  }
}
"""
    changes = [(before,report+before),
               ("if(!fine(e,O,F,L)){cout","if(!fine(e,O,F,L)){n20_boxes(e,O);cout"),
               ('cout<<(rc?"F":"OPEN")','if(!rc)n20_boxes(e,O);cout<<(rc?"F":"OPEN")')]
    for old,new in changes:
        assert source.count(old) == 1
        source = source.replace(old,new)
    path = native/"n20_report.cc"
    path.write_text(source)
    subprocess.run(["g++","-O3","-std=c++17",str(path),"-o",str(native/"report")],check=True)
    fast_program(native, source)   # search-only build, see FAST_ENGINE

def parse_boxes(lines):
    tag, grid, count = lines[0].split()
    assert tag == "BOX" and len(lines) == int(count)+1
    result = {}
    for line in lines[1:]:
        i,*values = map(int,line.split())
        assert len(values) and len(values)%5 == 0
        result[i] = [values[p:p+5] for p in range(0,len(values),5)]
    return int(grid), result

def input_line(mask, settings, path):
    return " ".join(map(str,[*settings,N,*owners(mask),*[j for cut in path for j in cut]]))+"\n"

def run_native(program, table, mask, settings, path=(), report=False):
    lines = subprocess.check_output(engine_argv(program,table),
        input=input_line(mask,settings,path),text=True).splitlines()
    stage, reason, who, step, bins = lines[-1].split()
    if stage == "OPEN":
        assert reason == "0"
        return None, parse_boxes(lines[:-1]) if report else None
    assert stage in ("C","F") and reason in ("1","2") and int(who) in owners(mask)
    assert 0 <= int(step) < (settings[0] if stage == "C" else settings[3])
    return (stage,int(reason),int(who),int(step),int(bins)), None


SQRT2M1_HALF_LOW = F(207106, 10**6)          # < (sqrt 2 - 1)/2 = 0.2071067...
assert (2*SQRT2M1_HALF_LOW + 1)**2 < 2

@lru_cache(maxsize=None)
def chord_floor(grid, k):
    """floor(10^6 * min h) over the angle bin tan(theta/2) in [k/grid, (k+1)/grid], h = (1 + w - w^2)/2."""
    assert type(grid) is int and type(k) is int and 0 <= k < grid
    t0, t1 = F(k, grid), F(k+1, grid)
    below = lambda t: (t+1)**2 < 2           # t < sqrt 2 - 1, where w(t) peaks; w rises before, falls after
    if below(t1):
        t = t1
    elif not below(t0):
        t = t0
    else:
        return (SQRT2M1_HALF_LOW*10**6).__floor__()
    w = (1 - t*t + 2*t)/(1 + t*t)
    return ((1 + w - w*w)/2*10**6).__floor__()

from bisect import bisect_right as _bisect_right
from operator import add as _op_add, sub as _op_sub

@lru_cache(maxsize=None)
def chord_table(grid):
    """chord_floor(grid, k) for every bin k (search side; the replay's verify_band calls chord_floor itself)."""
    return tuple(chord_floor(grid, k) for k in range(grid))

_TILE_WIN = {}
def tile_windows(grid, rows):
    """One pass over a tile's rows [bin, xl, xr, yb, yt]: its chord windows on axis 0 and on axis 1, as band_ends
    gave them, then its outer x range, y range and bin range.  Cached by the identity of the rows list; the entry keeps the
    list alive, so its id cannot be reused while cached.  Rows lists are never changed in place (apply_cut copies)."""
    e = _TILE_WIN.get(id(rows))
    if e is not None and e[0] is rows and e[1] == grid:
        return e[2]
    ks, xl, xr, yb, yt = zip(*rows)          # ValueError on an empty tile, as max() of nothing was before
    assert 0 <= min(ks) and max(ks) < grid
    cf = chord_table(grid)
    h = [cf[k] for k in ks]
    out = ((max(map(_op_sub, xr, h)), min(map(_op_add, xl, h))),
           (max(map(_op_sub, yt, h)), min(map(_op_add, yb, h))),
           (min(xl), max(xr)), (min(yb), max(yt)), (min(ks), max(ks)))
    if len(_TILE_WIN) >= 4000:
        _TILE_WIN.clear()
    _TILE_WIN[id(rows)] = (rows, grid, out)
    return out

def band_ends(grid, rows, axis):
    return tile_windows(grid, rows)[axis]

def band_axis(grid, boxes, axis):
    """The largest set of tiles that one line on this axis meets within chord depth, as (size, sorted tiles): the
    first tile end u_i, in the boxes' order, where the most windows are open, i.e. the most j with u_j <= u_i < d_j.
    That count is #{u_j <= u_i} - #{max(u_j, d_j) <= u_i} (a window with u_j > d_j is empty), from two sorted lists."""
    ends = [(t, tile_windows(grid, rows)[axis]) for t, rows in boxes.items()]
    us = sorted(u for _, (u, d) in ends)
    ms = sorted(u if u > d else d for _, (u, d) in ends)
    best_n, best_u = 0, None
    for _, (ui, _) in ends:
        c = _bisect_right(us, ui) - _bisect_right(ms, ui)
        if c > best_n:
            best_n, best_u = c, ui
    if not best_n:
        return (0, [])
    s = sorted(j for j, (uj, dj) in ends if uj <= best_u < dj)
    assert len(s) == best_n
    return (best_n, s)

def band_profile(state):
    """For each axis, the largest set of tiles that one line meets within chord depth, as (size, tiles)."""
    grid, boxes = state
    return [band_axis(grid, boxes, axis) for axis in (0, 1)]

def band_guard(state):
    if SIDE >= 6 and BOX_SMAX is None:
        return None
    grid, boxes = state
    for axis in (0, 1):                      # axis 1 is not needed once axis 0 fires
        size, tiles = band_axis(grid, boxes, axis)
        if size >= 6:
            return axis, tiles[:6]
    return None

def verify_band(grid, boxes, axis, tiles):
    """Replay check, written apart from the search: one line strictly inside every chord window."""
    assert (SIDE < 6 or BOX_SMAX is not None) and axis in (0, 1) and len(set(tiles)) == 6
    lo, hi = (1, 2) if axis == 0 else (3, 4)
    tops, bottoms = [], []
    for t in tiles:
        assert boxes[t]
        for r in boxes[t]:
            assert len(r) == 5 and 0 <= r[0] < grid and r[1] <= r[2] and r[3] <= r[4]
            h = chord_floor(grid, r[0])
            tops.append(r[hi] - h)
            bottoms.append(r[lo] + h)
    return max(tops) < min(bottoms)

def branch_stats(state):
    grid, boxes = state
    prof = band_profile(state)
    local = [sum(1 for rows in boxes.values() if (lambda e: e[0] < e[1])(band_ends(grid, rows, a)))
             for a in (0, 1)]
    spread = [round(max(r[2] for r in rows) - min(r[1] for r in rows)) for rows in boxes.values()]
    spready = [round(max(r[4] for r in rows) - min(r[3] for r in rows)) for rows in boxes.values()]
    return dict(grid=grid, band=[p[0] for p in prof], band_tiles=[p[1] for p in prof], localized=local,
                live_bins=sum(len(r) for r in boxes.values()),
                median_spread_um=[sorted(spread)[len(spread)//2], sorted(spready)[len(spready)//2]])

class ClassTimeout(ValueError):
    pass

PHASES = [(32,(12,2,16,1),0), (48,(32,3,32,5),0),
          (64,(90,6,128,36),1), (96,(170,8,512,70),1)]

def search_case(mask, native, tables, record=None):
    import time as _t
    limit = float(os.environ.get("CLASS_SECONDS", "0"))
    deadline = _t.monotonic() + limit if limit > 0 else None
    for bins,settings,mode in PHASES:
        answer,_ = run_native(native/f"verify{mode}",tables[bins],mask,settings)
        if answer:
            return {"tree":{"end":[bins,settings,mode]}}
    bins, settings = 64, (70,4,128,24)
    leaf = {"end":[bins,settings,1]}
    @lru_cache(maxsize=512)
    def diagnose(path):
        return run_native(native/"report",tables[bins],mask,settings,path,True)
    def closed(answer, state, pars):
        if answer:
            return {"end":[bins,list(pars),1]}
        g = band_guard(state)
        return {"guard":[bins,list(pars),g[0],g[1]]} if g else None
    def find(path, depth):
        if deadline and _t.monotonic() > deadline:
            raise ClassTimeout(f"time cap {mask:x}")
        answer, state = diagnose(path)
        done = closed(answer, state, settings)
        if done:
            return done
        if record is not None and len(record) < 1000:
            record.append(dict(path=[list(c) for c in path], depth=depth, **branch_stats(state)))
        if depth >= 8:
            slow = (170,8,512,75)
            answer, sstate = run_native(native/"report",tables[bins],mask,slow,path,True)
            done = closed(answer, sstate, slow)
            if done is None and record is not None and len(record) < 1200:
                record.append(dict(path=[list(c) for c in path], depth=depth, slow=True, **branch_stats(sstate)))
            return done
        options = candidates(state,bins)[:36]
        def probe(cut):
            tile,axis,value = cut
            choices, severity, remaining = [], 0.0, 0
            for direction in (axis,axis+1):
                branch = path+((tile,direction,value),)
                verdict, box = diagnose(branch)
                shut = closed(verdict, box, settings)
                choices.append((branch,shut))
                if shut is None:
                    remaining += 1
                    severity += sum(len(r) for r in box[1].values())/box[0]+len(candidates(box,bins))/100
            return (remaining,severity),cut,choices
        trials=[]
        for start in range(0,len(options),4):
            trials.extend(probe(cut) for cut in options[start:start+4])
            score = min(row[0][0] for row in trials)
            if score == 0 or (score == 1 and start>=8):
                break
        for _, cut, choices in sorted(trials,key=lambda entry:entry[0]):
            children = []
            for branch,shut in choices:
                tree = shut if shut else find(branch,depth+1)
                if tree is None:
                    break
                children.append(tree)
            if len(children) == 2:
                return {"cut":cut,"children":children}
        return None
    tree = find((),0)
    if tree is None:
        raise ValueError(f"Unresolved class {mask:x}")
    return {"tree":tree, "angle_grid":bins}

def orient(t):
    den=1+t*t
    return (1-t*t)/den, 2*t/den

def crop(poly, y, above):
    result=[]
    for left,right in zip(poly,poly[1:]+poly[:1]):
        a=left[1]>=y if above else left[1]<=y
        b=right[1]>=y if above else right[1]<=y
        if a:
            result.append(left)
        if a!=b:
            portion=(y-left[1])/(right[1]-left[1])
            result.append((left[0]+portion*(right[0]-left[0]),y))
    return result

def covers_angle_strip(lo, hi):
    c,s=orient((lo+hi)/2)
    ends=[orient(lo),orient(hi)]
    agreement=[(c*u+s*v,abs(c*v-s*u)) for u,v in ends]
    assert all(dot>cross for dot,cross in agreement)
    half=(1-F(SPEC["erosion"]))/(2*max(dot+cross for dot,cross in agreement))
    inset=min(u+v for u,v in ends)/2
    right=SIDE-inset
    def rotate(x,y):
        return c*x+s*y,c*y-s*x
    rect=[rotate(x,y) for x,y in ((inset,inset),(right,inset),(right,right),(inset,right))]
    sites=[rotate(x,y) for x,y in marks(SPEC)]
    ymin=min(y for x,y in rect)
    ymax=max(y for x,y in rect)
    events=sorted({ymin,ymax}|{y+d for x,y in sites for d in (-half,half) if ymin<y+d<ymax})
    for low,high in zip(events,events[1:]):
        section=crop(crop(rect,low,True),high,False)
        if not section:
            continue
        xleft=min(x for x,y in section)
        xright=max(x for x,y in section)
        ranges=sorted((x-half,x+half) for x,y in sites if y-half<=low and high<=y+half)
        for left,right in ranges:
            if left>xleft:
                break
            xleft=max(xleft,right)
            if xleft>=xright:
                break
        if xleft<xright:
            return False
    return True

def horizontal_cover():
    # The tangent of the half-angle parameterizes every orientation.
    # Reflection reduces the angle to [0,pi/4]. The endpoint below exceeds tan(pi/8).
    end=F(5,12)
    assert (1+end)**2>2
    done=[]
    def visit(lo,hi,depth):
        if covers_angle_strip(lo,hi):
            done.append((lo,hi))
            return
        if depth==22:
            raise ValueError("Uncovered continuous range of tile orientations")
        mid=(lo+hi)/2
        visit(lo,mid,depth+1)
        visit(mid,hi,depth+1)
    for i in range(3):
        visit(i*end/3,(i+1)*end/3,0)
    assert done[0][0]==0 and done[-1][1]==end
    assert all(a[1]==b[0] for a,b in zip(done,done[1:]))
    return [(str(lo),str(hi)) for lo,hi in done]

def tree_leaves(mask, entry):
    grid = entry.get("angle_grid")
    valid_bins = {32,48,64,96}
    def settings_ok(settings):
        assert len(settings) == 4 and all(type(i) is int for i in settings)
        nr,f,limit,fr = settings
        assert 1<=nr<=1000 and 2<=f<=64 and 4<=limit<=1024 and 1<=fr<=1000
    def walk(tree, path):
        assert isinstance(tree,dict)
        if set(tree) == {"end"}:
            b,settings,mode = tree["end"]
            assert type(b) is int and b in valid_bins and mode in (0,1)
            assert grid is None or grid == b
            settings_ok(settings)
            yield (b,settings,mode,path)
            return
        if set(tree) == {"guard"}:
            b,settings,axis,tiles = tree["guard"]
            assert type(b) is int and b == 64 and grid == b
            settings_ok(settings)
            assert axis in (0,1) and len(tiles) == 6 and len(set(tiles)) == 6
            assert all(type(t) is int and t in owners(mask) for t in tiles)
            yield (b,settings,("guard",axis,tuple(tiles)),path)
            return
        if set(tree) == {"pigeon"}:                      # pigeonhole band guard (n31b, GUARD_PIGEON)
            b,settings,axis,lines,tiles,*split = tree["pigeon"]
            assert type(b) is int and b == 64 and grid == b
            settings_ok(settings)
            assert axis in (0,1) and 1 <= len(lines) <= 6 and all(type(l) is int for l in lines)
            assert len(set(tiles)) == len(tiles) and all(type(t) is int and t in owners(mask) for t in tiles)
            assert len(tiles) > 5*len(lines) and split in ([], ) or len(split) == 2
            yield (b,settings,("pigeon",axis,json.dumps([lines,tiles,*split])),path)
            return
        assert set(tree) == {"cut","children"} and len(tree["children"]) == 2 and len(path)<MAX_PATH
        tile,axis,v = tree["cut"]
        assert all(type(i) is int for i in (tile,axis,v))
        assert tile in owners(mask) and axis in (0,2,4)
        if axis == 4:
            assert grid in valid_bins and 0<v<grid
        else:
            assert 0<=v<=SIDE*1_000_000
        for bit,child in enumerate(tree["children"]):
            yield from walk(child,path+((tile,axis+bit,v),))
    assert set(entry) - {"engine","symmetry"} in ({"tree"},{"tree","angle_grid"})
    sym = entry.get("symmetry")
    assert sym is None or (grid is not None and list(sym) == list(mirror_cut(mask) or ())), ("bad mirror cut",hex(mask))
    eng = entry.get("engine")
    assert eng is None or (set(eng) == {"kind","child_rounds"} and eng["kind"] == "inc"
                           and type(eng["child_rounds"]) is int and 1 <= eng["child_rounds"] <= 1000)
    yield from walk(entry["tree"],(tuple(entry["symmetry"]),) if entry.get("symmetry") else ())

def feasible_control():
    points = marks(SPEC)
    chosen = []
    for i,j in product(range(5),repeat=2):
        x,y = F(3,4)+i*F(11,10), F(3,4)+j*F(11,10)
        assert min(x,y)>=F(1,2) and max(x,y)+F(1,2)<SIDE
        ds = [max(abs(a-x),abs(b-y)) for a,b in points]
        assert min(ds)<F(1,2)
        chosen.append(ds.index(min(ds)))
    assert len(set(chosen))==25
    return sorted(chosen)

class ReplayTraces:
    """The rows of a resumable replay's final run, read back class by class from REPLAY_PARTS in sorted mask order,
    which is the order of sorted(rows): every row starts with its class's mask, and each class's rows were saved
    sorted.  It holds one class's rows at a time, so the final run needs memory for the trees only
    (S31_EXACT_ROUTE.md section 26).  summary() counts and hashes the rows, and write_indented() writes
    n31_verdicts.json from them, with the same values and bytes as the list replay() builds otherwise."""
    def __init__(self, parts, masks):
        self.parts, self.masks, self.n = Path(parts), list(masks), 0
        for m in self.masks:
            with open(self.parts/f"{m}.json") as fh:
                self.n += json.loads(fh.readline())["leaves"]
    def __len__(self):
        return self.n
    def __iter__(self):
        for m in self.masks:
            with open(self.parts/f"{m}.json") as fh:
                fh.readline()
                yield from json.loads(fh.readline())
    def summary(self):
        """(counts, verdict hash, rows, guard rows), as replay() computes them from its list.  The hash is that of
        json.dumps(rows, separators=(",", ":")), fed row by row."""
        counts, h, n, guard = Counter(), hashlib.sha256(b"["), 0, 0
        for row in self:
            counts[row[2]+str(row[3])] += 1
            guard += row[2] == "G"
            h.update((b"," if n else b"") + json.dumps(row, separators=(",", ":")).encode())
            n += 1
        h.update(b"]")
        assert n == self.n, ("replay parts changed while read", n, self.n)
        return counts, h.hexdigest(), n, guard
    def write_indented(self, fh):
        """fh.write(json.dumps(rows, indent=1)), row by row: a row at indent level 1 is its level-0 text with one
        more space after every newline (JSON strings hold no raw newlines)."""
        first = True
        for row in self:
            fh.write(("[\n " if first else ",\n ") + json.dumps(row, indent=1).replace("\n", "\n "))
            first = False
        fh.write("[]" if first else "\n]")

def replay_by_class(cases, reps, inc_classes, check, native, tables, jobs, complete):
    """Resumable replay (REPLAY_PARTS=dir): replay()'s checks, unchanged, run class by class instead of in two pools.
    A class's sorted results go to dir/<mask>.json under a key: SHA-256 of this script, of every program in the
    native directory, of the tables and of the class's entry.  A later run takes the results whose key matches and
    replays the other classes, so a stopped run loses only the blocks it was running.  An incremental class of more
    than REPLAY_BLOCK nodes is replayed in blocks of consecutive leaves of its tree order, each saved to
    dir/blocks/<mask>.<a>-<b>.json under a key that also names the block (S31_EXACT_ROUTE.md section 38); when its last
    block is saved, the class's rows are checked to be exactly the tree's leaves and written to dir/<mask>.json, the
    same file a whole-class replay writes.  Heaviest classes first; no block starts that would end after REPLAY_END at
    the measured rate.  Once every class has its results, the traces returned are the rows replay() computes, sorted
    the same way, so verdict_sha256 does not change.  A class whose check fails is written to dir/<mask>.failed and the
    others go on.  Blocks that do not join to the tree's leaves are set aside (.bad) and the class is replayed on the
    next run, without a .failed file: they are a storage fault, not the tree's.  Exit 4 while classes are left (or when only some classes were given), 5 if a class failed."""
    import threading, time, traceback
    parts = Path(REPLAY_PARTS)
    blocks_dir = parts/"blocks"
    blocks_dir.mkdir(parents=True, exist_ok=True)
    h = hashlib.sha256(Path(__file__).read_bytes())
    for f in sorted(p for p in Path(native).iterdir() if p.is_file()):
        h.update(f.name.encode() + b"\0" + f.read_bytes())
    for b in sorted(tables):
        h.update(str(b).encode() + b"\0" + Path(tables[b]).read_bytes())
    program = h.hexdigest()
    masks = [format(m, "x") for m in reps]
    keys = {m: hashlib.sha256((program + json.dumps(cases[m], sort_keys=True, separators=(",", ":"))).encode()).hexdigest()
            for m in masks}
    def nodes(m):
        n, stack = 0, [cases[m]["tree"]]
        while stack:
            t = stack.pop(); n += 1
            if "cut" in t:
                stack += t["children"]
        return n
    def read_head(f):
        try:
            with open(f) as fh:
                return json.loads(fh.readline())
        except (FileNotFoundError, ValueError):
            return {}
    def saved(m):
        return read_head(parts/f"{m}.json").get("key") == keys[m]
    count = {m: nodes(m) for m in masks}
    cost = {m: count[m] if m in inc_classes else 1.7*(count[m] + 1) for m in masks}   # a from-scratch leaf costs about 3.4 incremental nodes
    def spans(m):
        """The class's blocks, as leaf spans of its tree order (a binary tree of n nodes has (n + 1)/2 leaves), or
        [None] for a whole-class replay."""
        L, k = (count[m] + 1)//2, -(-count[m]//REPLAY_BLOCK) if REPLAY_BLOCK > 0 else 1
        return [None] if m not in inc_classes or k <= 1 else [(L*i//k, L*(i + 1)//k) for i in range(k)]
    def block_file(m, span):
        return blocks_dir/f"{m}.{span[0]}-{span[1]}.json"
    def block_key(m, span):
        return hashlib.sha256(f"{keys[m]} {span[0]}-{span[1]}".encode()).hexdigest()
    def block_saved(m, span):
        d = read_head(block_file(m, span))
        return d.get("key") == block_key(m, span) and d.get("leaves") == span[1] - span[0]
    def temp_of(f):
        return f.with_name(f".{f.name}.{os.getpid()}.{threading.get_ident()}")
    def write_rows(f, head, rows):
        with open(temp_of(f), "w") as fh:
            fh.write(json.dumps(head) + "\n")
            fh.write(json.dumps(rows, separators=(",", ":")) + "\n")
        os.replace(temp_of(f), f)
    def assemble(m):
        """Join a split class's blocks into its class file, reading one block at a time.  The rows, in block order, must
        have exactly the tree's leaf paths in tree order, which is also the sorted order of the rows (a child's cut
        differs from its sibling's in the second entry, 0 before 1), so the file is the one a whole-class replay
        writes, except for its seconds."""
        all_spans, out, n = spans(m), parts/f"{m}.json", (count[m] + 1)//2
        heads = [read_head(block_file(m, s)) for s in all_spans]
        assert all(d.get("key") == block_key(m, s) and d["leaves"] == s[1] - s[0] for d, s in zip(heads, all_spans)), ("block missing", m)
        assert sum(d["leaves"] for d in heads) == n, ("blocks do not add up to the tree's leaves", m)
        secs = sum(d["seconds"] for d in heads)
        tree, prev, first = tree_leaves(int(m, 16), cases[m]), None, True
        try:
            with open(temp_of(out), "w") as fh:
                fh.write(json.dumps(dict(mask=m, key=keys[m], leaves=n, cost=cost[m], seconds=round(secs, 1))) + "\n[")
                for s in all_spans:
                    with open(block_file(m, s)) as bh:
                        bh.readline()
                        rows = json.loads(bh.readline())
                    assert len(rows) == s[1] - s[0], ("block file cut short", m, s)
                    for r in rows:
                        _, _, _, path = next(tree)
                        assert r[0] == m and r[1] == [list(c) for c in path] and (prev is None or prev < r[1]), \
                            ("blocks do not cover the tree's leaves", m, r[1])
                        prev = r[1]
                        fh.write(("" if first else ",") + json.dumps(r, separators=(",", ":")))
                        first = False
                assert next(tree, None) is None, ("blocks end before the tree", m)
                fh.write("]\n")
            os.replace(temp_of(out), out)
        finally:
            temp_of(out).unlink(missing_ok=True)
        (parts/f"{m}.failed").unlink(missing_ok=True)
        for s in all_spans:
            block_file(m, s).unlink()
        return n, secs
    order = sorted((m for m in masks if not saved(m)), key=lambda m: (-cost[m], m))
    lock, done, failed, ran = threading.Lock(), [0.0, 0.0], [], []
    queue = [(m, s) for m in order for s in spans(m) if s is None or not block_saved(m, s)]
    left = Counter(m for m, _ in queue)
    share = lambda m, s: cost[m] if s is None else cost[m]*(s[1] - s[0])/((count[m] + 1)//2)
    print(f"REPLAY PARTS {parts}: {len(masks) - len(order)} of {len(masks)} classes have results, {len(order)} to replay"
          f" ({len(queue)} blocks of at most {REPLAY_BLOCK} nodes), program {program[:16]}", flush=True)
    def fail(m):
        (parts/f"{m}.failed").write_text(traceback.format_exc())
        with lock:
            if m not in failed:
                failed.append(m)
            queue[:] = [j for j in queue if j[0] != m]
        print("REPLAY FAILED", m, traceback.format_exc().strip().splitlines()[-1], flush=True)
    def finish(m):
        try:
            n, secs = assemble(m)
        except Exception:                # a block file is wrong (storage, not the tree): set the class's blocks aside and replay it again
            print("REPLAY BLOCKS SET ASIDE", m, traceback.format_exc().strip().splitlines()[-1], flush=True)
            for s in spans(m):
                f = block_file(m, s)
                if f.exists():
                    f.rename(f.with_name(f.name + ".bad"))
            return
        with lock:
            ran.append(m)
            todo = len({j[0] for j in queue})
        print(f"REPLAYED {m} {n} leaves {secs:.0f} s in blocks ({len(ran)} this run, {todo} classes queued)", flush=True)
    for m in order:                     # every block already saved (a run stopped before the assembly): no job is left for it
        if m not in left:
            finish(m)
    def worker():
        while True:
            with lock:
                rate = done[1]/done[0] if done[0] >= 20000 else REPLAY_RATE
                pick = next((j for j in queue if time.time() + rate*share(*j) <= REPLAY_END), None)
                if pick is None:
                    return
                queue.remove(pick)
            m, span = pick
            t0 = time.time()
            try:
                if m in inc_classes:
                    rows = inc_replay_class(int(m, 16), cases[m], native, tables, span)
                else:
                    rows = [check((int(m, 16), b, pars, mode, path))
                            for b, pars, mode, path in tree_leaves(int(m, 16), cases[m])]
            except Exception:
                fail(m)
                continue
            rows.sort()
            secs = time.time() - t0
            if span is None:
                write_rows(parts/f"{m}.json", dict(mask=m, key=keys[m], leaves=len(rows), cost=cost[m], seconds=round(secs, 1)), rows)
                (parts/f"{m}.failed").unlink(missing_ok=True)
            else:
                write_rows(block_file(m, span), dict(mask=m, key=block_key(m, span), span=list(span), leaves=len(rows),
                                                     seconds=round(secs, 1)), rows)
            with lock:
                done[0] += share(m, span); done[1] += secs
                left[m] -= 1
                last, blocks_left = left[m] == 0 and m not in failed, len(queue)
                if span is None:
                    ran.append(m)
                todo = len({j[0] for j in queue})
            if span is None:
                print(f"REPLAYED {m} {len(rows)} leaves {secs:.0f} s ({len(ran)} this run, {todo} classes queued)", flush=True)
            else:
                print(f"BLOCK {m} {span[0]}-{span[1]} {len(rows)} leaves {secs:.0f} s ({left[m]} blocks of the class left, {blocks_left} queued)", flush=True)
                if last:
                    finish(m)
    threads = [threading.Thread(target=worker) for _ in range(jobs)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    missing = [m for m in masks if not saved(m)]
    print(f"REPLAY PARTS {parts}: {len(masks) - len(missing)} of {len(masks)} classes have results ({len(ran)} replayed"
          f" this run, {len(failed)} failed {failed}), {len(missing)} left", flush=True)
    if failed:
        sys.exit(5)
    if missing or not complete:
        print("REPLAY PARTIAL: no certificate until every class has its results; run again to continue", flush=True)
        sys.exit(4)
    return ReplayTraces(parts, sorted(masks)), dict(directory=str(parts), classes=len(masks), loaded=len(masks) - len(ran), replayed=len(ran),
                        program_sha256=program)

def replay(cases, native, tables, jobs):
    reps = classes()
    complete = set(cases) == {format(m,"x") for m in reps}
    assert complete or (REPLAY_PARTS and set(cases) <= {format(m,"x") for m in reps}), "replay needs every class"
    reps = [m for m in reps if format(m,"x") in cases]
    inc_classes = {f"{m:x}": cases[f"{m:x}"]["engine"]["child_rounds"] for m in reps if "engine" in cases[f"{m:x}"]}
    mirror_classes = {f"{m:x}": cases[f"{m:x}"]["symmetry"] for m in reps if "symmetry" in cases[f"{m:x}"]}
    leaves = [(m,b,pars,mode,path) for m in reps if f"{m:x}" not in inc_classes
              for b,pars,mode,path in tree_leaves(m,cases[f"{m:x}"])]
    def check(job):
        m,b,pars,mode,path = job
        if isinstance(mode,tuple) and mode[0] == "pigeon":
            answer,state = run_native(native/"report",tables[b],m,pars,path,True)
            assert answer is None and state is not None, ("Pigeon leaf not open",hex(m),path)
            grid,boxes = state
            lines,tiles,*split = json.loads(mode[2])
            assert grid % b == 0 and set(tiles) <= set(boxes)
            assert verify_pigeon(grid,boxes,mode[1],lines,tiles,split), ("Pigeonhole guard fails",hex(m),path)
            return [format(m,"x"),[list(cut) for cut in path],"P",mode[1],len(tiles),grid]
        if isinstance(mode,tuple):
            _,axis,tiles = mode
            answer,state = run_native(native/"report",tables[b],m,pars,path,True)
            assert answer is None and state is not None, ("Guard leaf not open",hex(m),path)
            grid,boxes = state
            assert grid % b == 0 and set(tiles) <= set(boxes)
            assert verify_band(grid,boxes,axis,tiles), ("Band guard fails",hex(m),path)
            return [format(m,"x"),[list(cut) for cut in path],"G",axis,list(tiles),grid]
        answer,_ = run_native(native/f"verify{mode}",tables[b],m,pars,path)
        assert answer, ("Unresolved",hex(m),path)
        stage,rc,tile,iteration,reported_bins = answer
        assert (reported_bins == b if stage=="C" else 2<=reported_bins<=pars[2])
        return [format(m,"x"),[list(cut) for cut in path],stage,rc,tile,iteration,reported_bins]
    if REPLAY_PARTS:
        traces, resumed = replay_by_class(cases, reps, inc_classes, check, native, tables, jobs, complete)
    else:
        resumed = None
        with ThreadPoolExecutor(jobs) as pool:
            traces = list(pool.map(check,leaves))
            traces = sorted(traces + [t for ts in pool.map(lambda m: inc_replay_class(int(m,16),cases[m],native,tables),
                                                       sorted(inc_classes)) for t in ts])
    positive = feasible_control()
    engine_modes = {(b,mode) for _,b,_,mode,_ in leaves if not isinstance(mode,tuple)}
    for b,mode in sorted(engine_modes | {(64,1)}):
        query = " ".join(map(str,[24,2,2*b,12,len(positive),*positive]))+"\n"
        response = subprocess.check_output([native/f"verify{mode}",tables[b]],input=query,text=True)
        assert response.startswith("OPEN "), ("Feasible control excluded",b,mode)
    # The guard must not refute a real packing: rerun the control through the box printer.
    control_settings = [24,2,128,12]
    query = " ".join(map(str,[*control_settings,len(positive),*positive]))+"\n"
    lines = subprocess.check_output([native/"report",tables[64]],input=query,text=True).splitlines()
    assert lines[-1].startswith("OPEN ")
    control_state = parse_boxes(lines[:-1])
    assert all(p[0] < 6 for p in band_profile(control_state)), "Band guard fires on a feasible packing"
    if BOX_SMAX is not None:
        assert pigeon_guard(control_state) is None, "Pigeonhole guard fires on a feasible packing"
    if isinstance(traces, list):
        counts = Counter(row[2]+str(row[3]) for row in traces)
        outcome = hashlib.sha256(json.dumps(traces,separators=(",",":")).encode()).hexdigest()
        n_traces, n_guard = len(traces), sum(1 for row in traces if row[2]=="G")
    else:                                   # a resumable replay's final run (ReplayTraces): the same values
        counts, outcome, n_traces, n_guard = traces.summary()
    return dict(theorem=("s(31) > "+str(SIDE)) if BOX_SMAX is None else ("no 31 disjoint open boxes of side "+("> 1" if BOX_OWN=="closed" else "in (1, "+str(BOX_SMAX)+"]")+" fit in [0,6]^2 (cover premise kernel-checked in Lean, S31Cover.strict_cover_premise; cross-checked by cover6.py)"+("; by class, this is the hypothesis of the Lean theorem S31Classes.s31_eq_six_of_classes (smax = "+str(BOX_SMAX)+"), which gives s(31) = 6" if BOX_OWN=="closed" else "")),marks=33,vacancy_pairs=528,classes=len(reps),
                terminal_regions=n_traces,verdicts=dict(sorted(counts.items())),
                guard_leaves=n_guard,
                band_guard=("six chords of length >= 1 on one line (Nagamochi), side < 6" if BOX_SMAX is None else "six disjoint open chords of length >= s > 1 on one line of length 6"),
                feasible_control=25,control_band=[p[0] for p in band_profile(control_state)],
                verdict_sha256=outcome,upstream_commit=PIN,**({"incremental_classes": inc_classes, "incremental_verifier": "inc_plain: report rules, g++ " + " ".join(CXXFLAGS)} if inc_classes else {}),**({"mirror_classes": mirror_classes, "mirror_reduction": "a class fixed by x -> 6 - x is excluded below x <= 3 on its owned mark of x = 3 (mirror_cut)"} if mirror_classes else {}),**({"replay_parts": resumed} if resumed is not None else {})), traces

def unique(pairs):
    result = {}
    for k,v in pairs:
        if k in result:
            raise ValueError("Duplicate JSON key "+k)
        result[k] = v
    return result



@lru_cache(maxsize=None)
def line_plan(mask):
    """Target lines of six for SEARCH=line, from the class's grid picture, wall-supported lines first.
    Each line: axis (0: vertical line x = c, 1: horizontal y = c), six owned tiles, and side constraints
    ("le"/"ge", um) on 5-mark-row tiles that put them in the line's grid column."""
    pts = marks(SPEC); own = set(owners(mask)); idx = {p: i for i, p in enumerate(pts)}
    Y = [F(7, 8) + F(17, 20)*(r - 1) for r in range(1, 7)]
    five, six = [Y[0], Y[2], Y[4]], [Y[1], Y[3], Y[5]]
    lines = []
    def add(axis, tiles, cons, name):
        if all(x in own for x in tiles):
            lines.append((name, axis, tuple(tiles), tuple(sorted(cons.items()))))
    add(1, [idx[(F(2*k - 1, 2), Y[5])] for k in range(1, 7)], {}, "row 41/8")
    add(0, [idx[(F(1, 2), y)] for y in six] + [idx[(F(1), y)] for y in five],
        {idx[(F(1), y)]: ("le", 1_000_000) for y in five}, "column 0")
    add(0, [idx[(F(11, 2), y)] for y in six] + [idx[(F(5), y)] for y in five],
        {idx[(F(5), y)]: ("ge", 5_000_000) for y in five}, "column 5")
    for y in (Y[3], Y[1]):
        add(1, [idx[(F(2*k - 1, 2), y)] for k in range(1, 7)], {}, f"row {y}")
    for j in range(1, 5):
        for choice in product((0, 1), repeat=3):
            tiles, cons = [idx[(F(2*j + 1, 2), y)] for y in six], {}
            for c, y in zip(choice, five):
                x = idx[(F(j + c), y)]
                tiles.append(x)
                cons[x] = ("le", (j + 1)*1_000_000) if c else ("ge", j*1_000_000)
            add(0, tiles, cons, f"column {j} {''.join(map(str, choice))}")
    return tuple(lines)

def line_cut(line, state, base=64):
    """The next cut toward banding this line, "broken" if the branch cannot band it, None if nothing to cut."""
    name, axis, tiles, cons = line
    G, boxes = state
    split = near_axis_split(base)
    lo_i, hi_i = (3, 4) if axis == 1 else (1, 2)
    if any(x not in boxes or not boxes[x] for x in tiles):
        return "broken"
    kbs = {x: sorted({r[0]*base//G for r in boxes[x]}) for x in tiles}
    if any(all(split <= k < base - split for k in kb) for kb in kbs.values()):
        return "broken"                                     # a tilted tile cannot carry a chord window this wide
    for x, (op, v) in cons:
        lo, hi = min(r[1] for r in boxes[x]), max(r[2] for r in boxes[x])
        if (op == "le" and lo >= v - 500) or (op == "ge" and hi <= v + 500):
            return "broken"                                 # the tile sits in the neighbouring grid column
    lows = {x: min(r[lo_i] for r in boxes[x]) for x in tiles}
    highs = {x: max(r[hi_i] for r in boxes[x]) for x in tiles}
    if max(lows.values()) - min(highs.values()) > 1_000_000:
        return "broken"                                     # no line lies within 1/2 of all six centres
    for x in tiles:                                         # 1. near-axis angles
        kb = kbs[x]
        mid = [k for k in kb if split <= k < base - split]
        if mid and kb[0] < split:
            return (x, 4, split)
        if mid and kb[-1] >= base - split:
            return (x, 4, base - split)
    for x, (op, v) in cons:                                 # 2. grid column of each 5-mark-row tile
        lo, hi = min(r[1] for r in boxes[x]), max(r[2] for r in boxes[x])
        if lo + 500 < v < hi - 500:
            return (x, 0, v)
    win = {x: (max(r[hi_i] - chord_floor(G, r[0]) for r in boxes[x]),
               min(r[lo_i] + chord_floor(G, r[0]) for r in boxes[x])) for x in tiles}
    if max(u for u, _ in win.values()) < min(d for _, d in win.values()):
        return None                                         # banded: the guard closes this node
    x = max(tiles, key=lambda x: highs[x] - lows[x])        # 3. localise the widest tile on the line axis
    if highs[x] - lows[x] < 2000:
        return None
    return (x, 2*axis, (lows[x] + highs[x])//2)

WALL_LINES = ("row 41/8", "column 0", "column 5")

def line_choose(mask, state, base=64):
    wall_only = os.environ.get("LINE_SET", "all") == "wall"     # hybrid: wall-supported lines, then guard_cut
    for line in line_plan(mask):
        if wall_only and line[0] not in WALL_LINES:
            continue
        c = line_cut(line, state, base)
        if c not in ("broken", None):
            return c, "line:" + "".join(line[0].split(" ")[:2])
    return None, None

NEAR_AXIS_H = 434_000   # chord depth (um) of a near-axis bin: bins of the base grid with h >= this count as near-axis

def near_axis_split(base=64):
    # Largest v with every base bin below v near-axis (h >= NEAR_AXIS_H); the mirror bins >= base - v also are.
    v = 0
    while v < base//2 and chord_floor(base, v) >= NEAR_AXIS_H:
        v += 1
    return v

def guard_cut(state, base=64, k=None, rule=None):
    # A cut aimed at completing a line of six: the tile nearest to joining the best line, cut where it blocks.
    G, boxes = state
    split = near_axis_split(base)
    rule = rule or os.environ.get("GUARD_RULE", "count")   # count: most tiles inside; sum: least total move of the best six;
    assert rule in ("count", "sum", "fullrow", "fullrow2")     # fullrow, fullrow2: prefer a full 6-mark row (below)
    pen = int(os.environ.get("GUARD_ANGLE_PEN", "100000"))
    lines = []
    for axis in (1, 0):
        lo_i, hi_i = (3, 4) if axis == 1 else (1, 2)
        win, reach, near = {}, {}, {}
        for tile, rows in boxes.items():
            tw = tile_windows(G, rows)                     # the chord window and outer range on this axis
            win[tile] = tw[axis]
            reach[tile] = (tw[2 + axis][0] - 500_000, tw[2 + axis][1] + 500_000)
            nr = [r for r in rows if not (split <= r[0]*base//G < base - split)] if rule == "sum" else None
            if rule == "sum" and nr and len(nr) < len(rows):     # window after an angle cut to near-axis bins
                near[tile] = (max(r[hi_i] - chord_floor(G, r[0]) for r in nr),
                              min(r[lo_i] + chord_floor(G, r[0]) for r in nr))
        def gap(w, ts):
            return max(0, w[0] - ts) + max(0, ts - w[1])
        # fullrow / fullrow2: also rank the lines of a full 6-mark row (all six marks owned; marks 3*ix + r, ix even,
        # r = 0, 1, 2 for y = 69/40, 137/40, 205/40).  Its six owners each contain a mark on the row, so it is the line
        # of six the class structurally has.  fullrow: such a line always ranks first; fullrow2: it counts one extra.
        if rule in ("fullrow", "fullrow2") and axis == 1:
            for r in range(3):
                R = [3*ix + r for ix in range(0, 11, 2)]
                if not all(x in boxes for x in R):
                    continue
                for ts in sorted({win[x][0] for x in R} | {win[x][1] for x in R}):
                    if not all(reach[x][0] <= ts <= reach[x][1] for x in R):
                        continue
                    inside = [x for x in R if win[x][0] <= ts <= win[x][1]]
                    miss = sorted((gap(win[x], ts), x) for x in R if x not in inside)
                    if miss:
                        key = (1, len(inside), -miss[0][0]) if rule == "fullrow" else (len(inside) + 1, -miss[0][0])
                        lines.append((key, -len(lines), axis, ts, miss[0][1]))
        for ts in sorted({u for u, _ in win.values()} | {d for _, d in win.values()}):
            able = [x for x, (a, b) in reach.items() if a <= ts <= b]   # tiles that could still reach this line
            if len(able) < 6:
                continue
            inside = [x for x in able if win[x][0] <= ts <= win[x][1]]
            if rule == "sum":
                cost = sorted((min(gap(win[x], ts), gap(near[x], ts) + pen if x in near else gap(win[x], ts)), x)
                              for x in able)[:6]
                miss = sorted((c, x) for c, x in cost if x not in inside)
                if not miss:
                    continue
                key = (-sum(c for c, _ in cost), len(inside))
            else:
                ins = set(inside)
                m = min(((gap(win[x], ts), x) for x in able if x not in ins), default=None)
                if m is None:
                    continue
                miss = [m]                                 # only the least gap is used, and min = sorted(...)[0]
                key = (0, len(inside), -miss[0][0]) if rule == "fullrow" else (len(inside), -miss[0][0])
            lines.append((key, -len(lines), axis, ts, miss[0][1]))   # ties: the first position found wins
    if k is None:
        if not lines:
            return None
        if os.environ.get("GUARD_NEXTLINE") == "1":       # the best line whose missing tile can be cut toward it,
            for line in sorted(lines, reverse=True):       # before falling back to the widest cut (off by default)
                c = cut_toward(state, base, *line[2:])
                if c:
                    return c
            return None
        return cut_toward(state, base, *max(lines)[2:])
    out = []                                               # strong branching: cuts toward the k best lines
    for line in sorted(lines, reverse=True):
        c = cut_toward(state, base, *line[2:])
        if c and c not in out:
            out.append(c)
            if len(out) == k:
                break
    return out

def apply_cut(state, cut, base=64):
    # Outer bound of a child's boxes from its parent's engine state: the parent's rows of the cut tile clipped by
    # the cut (other coordinates kept, so a superset).  Codes: 0/1 x <= v / x >= v, 2/3 y <= v / y >= v,
    # 4/5 base bin < v / >= v.  GUARD_PRE=1 counts how often the band guard fires on it before the child's engine
    # call; GUARD_PRE=2 then closes the child as a guard leaf without the call.  The child's own state is inside this
    # bound (the engine only shrinks), so the guard holds there too, as the replay checks; the tree is unchanged.
    G, boxes = state
    j, a, v = cut
    rows = []
    for r in boxes[j]:
        if a >= 4:
            if (r[0]*base//G < v) == (a == 4):
                rows.append(r)
            continue
        lo_i, hi_i = (1, 2) if a < 2 else (3, 4)
        r = list(r)
        if a % 2 == 0:
            r[hi_i] = min(r[hi_i], v)
        else:
            r[lo_i] = max(r[lo_i], v)
        if r[lo_i] <= r[hi_i]:
            rows.append(r)
    out = dict(boxes)
    out[j] = rows
    return G, out

PRE = int(os.environ.get("GUARD_PRE", "0"))

def cut_toward(state, base, axis, ts, j):
    # The cut on tile j that brings it into the chord window of the line at ts: its angle if tilted bins block it.
    G, boxes = state
    split = near_axis_split(base)
    rows = boxes[j]
    lo_i, hi_i = (3, 4) if axis == 1 else (1, 2)
    kb = sorted({r[0]*base//G for r in rows})          # live base bins of tile j
    tilted = [k for k in kb if split <= k < base - split]
    near_rows = [r for r in rows if not (split <= r[0]*base//G < base - split)]
    if tilted and near_rows:
        nu = max(r[hi_i] - chord_floor(G, r[0]) for r in near_rows)
        nd = min(r[lo_i] + chord_floor(G, r[0]) for r in near_rows)
        if nu <= ts <= nd or (nu - ts) + (ts - nd) < (max(r[hi_i] - chord_floor(G, r[0]) for r in rows) - ts) + \
                (ts - min(r[lo_i] + chord_floor(G, r[0]) for r in rows)):
            if kb[0] < split:
                return (j, 4, split)
            if kb[-1] >= base - split:
                return (j, 4, base - split)
    hmin = min(chord_floor(G, r[0]) for r in rows)
    lower, upper = min(r[lo_i] for r in rows), max(r[hi_i] for r in rows)
    for v in (ts + hmin, ts - hmin):
        v = int(v)
        if lower + 500 < v < upper - 500 and 0 <= v <= SIDE*1_000_000:
            return (j, 2*axis, v)
    return None

# Pigeonhole band guard (GUARD_PIGEON=1; prototype, search side only: no replay support yet).
# Take m parallel lines.  If every live centre of every tile in a set C lies within its angle bin's chord depth of
# one of the lines, each box of C meets some line in a chord longer than s > 1.  A line of length 6 holds at most
# five such chords, so |C| > 5m is a contradiction.  m = 1 is the band guard.  With m = 6 every tile tilted by
# less than about 9 degrees is covered wherever it is (chord depth >= 0.418 and lines 0.836 apart span
# [0.5, 5.5]), so a node whose 31 tiles are all near-axis closes without any position cut.
PIGEON = os.environ.get("GUARD_PIGEON", "0") in ("1", "2")

def pigeon_rows(grid, boxes, axis, tiles):
    lo_i, hi_i = (1, 2) if axis == 0 else (3, 4)
    return [(r[lo_i], r[hi_i], chord_floor(grid, r[0]) - 1) for t in tiles for r in boxes[t]]

def pigeon_greedy(rows, cap):
    """Fewest line positions with every row [lo, hi] inside the union of windows [l - h, l + h] (greedy interval
    stabbing, optimal).  None if more than cap lines are needed."""
    ua = [lo for lo, _, _ in rows]
    need = list(range(len(rows)))
    lines = []
    while need:
        l = min(ua[i] + rows[i][2] for i in need)
        lines.append(l)
        if len(lines) > cap:
            return None
        left = []
        for i in need:
            lo, hi, h = rows[i]
            if ua[i] - h <= l <= ua[i] + h:
                ua[i] = l + h
                if ua[i] >= hi:
                    continue
            left.append(i)
        need = left
    return lines

def pigeon_covered(rows, lines):
    """Independent check: each row [lo, hi] lies in the union of the closed windows [l - h, l + h]."""
    ls = sorted(lines)
    for lo, hi, h in rows:
        if h <= 0 or lo > hi:
            return False
        reach = None
        for l in ls:
            if reach is None:
                if l - h <= lo <= l + h:
                    reach = l + h
            elif l - h <= reach:
                reach = max(reach, l + h)
        if reach is None or reach < hi:
            return False
    return True

PIGEON_NEAR = 418000          # chord depth (um) of the near-axis bins 0..4: six lines 0.836 apart span [0.5, 5.5]

def pigeon_split(grid, boxes, axis, j, others, max_pieces=48):
    """GUARD_PIGEON=2: the other tiles are covered by six lines; split tile j's coordinate range into pieces, each
    with its own six lines covering the others and j restricted to the piece.  Returns [(a, b, lines)] or None."""
    lo_i, hi_i = (1, 2) if axis == 0 else (3, 4)
    base = pigeon_rows(grid, boxes, axis, others)
    rj = [(r[lo_i], r[hi_i], chord_floor(grid, r[0]) - 1) for r in boxes[j]]
    a, end = min(r[0] for r in rj), max(r[1] for r in rj)
    def fits(a, b):
        part = [(max(lo, a), min(hi, b), h) for lo, hi, h in rj if lo <= b and hi >= a]
        lines = pigeon_greedy(base + part, 6)
        return lines if lines is not None and len(others) + 1 > 5*len(lines) else None
    pieces = []
    while True:
        if len(pieces) >= max_pieces or fits(a, a) is None:
            return None
        lo, hi = a, end                                    # largest b with fits(a, b): binary search
        if fits(a, end) is not None:
            lo = end
        else:
            while hi - lo > 1:
                mid = (lo + hi)//2
                if fits(a, mid) is not None:
                    lo = mid
                else:
                    hi = mid
        pieces.append((a, lo, fits(a, lo)))
        if lo >= end:
            return pieces
        a = lo                                             # pieces share end points: closed intervals cover

def pigeon_guard(state):
    grid, boxes = state
    tiles = sorted(boxes)
    if os.environ.get("GUARD_PIGEON") == "2":
        for axis in (1, 0):
            blockers = [t for t in tiles if any(chord_floor(grid, r[0]) < PIGEON_NEAR for r in boxes[t])]
            near = [t for t in tiles if t not in blockers]
            if len(near) == len(tiles):
                break                                          # the plain guard below decides
            cover = pigeon_greedy(pigeon_rows(grid, boxes, axis, near), 6)
            if cover is None:
                continue
            left = [t for t in blockers if not pigeon_covered(pigeon_rows(grid, boxes, axis, [t]), cover)]
            if len(left) == 1:
                j = left[0]
                pieces = pigeon_split(grid, boxes, axis, j, [t for t in tiles if t != j])
                if pieces:
                    return axis, [l for _, _, l in pieces][0], tiles, j, [[a, b, l] for a, b, l in pieces]
    for axis in (1, 0):
        # every tile, at most 6 lines; else the tiles of the widest chord depth, at most 5 lines and > 25 tiles
        order = sorted(tiles, key=lambda t: -min(chord_floor(grid, r[0]) for r in boxes[t]))
        for C, cap in ((tiles, 6), (order[:26], 5), (order[:21], 4)):
            if len(C) <= 5*cap - 5:
                continue
            rows = pigeon_rows(grid, boxes, axis, C)
            lines = pigeon_greedy(rows, cap)
            if lines is not None and len(C) > 5*len(lines):
                assert pigeon_covered(rows, lines)
                return axis, lines, list(C)
    return None

def verify_pigeon(grid, boxes, axis, lines, tiles, split):
    """Replay check, written apart from the search.  Every live centre coordinate of each tile considered lies
    strictly within its bin's chord depth of one of the lines (open windows), and there are more than five tiles
    per line.  Plain leaf: the tiles listed, one set of lines.  Split leaf (split = [j, pieces]): the pieces [a, b]
    (closed, overlapping or touching) cover tile j's coordinate range; for each piece its own lines cover every
    listed tile, tile j restricted to the piece."""
    assert axis in (0, 1) and len(set(tiles)) == len(tiles)
    lo_i, hi_i = (1, 2) if axis == 0 else (3, 4)
    def covered(v0, v1, h, ls):
        if h <= 0 or v0 > v1:
            return False
        reach = None
        for l in sorted(ls):
            if reach is None:
                if l - h < v0 < l + h:
                    reach = l + h
            elif l - h < reach:
                reach = max(reach, l + h)
        return reach is not None and reach > v1
    def rows_ok(t, ls, a=None, b=None):
        assert boxes[t]
        for r in boxes[t]:
            assert len(r) == 5 and 0 <= r[0] < grid and r[1] <= r[2] and r[3] <= r[4]
            v0, v1 = r[lo_i], r[hi_i]
            if a is not None:
                if v1 < a or v0 > b:
                    continue
                v0, v1 = max(v0, a), min(v1, b)
            if not covered(v0, v1, chord_floor(grid, r[0]), ls):
                return False
        return True
    if not split:
        return len(tiles) > 5*len(lines) and all(rows_ok(t, lines) for t in tiles)
    j, pieces = split
    assert j in tiles and pieces
    lo, hi = min(r[lo_i] for r in boxes[j]), max(r[hi_i] for r in boxes[j])
    if pieces[0][0] > lo or pieces[-1][1] < hi:
        return False
    for (a, b, ls), nxt in zip(pieces, pieces[1:] + [None]):
        if a > b or (nxt is not None and nxt[0] > b) or not 1 <= len(ls) <= 6 or len(tiles) <= 5*len(ls):
            return False
        if not all(rows_ok(t, ls) for t in tiles if t != j) or not rows_ok(j, ls, a, b):
            return False
    return True

def pigeon_cut(state, base=64):
    # GUARD_CUTRULE=pigeon: split angles first.  A tile that keeps tilted bins (4..59) blocks the pigeonhole guard;
    # cut it into near-axis and tilted bins, starting with the blocker that has the fewest tilted rows left.
    G, boxes = state
    split = near_axis_split(base)
    best = None
    for t, rows in boxes.items():
        kb = [r[0]*base//G for r in rows]
        tilted = sum(1 for k in kb if split <= k < base - split)
        if not tilted or tilted == len(kb):
            continue
        key = (tilted, t)
        if best is None or key < best[0]:
            cut = (t, 4, split) if min(kb) < split else (t, 4, base - split)
            best = (key, cut)
    return best[1] if best else None

# Search-only engine speed-ups.  Certificates are unaffected: the replay calls the unchanged report and verify
# programs.  ENGINE_FAST=1 (default): the search runs fast_report, which is report with one exact fast path.
# noninterior_hull(p, fs) returns p unchanged exactly when every vertex of p satisfies eval(h, v) >= 0 for some
# h in fs, so that case is detected without the call (and its allocations); every other case calls it as before.
# Its output is byte-identical to report's (tested by tools/test_n31b_fast.py).  ENGINE_PERSIST=1 (default):
# one long-lived engine process per thread answers the queries one line at a time, as Mira's verify loop does,
# instead of a new process (and table load) per query.  ENGINE_POOL=1 (default): fast_report is linked with
# POOL_SOURCE, a single-threaded pool for operator new/delete (fast_report has no threads): 16-byte size classes up
# to 4 KB on free lists, larger blocks from malloc.  malloc/free were about a quarter of the engine's time; the pool
# makes it about 1.23x faster with byte-identical output (tools/test_n31b_fast.py).
FAST_ENGINE = os.environ.get("ENGINE_FAST", "1") == "1"
PERSIST_ENGINE = os.environ.get("ENGINE_PERSIST", "1") == "1"
POOL_ENGINE = os.environ.get("ENGINE_POOL", "1") == "1"
# Linear-time support values in the search builds (ENGINE_LIN=1, default).  Each support value (the max or min of a
# linear form over a convex polygon's vertices) is found by walking from the previous query's best vertex instead of
# a full scan: in add (consecutive facets of the other polygon) and in the D-rule regions (the 256 directions in
# angular order, whose minima are also cached for the region's own directions).  A support value is a number, so the
# result is exact whichever vertex attains it; the walk stops at a vertex with no strictly better neighbour, which on
# a convex polygon without repeated vertices is the optimum.  About 5% on the 981-leaf tree; byte-identical output.
LIN_SUPPORT = os.environ.get("ENGINE_LIN", "1") == "1"
LIN_HELPER = r"""
I mnw(const P&p,HP h,int&i){int n=p.size();if(n<3)return mn(p,h);if(i>=n)i=0;I c=dot(h,p[i]);
 for(int s=0;s<n;s++){int j=i+1==n?0:i+1,k=i==0?n-1:i-1;I dj=dot(h,p[j]);if(dj<c){i=j;c=dj;continue;}I dk=dot(h,p[k]);if(dk<c){i=k;c=dk;continue;}break;}
 return c;}
I mxw(const P&p,HP h,int&i){int n=p.size();if(n<3)return mx(p,h);if(i>=n)i=0;I c=dot(h,p[i]);
 for(int s=0;s<n;s++){int j=i+1==n?0:i+1,k=i==0?n-1:i-1;I dj=dot(h,p[j]);if(dj>c){i=j;c=dj;continue;}I dk=dot(h,p[k]);if(dk>c){i=k;c=dk;continue;}break;}
 return c;}
"""
LIN_CHANGES = [
    ("bool meets(const P&a,const P&b)", LIN_HELPER + "bool meets(const P&a,const P&b)"),
    ("for(auto n:af){n.k+=mx(b,n);z.p.push_back(n);}for(auto n:bf){n.k+=mx(a,n);z.p.push_back(n);}return z;}",
     "z.p.reserve(af.size()+bf.size());int ib=0,ia=0;for(auto n:af){n.k+=mxw(b,n,ib);z.p.push_back(n);}"
     "for(auto n:bf){n.k+=mxw(a,n,ia);z.p.push_back(n);}return z;}"),
    ("vector<I> A(Wn,inf),T(Wn,inf);", "vector<I> A(Wn,inf),T(Wn,inf),Md(Wn);"),
    ("for(int d=0;d<Wn;d++)A[d]=min(A[d],mn(C[l][j],N[d])+lit[l][d]);\n"
     " for(size_t a=0;a<ids[l].size();a++){int d=ids[l][a];I m=mn(C[l][j],N[d]);",
     "{int iw=0;for(int d:ord){I m=mnw(C[l][j],N[d],iw);Md[d]=m;A[d]=min(A[d],m+lit[l][d]);}}\n"
     " for(size_t a=0;a<ids[l].size();a++){int d=ids[l][a];I m=Md[d];"),
]
# Compiler flags for every program this tool builds (search and verifier alike): a general build, no target tuning
# (-mcpu=native measured within noise on Apple silicon) and no fused multiply-add (safe() proposes points in double
# precision), so the programs answer alike on any IEEE platform.  report, verify0 and verify1 keep Mira's commands.
CXXFLAGS = ["-O3", "-std=c++17", "-ffp-contract=off"]
POOL_SOURCE = r"""
// n31b search-only allocator: a single-threaded size-class pool for operator new/delete.
// Blocks keep a 16-byte header with their class; freed blocks go on a per-class free list; nothing returns to the OS.
#include <cstdlib>
#include <cstddef>
#include <new>
namespace {
constexpr std::size_t H = 16, Q = 16, NC = 256;          // classes of 16 bytes up to 4096
struct Free { Free* next; };
Free* fl[NC + 1];
char* cur = nullptr; char* end = nullptr;
inline void* carve(std::size_t n) {
  if (std::size_t(end - cur) < n) { std::size_t c = n > (1u << 20) ? n : (1u << 20);
    cur = static_cast<char*>(std::malloc(c)); if (!cur) throw std::bad_alloc(); end = cur + c; }
  void* p = cur; cur += n; return p;
}
}
void* operator new(std::size_t n) {
  std::size_t k = (n + Q - 1) / Q; if (k == 0) k = 1;
  if (k > NC) { char* p = static_cast<char*>(std::malloc(n + H)); if (!p) throw std::bad_alloc();
    *reinterpret_cast<std::size_t*>(p) = 0; return p + H; }
  char* p;
  if (fl[k]) { p = reinterpret_cast<char*>(fl[k]) - H; fl[k] = fl[k]->next; }
  else p = static_cast<char*>(carve(k * Q + H));
  *reinterpret_cast<std::size_t*>(p) = k; return p + H;
}
void operator delete(void* q) noexcept {
  if (!q) return; char* p = static_cast<char*>(q) - H; std::size_t k = *reinterpret_cast<std::size_t*>(p);
  if (k == 0) { std::free(p); return; }
  Free* f = static_cast<Free*>(q); f->next = fl[k]; fl[k] = f;
}
void* operator new[](std::size_t n) { return operator new(n); }
void operator delete[](void* q) noexcept { operator delete(q); }
void operator delete(void* q, std::size_t) noexcept { operator delete(q); }
void operator delete[](void* q, std::size_t) noexcept { operator delete(q); }
"""
# Incremental engine (ENGINE_INC=R, default 4; ENGINE_INC=0: the from-scratch engine).  Same input and output lines as report, different semantics: the state of a
# path is its parent path's state, cut by the path's last cut, then propagated by R rounds of the unchanged
# Engine::run; the root state is the table propagated by nr rounds.  States are the engine's own (seed, init) after
# run, on the base angle grid; the per-node finish (fine() and fr rounds) runs on a copy, as report does it, and is
# not inherited.  So a path's answer is a function of the path alone; the LRU cache of states (INC_CACHE) only
# saves recomputation.  A path whose prefix closed (C) answers with that prefix's C line.  inc_report is built from
# fast_report's source (search), inc_plain from report's (the rules the certificate replays).
ENGINE_INC = int(os.environ.get("ENGINE_INC") or "4") or None     # R = 4 won on every class compared (notes, 27 Nov)
INC_CACHE = int(os.environ.get("INC_CACHE", "256"))
INC_MAIN = r"""
#include <list>
#include <unordered_map>
#include <cstdlib>
// n31b incremental driver: a node's state is its parent's propagated state, cut, then R rounds of Engine::run.
int main(int ac,char**av){try{if(ac<3||ac>4)throw runtime_error("arguments");Engine base(av[1]);
 int R=atoi(av[2]);if(R<1||R>1000)throw runtime_error("child rounds");long cap=ac==4?atol(av[3]):256;if(cap<2)cap=2;
 using Item=pair<string,Engine>;list<Item>lru;unordered_map<string,list<Item>::iterator>idx;unordered_map<string,string>closed;
 auto get=[&](const string&k)->const Engine*{auto f=idx.find(k);if(f==idx.end())return nullptr;lru.splice(lru.begin(),lru,f->second);return &f->second->second;};
 auto put=[&](const string&k,const Engine&e){auto f=idx.find(k);if(f!=idx.end()){lru.erase(f->second);idx.erase(f);}
  lru.emplace_front(k,e);idx[k]=lru.begin();while((long)lru.size()>cap){idx.erase(lru.back().first);lru.pop_back();}};
 string line;
 while(getline(cin,line)){istringstream x(line);int nr,n,F,L,fr;x>>nr>>F>>L>>fr>>n;if(!x||nr<1||nr>1000||fr<1||fr>1000||F<2||F>64||L<4||L>1024||n<1||n>base.Z)throw runtime_error("input range");
 vector<int>O(n);for(int &i:O){x>>i;if(!x||i<0||i>=base.Z)throw runtime_error("owner");}auto S=O;sort(S.begin(),S.end());if(unique(S.begin(),S.end())!=S.end())throw runtime_error("duplicate");
 vector<array<I,3>>cuts;int j,t;I h;while(x>>j>>t>>h){if(find(O.begin(),O.end(),j)==O.end()||t<0||t>5||abs(h)>10000000)throw runtime_error("cut");cuts.push_back({j,t,h});}
 if(closed.size()>2000000)closed.clear();
 ostringstream hk;hk<<nr<<' '<<F<<' '<<L<<' '<<fr<<' '<<n;for(int i:O)hk<<' '<<i;hk<<" |";
 vector<string>keys{hk.str()};for(auto&c:cuts){ostringstream s;s<<keys.back()<<' '<<c[0]<<' '<<c[1]<<' '<<c[2];keys.push_back(s.str());}
 string done;for(auto&k:keys){auto f=closed.find(k);if(f!=closed.end()){done=f->second;break;}}
 if(!done.empty()){cout<<done<<endl;continue;}
 int q=cuts.size();const Engine*st=nullptr;for(;q>=0;q--)if((st=get(keys[q])))break;
 Engine cur=st?*st:base;int where=0,it=0,rc=0;
 auto shut=[&](size_t at){ostringstream s;s<<"C "<<rc<<" "<<where<<" "<<it<<" "<<cur.B;closed[keys[at]]=s.str();cout<<s.str()<<endl;};
 if(!st){q=0;restr.clear();rc=cur.run(O,nr,where,it);if(rc){shut(0);continue;}put(keys[0],cur);}
 for(size_t p=q;p<cuts.size()&&!rc;p++){restr.assign(1,cuts[p]);rc=cur.run(O,R,where,it);if(rc)shut(p+1);else put(keys[p+1],cur);}
 if(rc)continue;
 Engine e=cur;if(!fine(e,O,F,L)){n20_boxes(e,O);cout<<"OPEN 0 0 0 0"<<endl;continue;}restr.clear();rc=e.run(O,fr,where,it);if(!rc)n20_boxes(e,O);cout<<(rc?"F":"OPEN")<<" "<<rc<<" "<<where<<" "<<it<<" "<<e.B<<endl;}}
catch(exception&e){cerr<<e.what()<<endl;return 2;}}
"""

def diag_rounds(source, main):
    """Diagnostic only (ENGINE_DIAG_ROUNDS=path, search build inc_report only, never the replay): every engine round
    appends 'R phase round rounds n tiles_changed H_changed regions_changed live_regions round_s pre_loop_s
    unchanged_tiles_s' and every query 'Q seconds' to path.<ns>.  Phase 0 root, 1 child rounds, 2 finish.  Answers
    are unchanged; the lines go to a file because the search does not read the engine's stderr."""
    subs = [("#include <algorithm>", "#include <algorithm>\n#include <chrono>\n#include <cstdio>\nstatic int g_phase=0;static FILE*g_dlog=nullptr;"
                                     "static inline double g_now(){return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();}"),
            ("for(it=0;it<rounds;it++){", "for(it=0;it<rounds;it++){double _t0=g_now(),_t1=0;"),
            ("bool changed=false;auto HH=H;for(int i:O){where=i;",
             "_t1=g_now();int _tc=0,_hc=0,_rc=0,_lr=0;double _tu=0;bool changed=false;auto HH=H;for(int i:O){double _ti=g_now();bool _ch=false;where=i;"),
            ("if(C[k][i]!=p)changed=true;", "_lr++;if(C[k][i]!=p){changed=true;_ch=true;_rc++;}"),
            ("if(HH[i]!=H[i])changed=true;", "if(HH[i]!=H[i]){changed=true;_ch=true;_hc++;}"),
            ("for(int j:O)if(j!=i&&meets(HH[i],H[j]))return 2;", "for(int j:O)if(j!=i&&meets(HH[i],H[j]))return 2;if(_ch)_tc++;else _tu+=g_now()-_ti;"),
            ("}H=move(HH);if(!changed)break;}",
             "}H=move(HH);if(g_dlog)fprintf(g_dlog,\"R %d %d %d %d %d %d %d %d %.6f %.6f %.6f\\n\",g_phase,it,rounds,(int)O.size(),_tc,_hc,_rc,_lr,g_now()-_t0,_t1-_t0,_tu);if(!changed)break;}")]
    msubs = [("int main(int ac,char**av){try{",
              "int main(int ac,char**av){try{if(const char*d=getenv(\"ENGINE_DIAG_ROUNDS\")){char b[1024];snprintf(b,sizeof b,\"%s.%lld\",d,(long long)(g_now()*1e9));g_dlog=fopen(b,\"a\");}"),
             ("while(getline(cin,line)){", "for(double _qs=0;;){if(_qs>0&&g_dlog)fprintf(g_dlog,\"Q %.6f\\n\",g_now()-_qs);if(!getline(cin,line))break;_qs=g_now();"),
             ("restr.assign(1,cuts[p]);rc=cur.run(O,R,where,it);", "restr.assign(1,cuts[p]);g_phase=1;rc=cur.run(O,R,where,it);g_phase=0;"),
             ("rc=e.run(O,fr,where,it);", "g_phase=2;rc=e.run(O,fr,where,it);g_phase=0;")]
    for a, b in subs:
        assert source.count(a) == 1, ("diag anchor", a)
        source = source.replace(a, b)
    for a, b in msubs:
        assert main.count(a) == 1, ("diag anchor", a)
        main = main.replace(a, b)
    return source, main

# Sibling memo in the search engine (ENGINE_MEMO=n, default 32 recorded children kept; 0: off).  inc_report only:
# the replay's inc_plain is untouched.  The second child of a parent (same parent path, same cut tile, other cut)
# replays the first child's recorded rounds and recomputes only the steps whose inputs can differ, so its answers
# are byte-identical (S31_EXACT_ROUTE.md section 21).  Bans are built when a region's box meets the ban's box.
INC_MEMO = int(os.environ.get("ENGINE_MEMO", "32"))
MEMO_ROUND_OLD = r""" for(it=0;it<rounds;it++){vector<vector<Ban>>bans(B,vector<Ban>(Z));for(int j:O)if(H[j].size()>=3){auto f=facets(H[j]);for(int k=0;k<B;k++)bans[k][j]=add(H[j],f,rows[k].core,rows[k].fac);}
 

 vector<vector<vector<HP>>> Fban(B,vector<vector<HP>>(Z));if(it%4==0)for(int j:O){
 vector<I> A(Wn,inf),T(Wn,inf),Md(Wn);vector<vector<I>> self(B);
 for(int l=0;l<B;l++)if(!C[l][j].empty()){
 {int iw=0;for(int d:ord){I m=mnw(C[l][j],N[d],iw);Md[d]=m;A[d]=min(A[d],m+lit[l][d]);}}
 for(size_t a=0;a<ids[l].size();a++){int d=ids[l][a];I m=Md[d];T[d]=min(T[d],m+av[l][a]);self[l].push_back(m+2*av[l][a]);}}
 auto crossn=[](HP u,HP v){return u.a*v.b-u.b*v.a;};
 auto redundant=[&](HP a,HP b,HP c){I ac=crossn(a,c),ab=crossn(a,b),bc=crossn(b,c);return ac>0&&ab>0&&bc>0&&(W)b.k*ac>=(W)a.k*bc+(W)c.k*ab;};
 for(int k=0;k<B;k++){if(none_of(O.begin(),O.end(),[&](int i){return !C[k][i].empty();}))continue;vector<I>h(Wn,inf);
 for(int d=0;d<Wn;d++)if(T[d]!=inf)h[d]=T[d]+lit[k][d];
 for(size_t a=0;a<ids[k].size();a++){int d=ids[k][a];if(A[d]!=inf)h[d]=min(h[d],A[d]+av[k][a]);if(!self[k].empty())h[d]=min(h[d],self[k][a]);}
 auto&ff=Fban[k][j];for(int d:ord)if(h[d]!=inf){HP hp=N[d];hp.k=h[d];while(ff.size()>=2&&redundant(ff[ff.size()-2],ff.back(),hp))ff.pop_back();ff.push_back(hp);}
 int l=0,r=ff.size();while(r-l>=3){if(redundant(ff[r-2],ff[r-1],ff[l])){r--;continue;}if(redundant(ff[r-1],ff[l],ff[l+1])){l++;continue;}break;}if(r<(int)ff.size())ff.resize(r);if(l)ff.erase(ff.begin(),ff.begin()+l);
 }}
 bool changed=false;auto HH=H;for(int i:O){where=i;vector<HP>all;for(int k=0;k<B;k++){P p=C[k][i];if(p.empty())continue;
 for(auto n:rows[k].axes)if(!H[i].empty()){n.k+=mn(H[i],n);if(mx(p,n)>n.k)p=cut(p,n);if(p.empty())break;}
 for(int j:O)if(j!=i&&!p.empty())fast_remove(p,bans[k][j]);
 for(int j:O)if(i!=j&&!p.empty()){
   auto &fs=Fban[k][j];if(fs.empty())continue;
   if(!nih_unchanged(p,fs))p=noninterior_hull(p,fs);
  }
 if(C[k][i]!=p)changed=true;C[k][i]=move(p);if(C[k][i].empty())continue;
 for(auto n:rows[k].fac){n.k+=mn(C[k][i],n);all.push_back(n);}}
 if(all.empty())return 1;P q=safe(all,U);HH[i].insert(HH[i].end(),q.begin(),q.end());HH[i]=hull(move(HH[i]));if(HH[i]!=H[i])changed=true;
 for(int j:O)if(j!=i&&meets(HH[i],H[j]))return 2;
 }H=move(HH);if(!changed)break;}"""
MEMO_ROUND = r""" Memo*CM0=g_cmp;Memo*RC=g_rec;vector<vector<char>> same;
 if(CM0){same.assign(B,vector<char>(Z,0));for(int k=0;k<B;k++)for(int i:O)same[k][i]=i!=CM0->j0;}
 vector<int> ops;static const vector<HP> EMPTYV;
 vector<Bound> cb(B);for(int k=0;k<B;k++)cb[k]=bbox(rows[k].core);
 vector<Bound> hb(Z);vector<vector<HP>> fjv(Z);vector<char> fjr(Z);
 vector<vector<Ban>> bans;vector<vector<const vector<HP>*>> FP;
 // one clipping step of region (k,i) applied to in; writes out and returns true only when the step runs (as fast_remove / cut / noninterior_hull would)
 auto op_eval=[&](int op,const P&in,Bound&bb,bool&bbok,P&out,int k,int i)->bool{
  if(op<4){if(H[i].empty())return false;auto n=rows[k].axes[op];n.k+=mn(H[i],n);if(mx(in,n)>n.k){out=cut(in,n);return true;}return false;}
  if(op<4+Z){int j=op-4;if(H[j].size()<3)return false;if(!bbok){bb=bbox(in);bbok=true;}
   Bound fb{hb[j].l+cb[k].l,hb[j].r+cb[k].r,hb[j].b+cb[k].b,hb[j].t+cb[k].t};
   if(bb.r<=fb.l||bb.l>=fb.r||bb.t<=fb.b||bb.b>=fb.t)return false;
   Ban&f=bans[k][j];if(!f.ready){if(!fjr[j]){fjv[j]=facets(H[j]);fjr[j]=1;}f=add(H[j],fjv[j],rows[k].core,rows[k].fac);f.ready=true;}
   if(nih_unchanged(in,f.p))return false;out=noninterior_hull(in,f.p);return true;}
  auto&fs=*FP[k][op-4-Z];if(fs.empty())return false;if(nih_unchanged(in,fs))return false;out=noninterior_hull(in,fs);return true;};
 for(it=0;it<rounds;it++){bans.assign(B,vector<Ban>(Z));for(int j:O){fjr[j]=0;if(H[j].size()>=3)hb[j]=bbox(H[j]);}
 Memo::Round*CM=(CM0&&it<(int)CM0->rounds.size())?&CM0->rounds[it]:nullptr;
 vector<char> live(B,0);for(int k=0;k<B;k++)live[k]=any_of(O.begin(),O.end(),[&](int i){return !C[k][i].empty();});
 FP.assign(B,vector<const vector<HP>*>(Z,&EMPTYV));vector<vector<vector<HP>>> Fl;bool rec0=RC&&it==0;
 if(it%4==0){if(rec0){RC->Fban.assign(B,vector<vector<HP>>(Z));RC->fk=live;}else Fl.assign(B,vector<vector<HP>>(Z));
 for(int j:O){
 bool reuse=CM0&&it==0&&j!=CM0->j0&&CM0->fban_ok;
 if(reuse){bool need=false;for(int k=0;k<B;k++)if(live[k]&&!CM0->fk[k])need=true;if(!need){for(int k=0;k<B;k++)if(live[k])FP[k][j]=&CM0->Fban[k][j];continue;}}
 vector<I> A(Wn,inf),T(Wn,inf),Md(Wn);vector<vector<I>> self(B);
 for(int l=0;l<B;l++)if(!C[l][j].empty()){
 {int iw=0;for(int d:ord){I m=mnw(C[l][j],N[d],iw);Md[d]=m;A[d]=min(A[d],m+lit[l][d]);}}
 for(size_t a=0;a<ids[l].size();a++){int d=ids[l][a];I m=Md[d];T[d]=min(T[d],m+av[l][a]);self[l].push_back(m+2*av[l][a]);}}
 auto crossn=[](HP u,HP v){return u.a*v.b-u.b*v.a;};
 auto redundant=[&](HP a,HP b,HP c){I ac=crossn(a,c),ab=crossn(a,b),bc=crossn(b,c);return ac>0&&ab>0&&bc>0&&(W)b.k*ac>=(W)a.k*bc+(W)c.k*ab;};
 for(int k=0;k<B;k++){if(!live[k])continue;if(reuse&&CM0->fk[k]){FP[k][j]=&CM0->Fban[k][j];continue;}vector<I>h(Wn,inf);
 for(int d=0;d<Wn;d++)if(T[d]!=inf)h[d]=T[d]+lit[k][d];
 for(size_t a=0;a<ids[k].size();a++){int d=ids[k][a];if(A[d]!=inf)h[d]=min(h[d],A[d]+av[k][a]);if(!self[k].empty())h[d]=min(h[d],self[k][a]);}
 auto&ff=(rec0?RC->Fban:Fl)[k][j];FP[k][j]=&ff;for(int d:ord)if(h[d]!=inf){HP hp=N[d];hp.k=h[d];while(ff.size()>=2&&redundant(ff[ff.size()-2],ff.back(),hp))ff.pop_back();ff.push_back(hp);}
 int l=0,r=ff.size();while(r-l>=3){if(redundant(ff[r-2],ff[r-1],ff[l])){r--;continue;}if(redundant(ff[r-1],ff[l],ff[l+1])){l++;continue;}break;}if(r<(int)ff.size())ff.resize(r);if(l)ff.erase(ff.begin(),ff.begin()+l);
 }}
 if(rec0)RC->fban_ok=true;}
 Memo::Round*RM=nullptr;if(RC){RC->rounds.emplace_back();RM=&RC->rounds.back();RM->H=H;RM->reg.assign(B,vector<Memo::Reg>(Z));RM->q.assign(Z,{});RM->tdone.assign(Z,0);}
 vector<char> hd(Z,1);if(CM)for(int j:O)hd[j]=!(H[j]==CM->H[j]);
 bool changed=false;auto HH=H;for(int i:O){where=i;
 ops.clear();for(int a=0;a<4;a++)ops.push_back(a);for(int j:O)if(j!=i)ops.push_back(4+j);for(int j:O)if(j!=i)ops.push_back(4+Z+j);
 bool tsame=CM!=nullptr&&CM->tdone[i];bool any=false;
 for(int k=0;k<B;k++){
  if(C[k][i].empty()){if(CM&&!same[k][i])tsame=false;continue;}
  Memo::Reg*Rt=RM?&RM->reg[k][i]:nullptr;
  Memo::Reg*S=(CM&&same[k][i]&&CM->reg[k][i].done)?&CM->reg[k][i]:nullptr;
  const P*cp=&C[k][i];P cv,out;Bound bb;bool bbok=false;size_t at=0;bool reused=false;
  if(S){size_t ti=0;bool ok=true;
   for(;at<ops.size();at++){if(cp->empty())break;int op=ops[at];
    const P*after=(ti<S->tr.size()&&S->tr[ti].first==op)?&S->tr[ti].second:cp;
    bool dif=op<4?hd[i]:op<4+Z?hd[op-4]:((it%4==0)&&(it>0||op-4-Z==CM0->j0));
    if(dif){bool ex=op_eval(op,*cp,bb,bbok,out,k,i);
     if(ex?!(out==*after):(after!=cp&&!(*cp==*after))){if(ex)cv=move(out);else cv=*cp;cp=&cv;bbok=false;at++;ok=false;break;}}
    if(after!=cp){cp=after;ti++;bbok=false;}}
   if(ok){if(ti!=S->tr.size())throw runtime_error("memo trace");reused=true;}}
  if(!reused)for(;at<ops.size();at++){if(cp->empty())break;
   if(op_eval(ops[at],*cp,bb,bbok,out,k,i)){bbok=false;if(Rt){Rt->tr.emplace_back(ops[at],move(out));cp=&Rt->tr.back().second;}else{cv=move(out);cp=&cv;}}}
  if(Rt)Rt->done=true;
  if(CM){bool sm=reused;if(!sm&&S)sm=(S->tr.empty()?C[k][i]:S->tr.back().second)==*cp;same[k][i]=sm;if(!sm)tsame=false;}
  if(cp!=&C[k][i]&&C[k][i]!=*cp){changed=true;if(cp==&cv||reused)C[k][i]=move(*const_cast<P*>(cp));else C[k][i]=*cp;}
  if(!C[k][i].empty())any=true;}
 if(!any)return 1;P q;
 if(CM&&tsame)q=move(CM->q[i]);
 else{vector<HP>all;for(int k=0;k<B;k++)if(!C[k][i].empty())for(auto n:rows[k].fac){n.k+=mn(C[k][i],n);all.push_back(n);}q=safe(all,U);}
 if(RM){RM->q[i]=q;RM->tdone[i]=1;}
 HH[i].insert(HH[i].end(),q.begin(),q.end());HH[i]=hull(move(HH[i]));if(HH[i]!=H[i])changed=true;
 for(int j:O)if(j!=i&&meets(HH[i],H[j]))return 2;
 }H=move(HH);if(!changed)break;}"""
MEMO_STRUCTS = r"""// n31b search-only sibling memo (inc_report only, never the replay).  Two children of one parent that cut the same
// tile j0 start from the same state except that tile's rows, so the second child's rounds repeat most of the
// first child's work.  The first child records, per round and region (bin k, tile i), each clipping step that ran
// and its result; the second replays that trace and evaluates only the steps whose inputs can differ (the axes or
// ban of a tile whose hull differs, the D-rule regions of j0 in round 0).  A replayed region whose every such step
// gives the recorded polygon takes the recorded result; otherwise it continues from the first differing step as
// usual.  Each step is a function of its inputs, so every answer is byte-identical to the unmemoized engine.
struct Memo{struct Reg{vector<pair<int,P>> tr;bool done=false;};struct Round{vector<P> H;vector<vector<Reg>> reg;vector<P> q;vector<char> tdone;};array<I,3> cut;int j0=-1;bool fban_ok=false;vector<vector<vector<HP>>> Fban;vector<char> fk;vector<Round> rounds;};
static Memo*g_rec=nullptr;static Memo*g_cmp=nullptr;
"""

def memo_rounds(source, main):
    subs = [(MEMO_ROUND_OLD, MEMO_ROUND), ("struct Ban{vector<HP> p;Bound b;};", "struct Ban{vector<HP> p;Bound b;bool ready=false;};"),
            ("struct Row{", MEMO_STRUCTS + "struct Row{")]
    msubs = [("#include <list>", "#include <list>\n#include <deque>"),
             (r"""restr.assign(1,cuts[p]);rc=cur.run(O,R,where,it);""", r"""{string mk=keys[p]+"#"+to_string(cuts[p][0]);auto f=memo.find(mk);g_rec=nullptr;g_cmp=nullptr;if(f!=memo.end()){if(f->second.cut!=cuts[p])g_cmp=&f->second;}else if(MCAP>0){while(memo.size()>=MCAP&&!morder.empty()){memo.erase(morder.front());morder.pop_front();}Memo m;m.cut=cuts[p];m.j0=cuts[p][0];auto z=memo.emplace(mk,move(m));morder.push_back(mk);g_rec=&z.first->second;}restr.assign(1,cuts[p]);rc=cur.run(O,R,where,it);bool used=g_cmp!=nullptr;g_rec=nullptr;g_cmp=nullptr;if(used)memo.erase(mk);}"""),
             ("using Item=pair<string,Engine>;", "map<string,Memo> memo;deque<string> morder;const size_t MCAP=%d; using Item=pair<string,Engine>;" % INC_MEMO)]
    for a, b in subs:
        assert source.count(a) == 1, ("memo anchor", a[:60])
        source = source.replace(a, b)
    for a, b in msubs:
        assert main.count(a) == 1, ("memo anchor", a[:60])
        main = main.replace(a, b)
    return source, main

def inc_program(native, plain, fast):
    head = "int main(int ac,char**av){"
    for name, source, pool in (("inc_plain", plain, False), ("inc_report", fast, POOL_ENGINE)):
        assert source.count(head) == 1
        main = INC_MAIN
        if name == "inc_report" and os.environ.get("ENGINE_DIAG_ROUNDS"):
            source, main = diag_rounds(source, main)
        elif name == "inc_report" and INC_MEMO:
            source, main = memo_rounds(source, main)
        path = native/(name + ".cc")
        path.write_text(source[:source.index(head)] + main)
        extra = [str(native/"fast_pool.cc")] if pool else []
        subprocess.run(["g++", *CXXFLAGS, "-w", str(path)] + extra + ["-o", str(native/name)], check=True)

def inc_replay_class(mask, entry, native, tables, span=None):
    """Replay one class whose tree the incremental engine made: one inc_plain process (report's unchanged rules,
    the incremental driver) answers the leaves in tree order, so every leaf state is derived top-down from the
    root by the same rule the search used.  Engine leaves must close (C or F); guard leaves must be open, and
    their boxes must pass verify_band / verify_pigeon, as in the from-scratch replay.  span=(a, b): only leaves
    a <= i < b of the tree order (S31_EXACT_ROUTE.md section 38); every answer depends on the leaf's own path only."""
    R = entry["engine"]["child_rounds"]
    leaves = tree_leaves(mask, entry)
    if span is not None:
        from itertools import islice
        leaves = islice(leaves, *span)
    leaves = list(leaves)
    assert span is None or len(leaves) == span[1] - span[0], ("block of leaves past the tree's end", hex(mask), span)
    proc = subprocess.Popen([str(native/"inc_plain"), str(tables[64]), str(R), "512"], stdin=subprocess.PIPE,
                            stdout=subprocess.PIPE, text=True, bufsize=1)
    out = []
    try:
        for b, pars, mode, path in leaves:
            assert b == 64, ("incremental leaf off the 64-bin table", hex(mask), path)
            proc.stdin.write(input_line(mask, pars, path)); proc.stdin.flush()
            lines = []
            while not lines or lines[-1].split(" ", 1)[0] not in ("OPEN", "C", "F"):
                line = proc.stdout.readline()
                assert line, ("inc_plain stopped", hex(mask), path)
                lines.append(line.rstrip("\n"))
            stage, reason, who, step, bins = lines[-1].split()
            if isinstance(mode, tuple) and stage == "OPEN":     # a guard leaf the engine closes is checked as an
                assert reason == "0", ("Guard leaf not open", hex(mask), path)   # engine leaf below (GUARD_PRE=2)
                grid, boxes = parse_boxes(lines[:-1])
                if mode[0] == "pigeon":
                    lns, tiles, *split = json.loads(mode[2])
                    assert grid % b == 0 and set(tiles) <= set(boxes)
                    assert verify_pigeon(grid, boxes, mode[1], lns, tiles, split), ("Pigeonhole guard fails", hex(mask), path)
                    out.append([format(mask, "x"), [list(c) for c in path], "P", mode[1], len(tiles), grid])
                else:
                    _, axis, tiles = mode
                    assert grid % b == 0 and set(tiles) <= set(boxes)
                    assert verify_band(grid, boxes, axis, tiles), ("Band guard fails", hex(mask), path)
                    out.append([format(mask, "x"), [list(c) for c in path], "G", axis, list(tiles), grid])
                continue
            assert stage in ("C", "F") and reason in ("1", "2") and int(who) in owners(mask), ("Unresolved", hex(mask), path)
            assert 0 <= int(step) < (max(pars[0], R) if stage == "C" else pars[3])
            assert (int(bins) == b if stage == "C" else 2 <= int(bins) <= pars[2])
            out.append([format(mask, "x"), [list(c) for c in path], stage, int(reason), int(who), int(step), int(bins)])
    finally:
        proc.stdin.close(); proc.wait()
    return out

def mirror_cut(mask):
    """Mirror reduction (GUARD_SYM=1, default; after the reflection used inside a case of Mira Cult's n = 18 proof).
    The mirror x -> 6 - x maps the marks to themselves, a packing of disjoint open boxes in [0, 6]^2 to another one,
    and nearest-mark ownership to nearest-mark ownership (the box's own max norm is mirror-equivariant), so a packing
    of class C maps to one of class mirror(C), the box owning mark m going to the box owning mirror(m).  If C is
    fixed by the mirror and owns a mark j on the line x = 3, every packing of C or its image has box j's centre at
    x <= 3.  So C is excluded by excluding C with the cut (j, 0, 3_000_000): x_j <= 3.  Returns that cut (j the
    owned mark on x = 3 in the middle by height), or None if C is not fixed or owns no mark on the line."""
    pts = marks(SPEC)
    sig = [pts.index((SIDE - x, y)) for x, y in pts]
    own = set(owners(mask))
    if {sig[i] for i in own} != own:
        return None
    fixed = sorted((pts[i][1], i) for i in own if sig[i] == i)
    if not fixed:
        return None
    return (fixed[len(fixed)//2][1], 0, int(SIDE*1_000_000)//2)

def engine_argv(program, table):
    argv = [str(program), str(table)]
    if Path(program).name.startswith("inc_"):
        assert ENGINE_INC, "incremental engine without ENGINE_INC"
        argv += [str(ENGINE_INC), str(INC_CACHE)]
    return argv
FAST_HELPER = r"""
// n31b search-only fast path: skip clipping calls whose result is provably the input polygon.
static inline bool nih_unchanged(const P&p,const vector<HP>&fs){
 size_t n=fs.size(),s=0;
 for(const auto&v:p){size_t t=s;bool hit=false;
  for(size_t c=0;c<n;c++){if(eval(fs[t],v)>=0){hit=true;break;}if(++t==n)t=0;}
  if(!hit)return false;s=t;}
 return true;}
static inline void fast_remove(P&p,const Ban&f){
 if(p.empty()||f.p.empty())return;
 auto h=bbox(p);if(h.r<=f.b.l||h.l>=f.b.r||h.t<=f.b.b||h.b>=f.b.t)return;
 if(nih_unchanged(p,f.p))return;
 p=noninterior_hull(p,f.p);}
"""

def fast_program(native, source):
    plain = source
    changes = [("struct DPt{double x,y;};", FAST_HELPER + "struct DPt{double x,y;};"),
               ("for(int j:O)if(j!=i&&!p.empty())p=remove_forbidden(p,bans[k][j]);",
                "for(int j:O)if(j!=i&&!p.empty())fast_remove(p,bans[k][j]);"),
               ("p=noninterior_hull(p,fs);", "if(!nih_unchanged(p,fs))p=noninterior_hull(p,fs);")]
    if LIN_SUPPORT:
        changes += LIN_CHANGES
    for old, new in changes:
        assert source.count(old) == 1, old
        source = source.replace(old, new)
    path = native/"fast_report.cc"
    path.write_text(source)
    extra = []
    if POOL_ENGINE:
        (native/"fast_pool.cc").write_text(POOL_SOURCE)
        extra = [str(native/"fast_pool.cc")]
    subprocess.run(["g++", *CXXFLAGS, str(path)] + extra + ["-o", str(native/"fast_report")], check=True)
    if POOL_ENGINE and not (native/"fast_pool.cc").exists():
        (native/"fast_pool.cc").write_text(POOL_SOURCE)
    inc_program(native, plain, source)

def search_program(native):
    if ENGINE_INC:
        return native/("inc_report" if FAST_ENGINE else "inc_plain")
    return native/("fast_report" if FAST_ENGINE else "report")

import threading as _threading
_engines = _threading.local()

def run_search(program, table, mask, settings, path=()):
    """run_native(program, table, mask, settings, path, True), through one long-lived process per thread."""
    if not PERSIST_ENGINE:
        return run_native(program, table, mask, settings, path, True)
    procs = getattr(_engines, "procs", None)
    if procs is None:
        procs = _engines.procs = {}
    key = (str(program), str(table))
    p = procs.get(key)
    if p is None or p.poll() is not None:
        p = procs[key] = subprocess.Popen(engine_argv(program, table), stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                          stderr=subprocess.PIPE, text=True, bufsize=1)
    p.stdin.write(input_line(mask, settings, path))
    p.stdin.flush()
    lines = []
    while True:
        line = p.stdout.readline()
        if not line:
            procs.pop(key, None)
            p.wait()
            raise subprocess.CalledProcessError(p.returncode, [str(program), str(table)], stderr=p.stderr.read())
        lines.append(line.rstrip("\n"))
        if lines[-1].split(" ", 1)[0] in ("OPEN", "C", "F"):
            break
    stage, reason, who, step, bins = lines[-1].split()
    if stage == "OPEN":
        assert reason == "0"
        return None, parse_boxes(lines[:-1])
    assert stage in ("C","F") and reason in ("1","2") and int(who) in owners(mask)
    assert 0 <= int(step) < (settings[0] if stage == "C" else settings[3])
    return (stage,int(reason),int(who),int(step),int(bins)), None

STORE_VERSION = 1      # bump when the engine's or the guards' semantics change, so old subtrees are not resumed

def _path_key(path):
    return hashlib.blake2b(";".join("%d,%d,%d" % tuple(c) for c in path).encode(), digest_size=16).digest()

class SubtreeStore:
    """Resumable classes (GUARD_STORE=dir, an absolute path).  Closed subtrees of the guard search go to
    <dir>/<mask>.jsonl, keyed by their path from the class root, so a class stopped by CLASS_SECONDS, a deadline or a
    kill resumes where it was, and the work pool (POOL) shares them between processes.  A subtree is written when it
    closes with at least GUARD_STORE_MIN nodes; a subtree already written inside it is written as {"ref": 1}, so the
    file holds each node about once.  Rule decisions (GUARD_RULE=auto, GUARD_AUTO_SUB) are kept too, and so is
    the cut of every node left open (pool hand-back, time cap, SIGTERM), so a resumed search, a pool item or the
    assembly cuts there as the stopped search did, even when the choice depends on history (GUARD_RB).  In memory there is only an index (path hash -> line offset); subtrees are
    read back from the file when needed.  Soundness does not rest on the store: a stored subtree is an ordinary
    closed subtree, and the replay re-derives every state from the root.  The fingerprint (table bytes, engine,
    angle grid, side key, STORE_VERSION) only keeps out subtrees that would not replay under this run's engine."""
    _open, _lock = {}, _threading.Lock()
    @classmethod
    def open(cls, folder, mask, fingerprint):
        folder = Path(folder)
        assert folder.is_absolute(), ("GUARD_STORE must be an absolute path", str(folder))
        fp = hashlib.sha256(json.dumps(fingerprint, sort_keys=True).encode()).hexdigest()[:16]
        with cls._lock:                                    # one instance per file and fingerprint in a process
            s = cls._open.get((folder, mask, fp))
            if s is None:
                s = cls._open[(folder, mask, fp)] = cls(folder/f"{mask:x}.jsonl", fp)
        s.refresh()
        return s
    def __init__(self, path, fp):
        self.path, self.fp, self.lock = path, fp, _threading.Lock()
        self.index, self.rules, self.cuts, self.skipped, self.offset = {}, {}, {}, 0, 0
        self.path.parent.mkdir(parents=True, exist_ok=True)
    def refresh(self):
        """Index the lines appended since the last refresh (by this process or another)."""
        import fcntl
        if not self.path.exists():
            return
        with self.lock, self.path.open("rb") as fh:
            fcntl.flock(fh, fcntl.LOCK_SH)
            try:
                fh.seek(self.offset)
                data = fh.read()
            finally:
                fcntl.flock(fh, fcntl.LOCK_UN)
            end, pos = data.rfind(b"\n") + 1, self.offset
            for line in data[:end].split(b"\n")[:-1]:
                at, pos = pos, pos + len(line) + 1
                try:
                    r = json.loads(line)
                except ValueError:
                    continue                               # a line cut short by a kill
                if r.get("fp") != self.fp:
                    self.skipped += 1
                elif "rule" in r:
                    self.rules[tuple(tuple(c) for c in r["at"])] = r["rule"]
                elif "cut_at" in r:
                    self.cuts[_path_key(r["cut_at"])] = tuple(r["cut"])
                elif "tree" in r:
                    self.index[_path_key(r["path"])] = (at, len(line))
            self.offset += end
    def has(self, path):
        return _path_key(path) in self.index
    def _append(self, record):
        import fcntl
        data = (json.dumps(record, separators=(",", ":")) + "\n").encode()
        with self.lock, self.path.open("ab+") as fh:
            fcntl.flock(fh, fcntl.LOCK_EX)                 # other processes may search the same class
            try:
                fh.seek(0, 2)
                at = fh.tell()
                if at:
                    fh.seek(-1, 2)
                    if fh.read(1) != b"\n":                # end a line a kill cut short
                        data, at = b"\n" + data, at + 1
                fh.write(data)
                fh.flush()
            finally:
                fcntl.flock(fh, fcntl.LOCK_UN)
        return at, len(data) - 1 - (data[:1] == b"\n")
    def load(self, path):
        with self.path.open("rb") as fh:
            def chunk(p):
                at, n = self.index[_path_key(p)]
                fh.seek(at)
                return json.loads(fh.read(n))["tree"]
            def walk(t, p):
                if t.get("ref"):
                    return walk(chunk(p), p)
                if "children" not in t:
                    return t
                tile, axis, value = t["cut"]
                return {"cut": t["cut"], "children": [walk(c, p + ((tile, axis + b, value),)) for b, c in enumerate(t["children"])]}
            return walk(chunk(path), path)
    def save(self, path, tree):
        def walk(t, p):
            if "children" not in t:
                return t
            if p != path and self.has(p):
                return {"ref": 1}
            tile, axis, value = t["cut"]
            return {"cut": t["cut"], "children": [walk(c, p + ((tile, axis + b, value),)) for b, c in enumerate(t["children"])]}
        self.index[_path_key(path)] = self._append({"fp": self.fp, "path": [list(c) for c in path], "tree": walk(tree, path)})
    def get_cut(self, path):
        return self.cuts.get(_path_key(path))
    def save_cut(self, path, cut):
        self._append({"fp": self.fp, "cut_at": [list(c) for c in path], "cut": list(cut)})
        self.cuts[_path_key(path)] = tuple(cut)
    def save_rule(self, at, rule, got):
        self._append({"fp": self.fp, "at": [list(c) for c in at], "rule": rule, "got": got})
        self.rules[at] = rule

_pool_stop = [False]   # set by SIGTERM in a pool worker: the running item hands its open nodes back
_pseudo = {}           # reliability branching (GUARD_RB): per class, (tile, axis) -> [n, closed, min gain, sum gain]
POOL_OPEN = {"pool_open": True}   # find()'s answer for a node left to the pool (compared by identity, never written)

_table_sha = {}
_class_rules = {}

def class_rules(path):
    """GUARD_RULES=file (absolute): {mask: rule} or the rule race's rules.json ({mask: {"rule": ...}}); classes
    without a decided rule are left out, so they keep GUARD_RULE."""
    if path not in _class_rules:
        assert Path(path).is_absolute(), ("GUARD_RULES must be an absolute path", path)
        raw = json.loads(Path(path).read_text())
        _class_rules[path] = {m: (v.get("rule") if isinstance(v, dict) else v) for m, v in raw.items()}
        _class_rules[path] = {m: v for m, v in _class_rules[path].items() if v}
    return _class_rules[path]

def class_root(mask):
    """The path the class's search starts from: the mirror cut for a mirror-fixed class (GUARD_SYM=1), else ()."""
    sym = mirror_cut(mask) if os.environ.get("GUARD_SYM", "1") == "1" else None
    return (sym,) if sym else ()

def guard_search_case(mask, native, tables, record=None, item=None):
    # Guard-directed search for the box form at side 6: one engine call per node, cuts from guard_cut, depth <= 31.
    # item (the work pool): dict(path=absolute path, limit=node budget or None, deadline=monotonic time or None).
    # The search then starts at item["path"]; past the budget or the deadline it stops descending, writes the closed
    # subtrees it has to the store and returns the open nodes as "pending".  With limit None it assembles the class
    # from the store (the subtree at the path is loaded whole) and returns its entry.  Returns a dict, see the end.
    import time as _t
    limit = float(os.environ.get("CLASS_SECONDS", "0"))
    deadline = _t.monotonic() + limit if limit > 0 else None
    if item is not None:
        deadline = item["deadline"]
    bins, settings = 64, tuple(int(v) for v in os.environ.get("GUARD_SETTINGS", "70,4,128,24").split(","))
    slow = (170, 8, 512, 75)
    max_depth = int(os.environ.get("GUARD_DEPTH", "63"))
    assert max_depth < MAX_PATH
    budget0 = int(os.environ.get("GUARD_BUDGET", "0"))       # 0: no budget, stop at the first failure
    store, store_min = None, int(os.environ.get("GUARD_STORE_MIN", "32"))
    if os.environ.get("GUARD_STORE") and not (budget0 or os.environ.get("GUARD_PROBES") or os.environ.get("GUARD_FRONTIER")):
        assert store_min >= 2
        table = str(tables[bins])
        if table not in _table_sha:
            _table_sha[table] = hashlib.sha256(Path(table).read_bytes()).hexdigest()
        fingerprint = dict(version=STORE_VERSION, side=SIDE_KEY, mask=f"{mask:x}", bins=bins,
                           engine={"kind": "inc", "child_rounds": ENGINE_INC} if ENGINE_INC else "classic",
                           table=_table_sha[table])
        store = SubtreeStore.open(os.environ["GUARD_STORE"], mask, fingerprint)
        if item is None:
            print("guard store", f"{mask:x}", store.path, "fingerprint", store.fp, "subtrees", len(store.index),
                  "rules", len(store.rules), "other fingerprints", store.skipped, flush=True)
    assert item is None or (store is not None and not budget0), "a pool item needs GUARD_STORE and no GUARD_BUDGET"
    lazy = item is not None and item["limit"] is not None  # pool items leave stored subtrees in the store
    left, pending, over = [item["limit"] if lazy else None], [], [False]
    def closed(answer, state, pars):
        if answer:
            return {"end": [bins, list(pars), 1]}
        g = band_guard(state)
        if g:
            return {"guard": [bins, list(pars), g[0], g[1]]}
        if PIGEON:
            q = pigeon_guard(state)
            if q:
                stats["pigeon"] += 1
                if len(q) > 3:
                    stats["pigeon_split"] += 1
                return {"pigeon": [bins, list(pars), *q]}
        return None
    stats = Counter()
    parent_of = {}
    rule_box = [os.environ.get("GUARD_RULE", "count")]     # this class's cut rule; "auto" is decided below
    if os.environ.get("GUARD_RULES"):                      # per-class rules (the rule race's rules.json) over GUARD_RULE
        rule_box[0] = class_rules(os.environ["GUARD_RULES"]).get(f"{mask:x}", rule_box[0])
    assert rule_box[0] in ("count", "sum", "fullrow", "fullrow2", "auto"), rule_box[0]
    def base_choose(state, path=()):
        cut, kind = line_choose(mask, state, bins) if os.environ.get("SEARCH") == "line" else (None, None)
        if cut is None and os.environ.get("GUARD_CUTRULE") == "pigeon":
            cut, kind = pigeon_cut(state, bins), "angle"
        if cut is None:
            cut, kind = guard_cut(state, bins, rule=rule_for(path)), "guard"
        if cut is None:
            options = candidates(state, bins)
            cut, kind = (options[0], "wide") if options else (None, None)
        return cut, kind
    # Strong branching above depth GUARD_SB_DEPTH: try the children of a few candidate cuts (the rule's own cut,
    # cuts toward the next-best lines, the wall-line cut, the widest cut) and keep the cut whose children close or
    # band best.  The kept cut's two child evaluations are cached and reused, so only the losers cost extra.
    import threading
    sb_depth, sb_k = int(os.environ.get("GUARD_SB_DEPTH", "0")), int(os.environ.get("GUARD_SB_K", "3"))
    cache, calls, lock, local = {}, Counter(), threading.Lock(), threading.local()
    sb_lazy = os.environ.get("GUARD_SB_LAZY", "1") == "1"      # keep the first cut that closes a child
    trial = tuple(int(v) for v in os.environ.get("GUARD_SB_SETTINGS", ",".join(map(str, settings))).split(","))
    reuse = trial == settings                              # trials at the search's settings double as child calls
    def timed(pars, path, key):
        t0 = _t.monotonic()
        out = run_search(search_program(native), tables[bins], mask, pars, path)
        with lock:
            calls[key] += 1
            calls["seconds_" + key] += _t.monotonic() - t0
        return out
    def evaluate(path):
        with lock:
            hit = cache.pop(path, None)
        return hit if hit is not None else timed(settings, path, "engine")
    def strength(answer, state):
        return None if closed(answer, state, settings) else max(p[0] for p in band_profile(state))
    # Cut rule per subtree (GUARD_AUTO_SUB=E): at each open node of depth E the rule is decided again for its
    # subtree, by the same two-rule probe as GUARD_RULE=auto, GUARD_AUTO_SUB_DEPTH levels deep.
    sub_E, sub_D = int(os.environ.get("GUARD_AUTO_SUB", "0")), int(os.environ.get("GUARD_AUTO_SUB_DEPTH", "5"))
    sub_rule, cache_probes = {}, [True]                    # cache_probes: off in the samplers (nodes never revisited)
    def rule_for(path):
        r = getattr(local, "probe_rule", None)
        if r is None and sub_E and len(path) >= sub_E:
            with lock:
                r = sub_rule.get(path[:sub_E]) or (store.rules.get(path[:sub_E]) if store else None)
        return r or rule_box[0]
    def rule_probe(start, D, start_state=None):
        """Expand the tree below start breadth-first to depth D under count and under fullrow; return the rule
        with more closed measure (ties: count), the measures, and the engine calls made.  The kept rule's
        nodes are cached for the search, which visits them all; states are large, so nothing else is kept."""
        seen, got, made, visited = {}, {}, 0, {}
        if start_state is not None:
            seen[start] = (False, start_state)
        for rule in ("count", "fullrow"):
            local.probe_rule = rule
            visited[rule] = set()
            try:
                level, cm = [start], 0.0
                for depth in range(D + 1):
                    nxt = []
                    for path in level:
                        if path not in seen:
                            seen[path] = timed(settings, path, "engine")
                            made += 1
                        answer, state = seen[path]
                        visited[rule].add(path)
                        if closed(answer, state, settings):
                            cm += 2.0**-depth
                            continue
                        if depth == D:
                            continue
                        cut, _ = choose(state, path)
                        if cut is None:
                            continue
                        tile, axis, value = cut
                        nxt += [path + ((tile, axis, value),), path + ((tile, axis + 1, value),)]
                    level = nxt
                    if not level:
                        break
            finally:
                local.probe_rule = None
            got[rule] = round(cm, 6)
        best = "fullrow" if got["fullrow"] > got["count"] else "count"
        if cache_probes[0]:
            with lock:
                cache.update((q, seen[q]) for q in visited[best] if q != start or start_state is None)
        return best, got, made
    # Reliability branching (GUARD_RB=1, GUARD_RB_ETA, GUARD_RB_LOOKAHEAD, GUARD_RB_DEPTH; after SCIP's default rule).
    # The candidates are strong branching's.  A candidate's key is (tile, axis); its pseudocost is the mean, over
    # the branchings seen so far in this class (trials and real ones), of (children closed, smaller child gain,
    # summed child gain), where a child's gain is its band minus the parent's, 6 - band if it closes.  A key with
    # fewer than ETA observations gets a trial (both children at the trial settings, strong branching's score); a
    # reliable one is scored by its pseudocost; trials stop at a closing child (GUARD_SB_LAZY) or when the best has
    # not changed for LOOKAHEAD candidates.  The children of the kept cut are evaluated at once (the search needs
    # them anyway) and observed.  The choice depends on history, so open nodes keep their cuts in the store.
    rb_on = os.environ.get("GUARD_RB", "0") == "1"
    rb_eta, rb_look = int(os.environ.get("GUARD_RB_ETA", "2")), int(os.environ.get("GUARD_RB_LOOKAHEAD", "3"))
    rb_depth = int(os.environ.get("GUARD_RB_DEPTH", str(MAX_PATH)))
    pc = _pseudo.setdefault(f"{mask:x}", {})
    def rb_score(res, B):
        g, nc = [], 0
        for answer, st in res:
            if closed(answer, st, settings):
                nc, g = nc + 1, g + [6 - B]
            else:
                g.append(max(q[0] for q in band_profile(st)) - B)
        return nc, min(g), sum(g)
    def rb_value(nc, mg, sg):                              # the order of strong branching's (closed, min, sum)
        return 1000*nc + 100*mg + sg
    def rb_observe(c, comp):
        with lock:
            e = pc.setdefault((c[0], c[1]), [0, 0.0, 0.0, 0.0])
            e[0] += 1; e[1] += comp[0]; e[2] += comp[1]; e[3] += comp[2]
    def rb_estimate(c):
        with lock:
            e = pc.get((c[0], c[1]))
            return None if not e or e[0] < rb_eta else rb_value(e[1]/e[0], e[2]/e[0], e[3]/e[0])
    def rb_choose(state, path, cands, cut, kind):
        B = max(q[0] for q in band_profile(state))
        best, trials, since = None, 0, 0
        for c in cands:
            est, res = rb_estimate(c), None
            if est is None:
                res = [timed(trial, path + ((c[0], c[1] + b, c[2]),), "sb") for b in (0, 1)]
                trials += 1
                comp = rb_score(res, B)
                rb_observe(c, comp)
                est = rb_value(*comp)
            if best is None or est > best[0]:
                best, since = (est, c, res), 0
            else:
                since += 1
            if (res is not None and comp[0] >= 1 and sb_lazy) or since >= rb_look:
                break
        _, c, res = best
        kids = [path + ((c[0], c[1] + b, c[2]),) for b in (0, 1)]
        reused = res is not None and reuse
        if not reused:                                     # the kept children, at the search's settings
            fresh = [timed(settings, kid, "engine") for kid in kids]
            if res is None:
                rb_observe(c, rb_score(fresh, B))
            res = fresh
        if cache_probes[0]:
            with lock:
                cache.update(zip(kids, res))
        local.extra = 2*trials - (2 if reused else 0)      # trial calls this choice adds to the full tree
        with lock:
            stats["rb_trials"] += trials
            stats["rb_nodes"] += 1
        return c, kind if c == cut else "rb"
    def choose(state, path=()):
        if sub_E and len(path) == sub_E and getattr(local, "probe_rule", None) is None:
            with lock:
                known = path in sub_rule
            if not known:
                r, made = (store.rules.get(path) if store else None), 0
                if r is None:
                    r, got, made = rule_probe(path, sub_D, state)
                    if store:
                        store.save_rule(path, r, got)
                with lock:
                    sub_rule[path] = r
                    stats["sub_rule_" + r] += 1
                local.probe_n = getattr(local, "probe_n", 0) + made
        local.extra = 0                                    # engine calls this choice adds to the full tree
        cut, kind = base_choose(state, path)
        use_rb = rb_on and len(path) < rb_depth and getattr(local, "probe_rule", None) is None
        if cut is None or (len(path) >= sb_depth and not use_rb):
            return cut, kind
        cands = [cut] + guard_cut(state, bins, sb_k, rule=rule_for(path))
        for line in line_plan(mask):
            if line[0] in WALL_LINES:
                c = line_cut(line, state, bins)
                if c not in ("broken", None):
                    cands.append(c)
                    break
        cands += candidates(state, bins)[:1]
        if use_rb:
            return rb_choose(state, path, list(dict.fromkeys(cands)), cut, kind)
        best, tried = None, 0
        for c in dict.fromkeys(cands):
            tried += 1
            tile, axis, value = c
            kids = [path + ((tile, axis + b, value),) for b in (0, 1)]
            res = [timed(trial, kid, "sb") for kid in kids]
            st = [strength(*r) for r in res]
            bands = [s for s in st if s is not None]
            score = (2 - len(bands), min(bands, default=99), sum(bands))
            if best is None or score > best[0]:
                best = (score, c, kids, res)
            if not bands or (sb_lazy and len(bands) < 2):
                break
        local.extra = 2*(tried - 1) if reuse else 2*tried  # trial calls this choice adds to the full tree
        _, c, kids, res = best
        if reuse:                                          # the kept pair is reused as the children's evaluation
            with lock:
                cache.update(zip(kids, res))
        return c, kind if c == cut else "sb"
    def account(tree, depth):
        # The stats a stored subtree's nodes would have added had they been searched here (cut kinds excepted).
        if "children" in tree:
            stats["resumed_cuts"] += 1
            return 1 + sum(account(c, depth + 1) for c in tree["children"])
        stats["max_depth"] = max(stats["max_depth"], depth)
        stats["closed_measure"] = round(stats["closed_measure"] + 2.0**-depth, 6)
        if next(iter(tree.values()))[1] != list(slow):    # depth-limit leaves count in closed measure only
            stats["engine" if "end" in tree else "guard"] += 1
            stats[f"leaf_depth_{depth//4*4}"] += 1
        return 1
    def find(path, depth, budget=None):
        ps = parent_of.pop(path, None) if PRE else None
        if (deadline and _t.monotonic() > deadline) or (item is not None and _pool_stop[0]):
            if item is None:
                raise ClassTimeout(f"time cap {mask:x}")
            over[0] = True                                 # a pool item hands the rest back
        if budget is not None and budget < 1:
            stats["open_budget"] = round(stats["open_budget"] + 2.0**-depth, 6)
            stats["used"] = 0
            return None
        if store is not None and store.has(path):
            if lazy:
                stats["resumed_subtrees"] += 1
                stats["used"] = 0
                return {"ref": 1}
            tree = store.load(path)
            n = account(tree, depth)
            stats["nodes"] += n
            stats["resumed_nodes"] += n
            stats["resumed_subtrees"] += 1
            stats["used"] = n
            return tree
        if over[0]:
            pending.append(path)
            return POOL_OPEN
        nodes0 = stats["nodes"]
        pre = None
        if ps is not None:
            cs = apply_cut(ps, path[-1], bins)
            pre = band_guard(cs) if all(cs[1].values()) else ("empty",)
            if PRE == 2 and pre is not None and pre[0] != "empty":
                stats["nodes"] += 1
                stats["pre_skip"] += 1
                stats["guard"] += 1
                stats["max_depth"] = max(stats["max_depth"], depth)
                stats[f"leaf_depth_{depth//4*4}"] += 1
                stats["closed_measure"] = round(stats["closed_measure"] + 2.0**-depth, 6)
                stats["used"] = 1
                if stats["nodes"] % 200 == 0:
                    print("guard progress", f"{mask:x}", dict(stats), flush=True)
                return {"guard": [bins, list(settings), pre[0], pre[1]]}
        answer, state = evaluate(path)
        if lazy:
            left[0] -= 1
            over[0] = over[0] or left[0] <= 0
        stats["nodes"] += 1
        stats["max_depth"] = max(stats["max_depth"], depth)
        if stats["nodes"] % 200 == 0:
            print("guard progress", f"{mask:x}", dict(stats), flush=True)
        done = closed(answer, state, settings)
        if ps is not None:
            stats["pre_" + ("none" if pre is None else "empty" if pre[0] == "empty" else "fire") + "_" +
                  ("open" if not done else "C" if "end" in done else "G")] += 1
        if done:
            stats["engine" if "end" in done else "guard"] += 1
            stats[f"leaf_depth_{depth//4*4}"] += 1
            stats["closed_measure"] = round(stats["closed_measure"] + 2.0**-depth, 6)
            stats["used"] = 1
            return done
        if depth >= max_depth:
            answer, sstate = run_search(search_program(native), tables[bins], mask, slow, path)
            done = closed(answer, sstate, slow)
            if done is None and record is not None and len(record) < 1000:
                record.append(dict(path=[list(c) for c in path], depth=depth, slow=True, **branch_stats(sstate)))
            if done is None:
                stats["open_depth"] = round(stats["open_depth"] + 2.0**-depth, 6)
            else:
                stats["closed_measure"] = round(stats["closed_measure"] + 2.0**-depth, 6)
            stats["used"] = 1
            return done
        stored_cut = store.get_cut(path) if store is not None else None
        cut, kind = (stored_cut, "stored") if stored_cut else choose(state, path)
        if cut is None:
            stats["open_stuck"] = round(stats["open_stuck"] + 2.0**-depth, 6)
            stats["used"] = 1
            return None
        stats[kind + "_cut"] += 1
        if os.environ.get("GUARD_TRACE") and depth >= int(os.environ["GUARD_TRACE"]) and stats["traced"] < 40:
            stats["traced"] += 1
            prof = band_profile(state)
            rows = state[1][cut[0]]
            print("trace", f"{mask:x}", "depth", depth, "cut", kind, cut, "band", [b[0] for b in prof],
                  "line", [b[1] for b in prof], "tile bins", sorted({r[0]*bins//state[0] for r in rows})[:3], "...",
                  len({r[0]*bins//state[0] for r in rows}), "x", min(r[1] for r in rows), max(r[2] for r in rows),
                  "y", min(r[3] for r in rows), max(r[4] for r in rows), flush=True)
        tile, axis, value = cut
        children, used = [], 1
        try:
            for direction in (axis, axis + 1):
                share = None if budget is None else ((budget - used)//2 if direction == axis else budget - used)
                if PRE:
                    parent_of[path + ((tile, direction, value),)] = state
                tree = find(path + ((tile, direction, value),), depth + 1, share)
                used += stats["used"]
                if tree is None and record is not None and len(record) < 1000 and budget is None:
                    record.append(dict(path=[list(c) for c in path], depth=depth, failed_child=direction, **branch_stats(state)))
                if tree is None and budget is None:
                    return None
                children.append(tree)
        except ClassTimeout:                               # the resumed search must cut here as this one did
            if store is not None and not stored_cut:
                store.save_cut(path, cut)
            raise
        stats["used"] = used
        if None in children:
            return None
        if any(c is POOL_OPEN for c in children):     # out of budget: keep the closed children, the rest is pending
            if not stored_cut:
                store.save_cut(path, cut)
            for b, c in enumerate(children):
                if c is not POOL_OPEN and not c.get("ref"):
                    store.save(path + ((tile, axis + b, value),), c)
            return POOL_OPEN
        tree = {"cut": [tile, axis, value], "children": children}
        if store is not None and stats["nodes"] - nodes0 >= store_min:
            store.save(path, tree)
        return tree
    root = tuple(tuple(c) for c in json.loads(os.environ.get("GUARD_ROOT", "[]")))   # probe a subtree only
    if item is not None:
        root = tuple(tuple(c) for c in item["path"])
    base_root = class_root(mask)
    sym = base_root[0] if base_root else None
    if sym and root[:1] != base_root:
        assert item is None, ("pool item outside its class root", hex(mask), root)
        root = base_root + root
    if sym and item is None:
        print("guard mirror", f"{mask:x}", "class fixed by x -> 6 - x, searched below the cut", list(sym), flush=True)
    if rule_box[0] == "auto":
        # Per-class cut rule (GUARD_RULE=auto): expand the tree breadth-first to depth GUARD_AUTO_DEPTH under each
        # of count and fullrow, keep the rule whose tree has closed more measure (ties: count).  Neither rule
        # dominates (section 14 of S31_EXACT_ROUTE.md) and the gap shows by depth 6.  The cut rule only steers
        # the search, so the certificate does not depend on it.  Expanded nodes are cached for the search.
        D = int(os.environ.get("GUARD_AUTO_DEPTH", "6"))
        saved, sub_E = sub_E, 0                            # no subtree decisions inside the root probe
        at = base_root if store else root                  # with a store, the class's rule, wherever we start
        if store and at in store.rules:                    # a resumed class keeps the rule it was searched with
            rule_box[0], got, made = store.rules[at], "stored", 0
        else:
            rule_box[0], got, made = rule_probe(at, D)
            if store:
                store.save_rule(at, rule_box[0], got)
        sub_E = saved
        local.probe_n = 0
        stats.clear()                                      # the probe's leaves are not the search's
        if made or item is None:
                print("guard auto rule", f"{mask:x}", "depth", D, "closed measure", got, "->", rule_box[0],
                  "probe calls", made, flush=True)
    if os.environ.get("GUARD_PROBES") or os.environ.get("GUARD_FRONTIER"):
        cache_probes[0] = False                            # subtree probes there: their nodes are not revisited
    if os.environ.get("GUARD_PROBES"):
        # Knuth's estimator: a random descent that stops at depth d has weight 2^d, so the mean of 2^(d+1) - 1
        # over descents is an unbiased estimate of the node count of the (deterministic) search tree.
        import random
        rng = random.Random(int(os.environ.get("GUARD_SEED", "1")))
        est, rows = [], []
        for i in range(int(os.environ["GUARD_PROBES"])):
            path, end = root, None
            while end is None:
                if deadline and _t.monotonic() > deadline:
                    break
                answer, state = evaluate(path)
                done = closed(answer, state, settings)
                if done:
                    end = "engine" if "end" in done else "guard"
                elif len(path) >= max_depth:
                    end = "depth"
                else:
                    cut, kind = choose(state, path)
                    if cut is None:
                        end = "stuck"
                    else:
                        tile, axis, value = cut
                        path = path + ((tile, axis + rng.randrange(2), value),)
            if end is None:
                break
            d = len(path) - len(root)
            est.append(2**(d + 1) - 1); rows.append((d, end))
            print("probe", f"{mask:x}", i, "depth", d, end, "running estimate", round(sum(est)/len(est)), flush=True)
        ds = sorted(d for d, _ in rows)
        print("probe summary", f"{mask:x}", list(root), "probes", len(rows), "node estimate", round(sum(est)/max(1, len(est))),
              "median depth", ds[len(ds)//2] if ds else None, "max depth", ds[-1] if ds else None,
              dict(Counter(e for _, e in rows)), flush=True)
        raise ValueError(f"Probe only {mask:x}")
    if os.environ.get("GUARD_FRONTIER"):
        # Heavy-subtree finder and stratified size estimate: expand the real tree breadth-first to depth K below
        # the root, then estimate each open frontier subtree with P Knuth descents (threads run engine calls).
        import random
        from concurrent.futures import ThreadPoolExecutor as Pool
        K, P = int(os.environ["GUARD_FRONTIER"]), int(os.environ.get("GUARD_FPROBES", "3"))
        seed = int(os.environ.get("GUARD_SEED", "1"))
        split = near_axis_split(bins)
        def summary(state):
            G, boxes = state
            kb = {x: {r[0]*bins//G for r in rows} for x, rows in boxes.items()}
            tilt_any = sorted(x for x, k in kb.items() if any(split <= b < bins - split for b in k))
            tilt_all = sorted(x for x, k in kb.items() if k and all(split <= b < bins - split for b in k))
            s = branch_stats(state)
            return dict(band=s["band"], band_tiles=s["band_tiles"], tilted_only=tilt_all, n_tilt_any=len(tilt_any),
                        live_bins=s["live_bins"], median_spread_um=s["median_spread_um"])
        def expand(path):
            answer, state = evaluate(path)
            done = closed(answer, state, settings)
            if done:
                return path, "engine" if "end" in done else "guard", None, None
            cut, kind = choose(state, path)
            return path, None if cut else "stuck", cut and (cut, kind), state
        def descend(job):
            path, (cut, kind), s = job
            rng, d = random.Random(s), 0
            local.cost, local.tcost = 0, 0                 # Knuth estimates of the subtree's main and trial calls
            local.probe_n = 0
            while True:
                tile, axis, value = cut
                path, d = path + ((tile, axis + rng.randrange(2), value),), d + 1
                answer, state = evaluate(path)
                done = closed(answer, state, settings)
                local.cost += 2**d
                if done:
                    return d, "engine" if "end" in done else "guard", (local.cost, local.tcost)
                if len(path) >= max_depth:
                    return d, "depth", (local.cost, local.tcost)
                cut, kind = choose(state, path)
                local.tcost += 2**d*local.extra
                local.cost += 2**d*local.probe_n           # subtree rule probes (GUARD_AUTO_SUB) are main calls
                local.probe_n = 0
                if cut is None:
                    return d, "stuck", (local.cost, local.tcost)
        level, nodes, ends, closed_m, frontier = [root], 0, Counter(), 0.0, []
        with Pool(int(os.environ.get("GUARD_THREADS", "3"))) as pool:
            for depth in range(K + 1):
                nxt = []
                for path, end, cc, state in pool.map(expand, level):
                    nodes += 1
                    if end in ("engine", "guard"):
                        ends[end] += 1
                        closed_m += 2.0**-depth
                    elif end == "stuck":
                        ends["stuck"] += 1
                    elif depth == K:
                        frontier.append((path, cc, state))
                    else:
                        tile, axis, value = cc[0]
                        nxt += [path + ((tile, axis, value),), path + ((tile, axis + 1, value),)]
                print("frontier level", f"{mask:x}", depth, "expanded", len(level), "closed measure", round(closed_m, 6),
                      dict(ends), flush=True)
                level = nxt
                if not level:
                    break
            bfs_calls, bfs_trials = calls["engine"], calls["sb"]
            jobs = [(path, cc, seed*1_000_003 + i*P + j) for i, (path, cc, _) in enumerate(frontier) for j in range(P)]
            outs = list(pool.map(descend, jobs))
        rows = []
        for i, (path, cc, state) in enumerate(frontier):
            got = outs[i*P:(i + 1)*P]
            est = sum(2**(d + 1) - 1 for d, _, _ in got)/P
            rows.append(dict(path=[list(c) for c in path], cut=list(cc[0]), kind=cc[1], estimate=est,
                             call_estimate=sum(c[0] for _, _, c in got)/P, trial_estimate=sum(c[1] for _, _, c in got)/P,
                             depths=[d for d, _, _ in got], ends=[e for _, e, _ in got], **summary(state)))
        rows.sort(key=lambda r: -r["estimate"])
        total = nodes + sum(r["estimate"] - 1 for r in rows)
        total_calls = bfs_calls + sum(r["call_estimate"] for r in rows)
        total_trials = bfs_trials + sum(r["trial_estimate"] for r in rows)
        w = (calls["seconds_sb"]/calls["sb"])/(calls["seconds_engine"]/calls["engine"]) if calls["sb"] and calls["engine"] else 0
        work = total_calls + w*total_trials
        print("seconds per main call", round(calls["seconds_engine"]/max(1, calls["engine"]), 3),
              "per trial call", round(calls["seconds_sb"]/max(1, calls["sb"]), 3), flush=True)
        print("frontier summary", f"{mask:x}", list(root), "K", K, "P", P, "engine calls", {k: round(v, 1) for k, v in calls.items()}, "tree nodes expanded", nodes,
              "frontier", len(rows), "closed above frontier", round(closed_m, 6), "node estimate", round(total), "call estimate", round(total_calls), "trial estimate", round(total_trials),
              "trial weight", round(w, 3), "work estimate (main calls)", round(work),
              "top 5 share", round(sum(r["estimate"] for r in rows[:5])/max(1, total), 3), flush=True)
        for r in rows[:12]:
            print("heavy", f"{mask:x}", "est %.3g" % r["estimate"], "depths", r["depths"], r["ends"], "cut", r["kind"], r["cut"],
                  "band", r["band"], "tilted_only", r["tilted_only"], "n_tilt_any", r["n_tilt_any"],
                  "spread", r["median_spread_um"], "path", json.dumps(r["path"]), flush=True)
        dump = os.environ.get("GUARD_DUMP")
        if dump:
            Path(dump.replace("{mask}", f"{mask:x}")).write_text(json.dumps(dict(mask=f"{mask:x}", K=K, P=P, nodes=nodes,
                closed_above=closed_m, estimate=total, frontier=rows)))
        raise ValueError(f"Frontier probe only {mask:x}")
    tree = find(root, len(root), budget0 or None)
    def make_entry(tree):
        entry = {"tree": tree, "angle_grid": bins}
        if ENGINE_INC:          # replayed top-down by inc_replay_class
            entry["engine"] = {"kind": "inc", "child_rounds": ENGINE_INC}
        if sym:                 # the tree covers x_j <= 3 only; tree_leaves prefixes the cut after checking mirror_cut
            entry["symmetry"] = list(sym)
        return entry
    if item is not None:
        # status: closed (the subtree at the path is in the store; entry is the class's when assembling at the
        # class root), split (pending: the open paths, closed parts stored) or failed (a branch cannot close).
        out = dict(status="closed", pending=[], entry=None, nodes=stats["nodes"], calls=calls["engine"], stats=dict(stats))
        if tree is None:
            out["status"] = "failed"
        elif tree is POOL_OPEN:
            out["status"], out["pending"] = "split", [[list(c) for c in q] for q in pending]
        else:
            if not tree.get("ref") and not store.has(root):
                store.save(root, tree)
            if not lazy and root == base_root:
                out["entry"] = make_entry(tree)
        return out
    if root != base_root:
        stats["subtree_closed"] = round(stats["closed_measure"]*2**(len(root) - len(base_root)), 6)
        print("guard subtree", f"{mask:x}", list(root), dict(stats), flush=True)
        raise ValueError(f"Subtree probe only {mask:x}")
    print("guard search", f"{mask:x}", dict(stats), "engine calls", dict(calls), flush=True)
    if tree is None:
        raise ValueError(f"Unresolved class {mask:x}")
    return make_entry(tree)

def pool_worker(pool, reps, native, tables):
    """Work pool (POOL=dir, an absolute path): one worker process; start several on the same dir.  The work is a
    queue of items (class, path) in <pool>/queue, one JSON file each, named <order>-<mask>-<time>-<pid>.json so the
    classes go in the order given (--only) and a class's items first come, first served.  A worker claims an item by
    renaming it into <pool>/running (atomic: one winner), searches it with a budget of POOL_ITEM_NODES engine calls
    (guard_search_case, item mode), and then:
      closed  the subtree is in the store; if no item of the class is left, the worker assembles the class from the
              store (a search from the class root that finds every subtree stored) and appends its entry to
              <pool>/n31_progress.jsonl, the format n31b.py's own class loop writes;
      split   the open paths go back to the queue as new items (written before the claimed item is removed, so a
              class with open work always has an item on disk), the closed parts are in the store;
      failed  a branch cannot close: the class is marked failed and its other items are dropped.
    At POOL_DEADLINE (epoch seconds) or on SIGTERM the running item hands its open paths back and the worker
    stops, so nothing is lost.  An item whose worker died is put back by any idle worker (its pid is in the running file's name).
    Seeding is idempotent: a class with no result, no failure, no item and no assembly in progress gets its root
    item.  The certificate does not depend on the pool: an assembled entry is an ordinary class tree."""
    import fcntl, signal, time as _t
    assert pool.is_absolute(), ("POOL must be an absolute path", str(pool))
    signal.signal(signal.SIGTERM, lambda *a: _pool_stop.__setitem__(0, True))   # hand back, then stop
    queue, running, info = pool/"queue", pool/"running", pool/"classes"
    for d in (queue, running, info):
        d.mkdir(parents=True, exist_ok=True)
    os.environ.setdefault("GUARD_STORE", str(pool/"store"))
    limit = int(os.environ.get("POOL_ITEM_NODES", "3000"))
    stop = float(os.environ.get("POOL_DEADLINE", "0")) or None
    progress, pid = pool/"n31_progress.jsonl", os.getpid()
    order = {format(m, "x"): i for i, m in enumerate(reps)}
    def append(path, record):
        with open(path, "a") as fh:
            fcntl.flock(fh, fcntl.LOCK_EX)
            fh.write(json.dumps(record) + "\n")
            fh.flush()
            fcntl.flock(fh, fcntl.LOCK_UN)
    def results():
        """mask -> the class's last record in the pool's progress file.  A complete closed record is returned as
        {"side", "mask", "data": True, "why": None}, its tree not parsed (the callers test data and why only);
        any other line is parsed in full.  (S31_EXACT_ROUTE.md section 27.)"""
        import re as _re
        head = _re.compile(r'\{"side": "([^"\\]*)", "mask": "([0-9a-f]+)", "seconds": [0-9.eE+-]+, "data": \{')
        out = {}
        if progress.exists():
            with open(progress) as fh:
                for line in fh:
                    h = head.match(line)
                    if h and line.endswith("}\n") and line.count('{"side": ') == 1:
                        if h.group(1) == SIDE_KEY:
                            out[h.group(2)] = {"side": h.group(1), "mask": h.group(2), "data": True, "why": None}
                        continue
                    try:
                        r = json.loads(line)
                    except ValueError:
                        continue
                    if r.get("side") == SIDE_KEY:
                        out[r["mask"]] = r
        return out
    def items_of(key):
        return [q for d in (queue, running) for q in d.iterdir() if q.name.split("-")[1:2] == [key]]
    def push(key, path):
        name = f"{order.get(key, 9999):04d}-{key}-{_t.time_ns():020d}-{pid}.json"
        tmp = pool/f".{name}"
        tmp.write_text(json.dumps({"mask": key, "path": path}))
        os.rename(tmp, queue/name)                         # whole files only
    def alive(p):
        try:
            os.kill(p, 0)
        except ProcessLookupError:
            return False
        except PermissionError:
            pass
        return True
    def requeue_dead():
        for q in running.iterdir():
            name, _, owner = q.name.rpartition(".")
            if owner.isdigit() and not alive(int(owner)):
                try:
                    os.rename(q, queue/name)
                    print("pool requeue", name, "from dead worker", owner, flush=True)
                except FileNotFoundError:
                    pass
    def count_leaves(t):
        if "children" in t:
            a, b = count_leaves(t["children"][0]), count_leaves(t["children"][1])
            return a[0] + b[0], a[1] + b[1]
        return (1, 0) if "end" in t else (0, 1)
    def cost(key):
        rows = [json.loads(l) for l in (info/f"{key}.cost").read_text().splitlines()] if (info/f"{key}.cost").exists() else []
        return round(sum(r["seconds"] for r in rows), 1), sum(r["calls"] for r in rows), len(rows)
    def assemble(key):
        mask = int(key, 16)
        try:
            fd = os.open(info/f"{key}.assemble", os.O_CREAT | os.O_EXCL | os.O_WRONLY)
        except FileExistsError:
            return
        try:
            if items_of(key) or (results().get(key) or {}).get("data") is not None:
                return
            t0 = _t.time()
            out = guard_search_case(mask, native, tables, [], dict(path=class_root(mask), limit=None, deadline=None))
            secs, calls, n = cost(key)
            secs = round(secs + _t.time() - t0, 1)
            if out["status"] == "closed":
                e, g = count_leaves(out["entry"]["tree"])
                print("Excluded class", key, secs, "leaves", e, "guard", g, "items", n, "engine calls", calls + out["calls"],
                      "assembly calls", out["calls"], flush=True)
                append(progress, {"side": SIDE_KEY, "mask": key, "seconds": secs, "data": out["entry"], "why": None,
                                  "surviving": [], "pool": {"items": n, "calls": calls + out["calls"], "assembly_calls": out["calls"]}})
            elif out["status"] == "split" and _pool_stop[0]:
                # SIGTERM during the assembly: nothing failed.  Its .assemble file goes, no item is left, so the next
                # run's seed queues the class root again, which closes at once on the stored subtrees and reassembles.
                print("pool assembly", key, "interrupted by SIGTERM, redone on the next run", flush=True)
            else:
                print("UNRESOLVED class", key, secs, "assembly", out["status"], flush=True)
                (info/f"{key}.failed").write_text(json.dumps({"assembly": out["status"], "pending": out["pending"]}))
                append(progress, {"side": SIDE_KEY, "mask": key, "seconds": secs, "data": None, "why": "search exhausted",
                                  "surviving": []})
        finally:
            os.close(fd)
            (info/f"{key}.assemble").unlink()
    with open(pool/"seed.lock", "a") as fh:                # seed the classes that have nothing going
        fcntl.flock(fh, fcntl.LOCK_EX)
        done = results()
        for m in reps:
            key = format(m, "x")
            r = done.get(key)
            if r and (r["data"] is not None or r.get("why") == "search exhausted"):
                continue
            if (info/f"{key}.failed").exists() or (info/f"{key}.assemble").exists() or items_of(key):
                continue
            push(key, [list(c) for c in class_root(m)])
            print("pool seed", key, flush=True)
        fcntl.flock(fh, fcntl.LOCK_UN)
    print("pool worker", pid, "classes", len(reps), "item budget", limit, "deadline", stop, "store", os.environ["GUARD_STORE"], flush=True)
    worked = 0
    while not (stop and _t.time() > stop) and not _pool_stop[0]:
        claimed = None
        for name in sorted(q.name for q in queue.iterdir() if q.name.endswith(".json")):
            try:
                os.rename(queue/name, running/f"{name}.{pid}")
                claimed = name
                break
            except FileNotFoundError:
                continue
        if claimed is None:
            requeue_dead()
            if not any(queue.iterdir()) and not any(running.iterdir()):
                break
            _t.sleep(5)
            continue
        mine = running/f"{claimed}.{pid}"
        it = json.loads(mine.read_text())
        key, path = it["mask"], it["path"]
        if (info/f"{key}.failed").exists():
            mine.unlink()
            continue
        t0 = _t.time()
        deadline = _t.monotonic() + (stop - _t.time()) if stop else None
        record = []
        out = guard_search_case(int(key, 16), native, tables, record, dict(path=path, limit=limit, deadline=deadline))
        secs = round(_t.time() - t0, 2)
        worked += 1
        append(info/f"{key}.cost", {"seconds": secs, "calls": out["calls"], "depth": len(path), "status": out["status"],
                                    "pending": len(out["pending"]), "start": round(t0, 1), "end": round(t0 + secs, 1), "pid": pid})
        print("pool item", key, "depth", len(path), out["status"], "calls", out["calls"], "pending", len(out["pending"]),
              "seconds", secs, flush=True)
        if out["status"] == "split":
            for q in out["pending"]:
                push(key, q)
        elif out["status"] == "failed":
            (info/f"{key}.failed").write_text(json.dumps({"path": path, "surviving": record[:20]}))
            print("UNRESOLVED class", key, cost(key)[0], "search exhausted at item", json.dumps(path), flush=True)
            append(progress, {"side": SIDE_KEY, "mask": key, "seconds": cost(key)[0], "data": None,
                              "why": "search exhausted", "surviving": record})
        mine.unlink()
        if out["status"] == "closed" and not items_of(key):
            assemble(key)
    print("pool worker", pid, "stops:", "SIGTERM" if _pool_stop[0] else "deadline" if stop and _t.time() > stop else "no items left", "items run", worked, flush=True)
    return 0

COVER6 = Path(__file__).resolve().with_name("cover6.py")   # resolved at import, before main() changes directory
LEAN_COVER = next((d for d in (Path(__file__).resolve().with_name("lean_cover"),       # a bundle's copy first
                               Path(__file__).resolve().parent.parent/"lean_cover")     # then s31_marks/lean_cover
                   if (d/"receipt.json").exists()), None)

def lean_cover_premise():
    """The strict cover premise, kernel-checked in Lean: S31Cover.strict_cover_premise (lean_cover/S31Cover.lean, on
    chelokot's staggered-lattice theorem).  Every closed unit square strictly inside (0, 6)^2 contains a mark; each
    box's shrunk square Q_i is one.  Checks lean_cover/receipt.json (written by lean_cover/check.py after a clean
    build with axioms propext, Classical.choice, Quot.sound only), the SHA-256 of every source it lists, and that
    markList in S31Cover.lean is marks(SPEC)."""
    import re
    assert LEAN_COVER is not None, "lean_cover/receipt.json not found: run python3 -I lean_cover/check.py"
    r = json.loads((LEAN_COVER/"receipt.json").read_text())
    assert r["status"] == "LEAN_COVER_PROVED" and r["axioms"] == ["propext", "Classical.choice", "Quot.sound"]
    for name, sha in r["sources"].items():
        assert hashlib.sha256((LEAN_COVER/name).read_bytes()).hexdigest() == sha, "lean_cover source changed: " + name
    body = (LEAN_COVER/"S31Cover.lean").read_text().split("def markList : List (\u211a \u00d7 \u211a) :=", 1)[1]
    body = body.split("theorem markList_length", 1)[0]
    lm = [(F(x), F(y)) for x, y in re.findall(r"\(\s*([0-9/]+)\s*,\s*([0-9/]+)\s*\)", body)]
    assert len(lm) == 33 and sorted(lm) == sorted(marks(SPEC)) and SIDE == 6, "markList is not marks(SPEC)"
    return {"status": "LEAN_COVER_PROVED", "theorem": r["theorem"], "lean": r["lean"], "mathlib": r["mathlib"],
            "chelokot_commit": r["chelokot_commit"],
            "receipt_sha256": hashlib.sha256((LEAN_COVER/"receipt.json").read_bytes()).hexdigest()}

def lean_class_split():
    """The class split in Lean: S31Classes.s31_eq_six_of_classes (lean_cover/S31Classes.lean) proves s(31) = 6 from
    S31Classes.ClassFree smax e for each class e of its classList, and ClassFree is the per-class statement this run
    certifies with BOX_OWN=closed.  Checks the receipt's reduction record, that classList is classes() with
    mirror_cut() (translated to markList's order by coordinates) and that its mirror table is x -> 6 - x.
    lean_cover_premise() has checked the source hashes."""
    import re
    r = json.loads((LEAN_COVER/"receipt.json").read_text())["reduction"]
    assert r["axioms"] == ["propext", "Classical.choice", "Quot.sound"] and (r["classes"], r["cut_classes"]) == (273, 18)
    body = (LEAN_COVER/"S31Cover.lean").read_text().split("def markList : List (\u211a \u00d7 \u211a) :=", 1)[1]
    body = body.split("theorem markList_length", 1)[0]
    lm = [(F(x), F(y)) for x, y in re.findall(r"\(\s*([0-9/]+)\s*,\s*([0-9/]+)\s*\)", body)]
    text = (LEAN_COVER/"S31Classes.lean").read_text()
    table = text.split("def classList : List ClassEntry :=", 1)[1].split("theorem classList_length", 1)[0]
    lean = [(int(a), int(b), None if c == "none" else int(c[5:]))
            for a, b, c in re.findall(r"\((\d+), (\d+), (none|some \d+)\)", table)]
    mt = text.split("def mirror : Fin 33 \u2192 Fin 33 :=", 1)[1].split("]", 1)[0].split("![", 1)[1]
    assert [int(v) for v in mt.split(",")] == [lm.index((SIDE - x, y)) for x, y in lm], "S31Classes mirror table"
    idx = [lm.index(p) for p in marks(SPEC)]
    ours = []
    for mask in classes():
        a, b = sorted(idx[i] for i in range(SIZE) if not mask >> i & 1)
        cut = mirror_cut(mask)
        assert cut is None or cut[1:] == (0, int(SIDE*1_000_000)//2)   # centre x <= 3 (split axis 0)
        ours.append((a, b, None if cut is None else idx[cut[0]]))
    assert lean == ours, "S31Classes.classList is not classes() with mirror_cut()"
    return {"status": "LEAN_CLASS_SPLIT_PROVED", "theorem": "S31Classes.s31_eq_six_of_classes", "smax": str(BOX_SMAX),
            "hypothesis": "S31Classes.ClassFree " + str(BOX_SMAX) + " e for each of the 273 entries e of classList"}

def closed_cover_premise():
    """The premise of the box table: the strict form kernel-checked in Lean (lean_cover_premise), and the closed form
    (every closed unit square in [0, 6]^2 contains a mark) checked by tools/cover6.py as a cross-check."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("cover6", COVER6)
    cov = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(cov)
    assert sorted(cov.default_marks()) == sorted(marks(SPEC)) and SIDE == 6
    r = cov.cover(cov.default_marks(), F(6))
    assert r["ok"], "closed cover premise not proved"
    return {"status": "CLOSED_COVER_PROVED", "pieces": r["pieces"], "sweeps": r["sweeps"], "strips": r["strips"],
            "cover6_sha256": hashlib.sha256(COVER6.read_bytes()).hexdigest(), "lean_cover": lean_cover_premise(),
            **({"lean_class_split": lean_class_split()} if BOX_OWN == "closed" else {})}

def readme_text(receipt):
    """README.txt of the proof archive: the claim as the receipt states it, what follows from it, how to replay."""
    if BOX_SMAX is None:
        claim = ("Claim: 31 movable, rotatable unit squares cannot fit in a closed square of side " + str(SIDE) + ".\n"
                 "The minimum exists by compactness, so " + receipt["theorem"] + ".\n")
    elif BOX_OWN == "closed":
        claim = ("Claim: " + receipt["theorem"] + ".\n"
                 "Scaling by 6/L turns 31 unit squares in a square of side L < 6 into 31 disjoint open boxes of side\n"
                 "6/L > 1 in [0,6]^2 (Stromquist), so s(31) >= 6; the 6 x 6 grid gives s(31) <= 6. Lean checks that\n"
                 "step: lean_cover/S31Classes.lean proves s(31) = 6 from the 273 per-class statements ClassFree, with\n"
                 "the scaling, the cover premise, the assignment of marks to boxes, the mirror and the grid all\n"
                 "kernel-checked. The per-class statements are what this certificate establishes.\n")
    else:
        claim = ("Claim: " + receipt["theorem"] + ".\n"
                 "Scaling by 6/L: no 31 unit squares fit in a square of side L with 6/smax = " + str(6 / BOX_SMAX)
                 + " <= L < 6.\n")
    env = "CAP=" + str(SIDE) + ("" if BOX_SMAX is None else " BOX_SMAX=" + str(BOX_SMAX) + " BOX_OWN=" + BOX_OWN)
    text = (claim + "Replay: " + env + " python3 n31b.py --cases n31_certificate.json --out n31-replay\n"
            "The script downloads the pinned Mira Cult geometry sources. For offline use add --upstream /path/to/replay.\n")
    if BOX_SMAX:
        text += ("Cover premise: lean_cover/S31Cover.lean, theorem S31Cover.strict_cover_premise (Lean 4 with Mathlib;\n"
                 "lean_cover/NOTICE.md says how to rebuild it), cross-checked by cover6.py.\n")
    if BOX_SMAX and BOX_OWN == "closed":
        text += ("Class split: lean_cover/S31Classes.lean, theorem S31Classes.s31_eq_six_of_classes at smax = "
                 + str(BOX_SMAX) + ";\nits classList is this script's classes() with mirror_cut(), checked at start.\n")
    return text + ("Adapted from Joost de Winter's n20.py (research direction: Joost de Winter; AI author of the n=20 work:\n"
                   "GPT6.2 Astra). Geometry kernel: Mira Cult's n=18 project. Marks: the red set in Figure 3 of Wolfram\n"
                   "Bentz, arXiv:1606.03746."
                   + (" Lean proofs on chelokot's Square Packing Archive (Apache-2.0)." if BOX_SMAX else "") + "\n")

def box_certified_init(o, B, p, smax):
    """Rack table for open boxes of side in (1, smax] at side 6, in Mira Cult's table format (our builder)."""
    from export_lattice import uv, rect, hull, clip, dot, to_inner, gcd, ceil, floor
    from nearest_rack import emit
    from nearest_init import source
    L = F(o["cap"]); D = 10**6; S = marks(o)
    assert L == 6 and 1 < smax < F(101, 100) and 4 <= B <= 256 and len(S) == SIZE
    with tempfile.TemporaryDirectory() as td:
        d = Path(td); init = d/"input"; fac = d/"facets"; cc = d/"filter.cpp"; exe = d/"filter"
        with open(init, "w") as f:
            def pp(P): print(len(P), *(w for v in P for w in v), file=f)
            print(ceil(L*D), D, B, len(S), file=f)
            for x, y in S:
                if BOX_OWN == "closed":               # the owned mark is in the closed concentric unit square Q,
                    assert (x*D).denominator == 1 == (y*D).denominator   # and Q lies inside the open box
                    print(1, int(x*D), int(y*D), file=f)
                else:
                    print(0, file=f)                  # empty seed: the mark may lie outside the inner unit square
            for k in range(B):
                c, s = uv(F(2*k+1, 2*B)); axes = [(c, s), (-s, c), (-c, -s), (s, -c)]
                ends = [uv(F(k, B)), uv(F(k+1, B))]
                assert all(c*C+s*T >= abs(s*C-c*T) and c*C+s*T > 0 for C, T in ends)
                rm = max(c*C+s*T+abs(s*C-c*T) for C, T in ends)   # support inflation of the bin in its middle frame
                h = min(C+T for C, T in ends)/2                    # unit wall inset (a box of side s >= 1 needs more)
                rr = (1-F(1, 10**7))/2
                for x, y in axes:                                  # unit axes: the sure region lies in the inner square
                    m = x.denominator*y.denominator//gcd(x.denominator, y.denominator)
                    print(int(m*x), int(m*y), ceil(m*rm*D/2), file=f)
                core = hull([(rr*(i*c-j*s)/rm, rr*(i*s+j*c)/rm) for i, j in product((-1, 1), repeat=2)]
                            + [(rr*a, rr*b) for a, b in axes])
                pp(to_inner(core, D, True))
                own = rm/2 if BOX_OWN == "closed" else smax*rm/2   # owned mark in Q, or in a box of side <= smax
                for mark in S:
                    P = rect(h, L-h)
                    for n in axes:
                        P = clip(P, n, own + dot(n, mark))
                    pp(hull((i, j) for x, y in P for i in (floor(x*D), ceil(x*D)) for j in (floor(y*D), ceil(y*D))))
        with fac.open("w") as f:
            emit(o, B, f)
        source("lattice_kernel.cpp", cc)
        subprocess.run(["g++", "-std=c++17", "-O3", str(cc), "-o", str(exe)], check=True)
        with Path(p).open("w") as f:
            subprocess.run([str(exe), str(init), str(fac)], stdout=f, check=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream",type=Path,help="Pinned Mira Cult replay directory for offline use")
    parser.add_argument("--cases",type=Path,help="Replay an existing n31 certificate without search")
    parser.add_argument("--out",type=Path,default=Path("n31-replay"),help="Output directory")
    parser.add_argument("--jobs",type=int,default=4)
    parser.add_argument("--only",help="Probe: comma-separated hex class masks; search only, no replay")
    args=parser.parse_args()
    if not __debug__ or not 1<=args.jobs<=32:
        parser.error("Use normal Python with assertions enabled and 1 to 32 jobs")
    source_file=Path(__file__).resolve()
    output=args.out.resolve()
    output.mkdir(parents=True,exist_ok=True)
    offline=args.upstream.resolve() if args.upstream else None
    arc_cover=horizontal_cover() if BOX_SMAX is None else []
    print("Independent exact angle cover:",len(arc_cover),"intervals",flush=True)
    existing=json.loads(args.cases.read_bytes(),object_pairs_hook=unique) if args.cases else None
    old=Path.cwd()
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        sources,native=tmp/"source",tmp/"native"
        sources.mkdir()
        native.mkdir()
        checked_sources(sources,offline)
        sys.path.insert(0,str(sources))
        os.chdir(sources)
        try:
            import check_stabs, nearest_rack, rack_lattice_input
            from verify_arc_lower import build, certified_init
            for module in (check_stabs,nearest_rack,rack_lattice_input):
                module.marks=marks
            if BOX_SMAX is None:
                result=check_stabs.check(SPEC)
                assert result["status"]=="STRICT_STABBING" and result["marks"]==33
            else:
                result=closed_cover_premise()
            print("Pinned rational angle cover:",result,flush=True)
            build(native)
            tables={}
            for b,_,_ in PHASES:
                tables[b]=tmp/f"initial-{b}"
                (box_certified_init(SPEC,b,tables[b],BOX_SMAX) if BOX_SMAX else certified_init(SPEC,b,tables[b]))
            diagnostic_program(native)
            if existing is None:
                reps=classes()
                if args.only:
                    wanted=[int(h,16) for h in args.only.split(",")]
                    assert set(wanted) <= set(reps)
                    reps=wanted
                if os.environ.get("POOL"):   # work pool: this process is one worker (pool_worker), no replay
                    sys.exit(pool_worker(Path(os.environ["POOL"]),reps,native,tables))
                import time as _t, threading as _th
                progress=output/"n31_progress.jsonl"
                done={}
                cap_s=float(os.environ.get("CLASS_SECONDS","0"))
                def reusable(r):   # a time-capped class is retried when the cap is now larger
                    if r["data"] is not None or r.get("why")=="search exhausted": return True
                    if r.get("why")=="time cap" and os.environ.get("GUARD_STORE"): return False   # resumes from its store
                    return cap_s>0 and cap_s<=r["seconds"]+1
                if progress.exists():
                    for line in progress.read_text().splitlines():
                        try: r=json.loads(line)
                        except ValueError: continue
                        if r.get("side")==SIDE_KEY and reusable(r): done[r["mask"]]=r
                order=os.environ.get("CLASS_ORDER")   # a log with "Excluded class <hex> <seconds>" lines: hardest first
                if order:
                    cost={}
                    for line in Path(order).read_text().splitlines():
                        w=line.split()
                        if len(w)>=4 and w[1]=="class" and w[0] in ("Excluded","UNRESOLVED"):
                            cost[w[2]]=float(w[3])
                    reps=sorted(reps,key=lambda m:-cost.get(format(m,"x"),0.0))
                lock=_th.Lock()
                print("classes",len(reps),"already recorded",len(set(done)&{format(m,"x") for m in reps}),flush=True)
                def count_leaves(t):
                    if "tree" in t: return count_leaves(t["tree"])
                    if "children" in t:
                        a,b=count_leaves(t["children"][0]),count_leaves(t["children"][1]); return a[0]+b[0],a[1]+b[1]
                    return (1,0) if "end" in t else (0,1)
                def job(mask):
                    key=format(mask,"x")
                    if key in done:
                        return key,done[key]["data"]
                    t0=_t.time(); record=[]; why=None
                    try:
                        data=(guard_search_case if os.environ.get("SEARCH") in ("guard","line") else search_case)(mask,native,tables,record)
                    except ClassTimeout:
                        data,why=None,"time cap"
                    except ValueError:
                        data,why=None,"search exhausted"
                    secs=round(_t.time()-t0,1)
                    if data is None:
                        print("UNRESOLVED class",key,secs,why,"surviving branches",len(record),
                              "best band",max([max(r["band"]) for r in record],default=None),flush=True)
                    else:
                        e,g=count_leaves(data)
                        print("Excluded class",key,secs,"leaves",e,"guard",g,flush=True)
                    with lock:
                        with progress.open("a") as fh:
                            fh.write(json.dumps({"side":SIDE_KEY,"mask":key,"seconds":secs,"data":data,
                                                 "why":why,"surviving":record})+"\n")
                    return key,data
                with ThreadPoolExecutor(args.jobs) as pool:
                    cases=dict(pool.map(job,reps))
                bad=[k for k,v in cases.items() if v is None]
                print("SEARCH SUMMARY cap",SIDE,"classes",len(cases),"unresolved",len(bad),bad,flush=True)
                if args.only:
                    print("PROBE ONLY: no replay",flush=True)
                    sys.exit(0 if not bad else 3)
                if bad:
                    (output/"n31_partial.json").write_text(json.dumps({"n":31,"rack":SPEC,"cases":cases},indent=1)+"\n")
                    sys.exit(3)
            else:
                assert existing["n"]==31 and existing["rack"]==SPEC
                cases=existing["cases"]
            receipt,traces=replay(cases,native,tables,args.jobs)
            if BOX_SMAX is None:
                receipt["pinned_cover_intervals"]=result["rows"]
            else:
                receipt["cover_premise"]=result   # cover6.py, the Lean premise and (closed) the Lean class split
            receipt["independent_cover_intervals"]=len(arc_cover)
        finally:
            os.chdir(old)
    cert={"n":31,"rack":SPEC,"cases":cases}
    if isinstance(traces, list):
        files={"n31_orientation_intervals.json":json.dumps(arc_cover,indent=1)+"\n",
               "n31_certificate.json":json.dumps(cert,indent=1)+"\n",
               "n31_verdicts.json":json.dumps(traces,indent=1)+"\n",
               "n31_receipt.json":json.dumps(receipt,indent=2)+"\n"}
        for name,content in files.items():
            (output/name).write_text(content)
    else:   # a resumable replay's final run: the same files, written piece by piece (S31_EXACT_ROUTE.md section 26)
        files={"n31_orientation_intervals.json":json.dumps(arc_cover,indent=1)+"\n","n31_certificate.json":None,
               "n31_verdicts.json":None,"n31_receipt.json":json.dumps(receipt,indent=2)+"\n"}
        with open(output/"n31_certificate.json","w") as fh:
            json.dump(cert,fh,indent=1); fh.write("\n")
        with open(output/"n31_verdicts.json","w") as fh:
            traces.write_indented(fh); fh.write("\n")
        for name,content in files.items():
            if content is not None:
                (output/name).write_text(content)
    zip_path=output/"n31_marked_point_proof.zip"
    with ZipFile(zip_path,"w",compression=ZIP_DEFLATED) as bundle:
        bundle.write(source_file,"n31b.py")
        if BOX_SMAX: bundle.write(COVER6,"cover6.py")
        if BOX_SMAX:
            for name in [*json.loads((LEAN_COVER/"receipt.json").read_text())["sources"],"receipt.json"]:
                bundle.write(LEAN_COVER/name,"lean_cover/"+name)
        for name,content in files.items():
            bundle.write(output/name,name) if content is None else bundle.writestr(name,content)
        bundle.writestr("README.txt",readme_text(receipt))
    print(json.dumps(receipt,indent=2))
    print("Saved verified certificate and archive in",output)

if __name__=="__main__":
    main()

