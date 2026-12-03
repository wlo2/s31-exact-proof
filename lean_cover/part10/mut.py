"""Part 10: wrong trees for class MASK, from part3/trees/MASK.tree (S31Tree's integer form). Writes part10/mut/:
  axis.tree    the first guard leaf's axis swapped (0 <-> 1): its band check must fail
  tile.tree    the first guard leaf's first tile replaced by one the class does not own
  drop.tree    the first leaf of a subtree replaced by an engine leaf: the walk must report it open, not closed
The walk must not close any of them where the mutation is. Usage (from lean_cover): python3 -I part10/mut.py 1fff7dfff"""
import sys
from pathlib import Path
mask = sys.argv[1]
xs = list(map(int, Path(f"part3/trees/{mask}.tree").read_text().split()))
# parse: node 0 tile axis v lo hi | 1 b n s.. mode | 2 b n s.. axis m t..
def parse(i):
    if xs[i] == 0:
        j, lo = parse(i + 4); k, hi = parse(j); return k, ("node", xs[i+1], xs[i+2], xs[i+3], lo, hi)
    n = xs[i + 2]
    if xs[i] == 1:
        end = i + 3 + n + 1; return end, ("leaf", xs[i:end])
    end = i + 3 + n + 2 + xs[i + 3 + n + 1]
    return end, ("leaf", xs[i:end])
_, tree = parse(0)
def ser(t):
    if t[0] == "node": return [0, t[1], t[2], t[3]] + ser(t[4]) + ser(t[5])
    return t[1]
def first_leaf(t, path=()):
    return (path, t) if t[0] == "leaf" else first_leaf(t[4], path + (0,))
def edit(t, path, f):
    if not path: return f(t)
    l = list(t); l[4 + path[0]] = edit(t[4 + path[0]], path[1:], f); return tuple(l)
path, leaf = first_leaf(tree)
assert leaf[1][0] == 2, leaf
def axis_swap(t):
    v = list(t[1]); n = v[2]; v[3 + n] = 1 - v[3 + n]; return ("leaf", v)

def tile_wrong(t):
    v = list(t[1]); n = v[2]; v[3 + n + 2] = 13; return ("leaf", v)          # tile 13 is not owned by 1fff7dfff
def drop(t):
    return ("leaf", [1, t[1][1], t[1][2], *t[1][3:3 + t[1][2]], 1])              # an engine leaf, same bins and settings
out = Path("part10/mut")
for name, f in (("axis", axis_swap), ("tile", tile_wrong), ("drop", drop)):
    m = edit(tree, path, f)
    (out/f"{mask}.{name}.tree").write_text(" ".join(map(str, ser(m))) + "\n")
    print(name, "leaf 0 was", leaf[1][:6], "->", f(leaf)[1][:8] if f is not drop else f(leaf)[1][:8], "written", (out/f"{mask}.{name}.tree").stat().st_size)
