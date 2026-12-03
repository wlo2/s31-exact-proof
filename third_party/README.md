# Upstream sources

Nothing of these sources is copied here. The replay fetches the first; `lean_cover/check.py` reads both from this
folder.

## `mira/`: Mira Cult's geometry kernel

The 20 files of `notes/geometry/unit-square-packing-18/replay/` of
[Mira-Cult/math](https://github.com/Mira-Cult/math) at commit `78bec6aacebf304d942a9225e16c2f18165778ff`. They carry
no licence (jlevy/squares#1050), so this repository does not include them.

* `tools/n31b.py` downloads them from `raw.githubusercontent.com` at that commit and checks each file's Git blob hash
  (`BLOBS` in `n31b.py`) before using it. With `--upstream DIR` it reads them from a folder instead, with the same check.
* `lean_cover/check.py` reads them from `third_party/mira` (with the same check), to rebuild the 64-bin table.

To fill the folder by hand:

```sh
git clone https://github.com/Mira-Cult/math mira-src
git -C mira-src checkout 78bec6aacebf304d942a9225e16c2f18165778ff
mkdir -p third_party/mira
cp mira-src/notes/geometry/unit-square-packing-18/replay/* third_party/mira/
```

## `chelokot_spa/`: chelokot's Square Packing Archive

[chelokot/square-packing-archive](https://github.com/chelokot/square-packing-archive) at commit
`e1e9ef5de4cf419f62cd7971f7a8faaffaa7771e`, Apache-2.0. The nine Lean files that the proofs use are copied in
`lean_cover/ported/` with their licence (`Area.lean` patched by `lean_cover/ported.patch`); `check.py` compares them with
`third_party/chelokot_spa/formal/SquarePackingArchive`.

```sh
git clone https://github.com/chelokot/square-packing-archive third_party/chelokot_spa
git -C third_party/chelokot_spa checkout e1e9ef5de4cf419f62cd7971f7a8faaffaa7771e
```

## Joost de Winter's `n20.py`

Not needed to run anything. `tools/n31b.py` is derived from it (`THIRD_PARTY_NOTICES.md`):
[JoostdeWinter/square-packing](https://github.com/JoostdeWinter/square-packing), `lower_n20/n20.py` at commit
`dad9c3fd34`.
