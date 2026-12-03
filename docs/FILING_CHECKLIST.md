# Filing checklist for the claim on s(31)

Written on 3 December 2026. Steps marked "owner" can only be done by the owner (wlo2). Status of 3 December 2026: the
owner took the decisions below, and this folder was published as `wlo2/s31-exact-proof` with the tag `claim-2026-12-03`
and the release asset `n31_replay_out.zip`. The registration issue is not posted.

## What establishes precedence at the tracker

As for s(27): the tracker's import runbook orders reports by the time each claim reached the tracker's repository (the
issue, comment or pull request). Later evidence about a registered claim is an update of that claim, posted as a comment
with a new pinned commit.

## Owner decisions (taken on 3 December 2026)

1. **The engine's code in `tools/n31b.py`.** Mira Cult's repository carries no licence file (#1050). This repository does
   not contain their files, but `n31b.py` patches them by text replacement, and its patch strings quote about 5.9 KB of
   their code verbatim (about 4.6 KB in search-only speed-ups, about 1.1 KB in the incremental driver and the table
   builder; `THIRD_PARTY_NOTICES.md`). De Winter's `n20.py`, whose patches quote the same sources, is published under
   MIT. **Decision: publish `n31b.py` as it is**, with the notice as written.
2. **`docs/ENGINE_SPEC.md`.** **Decision: publish it.**
3. **Credit, licence, AI statement.** As for s(27): credit wlo2; MIT for code, Lean sources and data, CC BY 4.0 for
   documents (`LICENSE`); the statement in `docs/AI_ASSISTANCE.md`.
4. **Size.** The repository holds about 90 MB of data (`data/parts.tar.xz` 63.8 MB, `data/cases.json.xz` 22.8 MB).
   The replay's full output (certificate 13.5 GB, verdict file 8.2 GB) is published as the release asset
   `n31_replay_out.zip` (518 MB) of the tag, not in the repository: GitHub refuses files over 100 MB in a repository
   and accepts release assets up to 2 GiB.

## Pre-flight (before the first commit)

```sh
grep -rn "\[OWNER\|\[UPDATE" --include="*.md" --include="*.yaml" --include="LICENSE" . --exclude=FILING_CHECKLIST.md   # must print nothing
grep -rIln -E "/Us[e]rs/|/private/t[m]p|claude-50[1]|protonmai[l]|gmai[l]|YOUR_USER_NAME" . ; echo "private strings: done"   # must list nothing; put your own user name in place of YOUR_USER_NAME
python3 -B data/recount.py                     # must end with OK
python3 -B tools/cover6.py                     # exact cover of the marks
shasum -a 256 -c data/SHA256SUMS | grep -v ": OK$"       # must print nothing (tools/ and data/)
```

## Steps

1. Owner: the decisions above.
2. Create the repository `wlo2/s31-exact-proof`, empty (done on 3 December 2026, private until the push).
3. Run the pre-flight checks. Then, in this folder:

   ```sh
   git init -b main
   git add -A
   git status --short | head -50     # look at what will be committed
   git commit -m "s(31) = 6: trees, verdict rows, programs and Lean proofs"
   git tag claim-2026-12-XX          # the date of the commit
   git remote add origin https://github.com/OWNER/REPOSITORY.git
   git push -u origin main --tags
   git rev-parse HEAD                # the full 40-character commit id for the issue
   ```

4. Put the repository address, the tag and the commit id into `docs/ISSUE_FINAL.md` (section **Certificate**), and the
   date into `docs/AI_ASSISTANCE.md`; commit and push again, and move the tag if the claim's commit is to include them.
5. Owner: open the issue from `https://github.com/jlevy/squares/issues/new?template=result-registration.md` with the title
   and the body of `docs/ISSUE_FINAL.md`. The time stamp of the issue is the date of the claim. #1112 (s(31) ≥ 5.978) is
   still at intake; it is superseded by this claim if this one is registered, which the issue could say.
6. Afterwards: any later change (a Lean class, a rerun, a review) is a new commit, a new tag and a comment on the issue.

## What the tracker will do with it

As for s(27): pin the source at the commit, list the claims, price the validation, read the credit from `README.md` and
`docs/AI_ASSISTANCE.md`, replay with the source's own checker after reading it, review with code of their own, and answer
on the issue. They require mutated inputs refused by every checker that accepted the original, held in a script
(`lean_cover/part6/mutate.py`, `lean_cover/part3/TreeTest.lean`, `lean_cover/part10/mut.py`, `tools/test_cover6.py`), and
a record of what each checker's author read (`docs/INDEPENDENCE.md`). Their replay costs 230 CPU-hours, or about 10
minutes for the Lean assembly from the shipped rows.
