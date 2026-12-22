# Toolchain tags

Tau Ceti tags eligible Lean releases as `vX`, the way Mathlib does, so a project on Lean
v4.34.0 can check out `v4.34.0` here and get a tree that builds.

## The rule

**`vX` is the first commit on `main`'s first-parent history whose `lean-toolchain` is
`leanprover/lean4:X` and that passes the co-import check, among those that meet every
requirement under [What a tag promises](#what-a-tag-promises).**

The co-import check asks whether a downstream project can import Tau Ceti and Mathlib together.
At the candidate commit, with caches only, it elaborates one file that imports `Mathlib` and every
`TauCeti.*` module. The root `TauCeti.lean` imports almost nothing, so `import TauCeti` alone would
not test the library:

```bash
lake exe cache get                                       # Mathlib's oleans
export LAKE_CACHE_DIR=$PWD/.lake/cache
LAKE_CACHE_MAX_REVS=1 bash scripts/lake-cache-get.sh .   # this commit's own Tau Ceti oleans
LAKE_ARTIFACT_CACHE=true LAKE_NO_CACHE=true lake build --no-build   # unpack them; compile nothing
{ echo "import Mathlib"; git ls-files 'TauCeti/*.lean' | sed 's|\.lean$||; s|/|.|g; s|^|import |'; } \
  > .lake/CoImport.lean
lake env lean .lake/CoImport.lean
```

`lake build --no-build` and `lake env lean` compile nothing, so a missing olean fails the check
rather than compiling Mathlib or Tau Ceti from source. On `v4.37.0-rc2` the check takes about
30 seconds and 21 GB of memory, after a download of several gigabytes.

Tau Ceti's own CI never imports all of Mathlib, so it does not catch a declaration that both
libraries define. That is what happened at `c7c4564a`, the first
`v4.37.0-rc2` commit: Mathlib `a7bad5ae` had added `HasDerivWithinAt.mem_posTangentConeAt`,
which Tau Ceti also declared until `72c256cf`.

Usually the first commit on X passes, and it is the tag.

Mathlib puts its `vX` tag on the commit that bumps its own `lean-toolchain` to X, and
`scripts/check-bump.sh` requires this repository's toolchain to match Mathlib's at whatever
it pins. The first `main` commit on toolchain X therefore pins Mathlib at or after Mathlib's
`vX` tag. The tag message gives the pin.

Exact Mathlib pins were tried and dropped: they need release commits constructed on their
own branches, built from source, and their caches published.

## What a tag promises

The commit is on that Lean toolchain, its post-merge CI passed, and its oleans are in the
Lake artifact cache, so a checkout builds without recompiling the library. The tool checks
the recorded CI result and the published cache; neither needs a rebuild. A file importing
both Tau Ceti and Mathlib elaborates at the commit, according to the co-import check above.

New tags also require their commit to lie on main's first-parent history at or behind
the protected [security audit cursor](security-audit.md). The tool reads fresh remote
refs and repeats the coverage check immediately before publishing. This is a bounded
source inspection, with the scope and bootstrap limits described in that policy.
Tag creation is admin-only, and published `v*` tags cannot be changed or deleted.
Older tags are not security-audited: `v4.33.0-rc1` to `v4.35.0-rc3` name grandfathered commits
at or before the audit's bootstrap snapshot, which were not individually audited
([security-audit.md](security-audit.md)), and `v4.33.0` and the maintenance release
`v4.35.0+patch1` are not on `main`'s history.

## Which commits to pin

A project that depends on Tau Ceti should pin one of two kinds of tagged commit, and Palomar
accepts no other TauCeti pin:

- a toolchain tag `vX`, when the project wants a Lean release;
- a nightly snapshot tag `main-YYYY-MM-DD`, when it wants something newer.

`main` itself is not audited; never depend on an untagged commit. A `main-YYYY-MM-DD` tag names
a commit that meets both conditions:

- **Nightly-verified.** A run of `nightly-verify-schedule.yml` on `main` (the scheduled nightly,
  or a manual dispatch without `tag`) created on that UTC date built the commit, then `main`'s
  head, from source with no cached TauCeti output, passed
  its build audits, and published that build to the trusted channel
  ([cache-infrastructure.md](cache-infrastructure.md#trusted-channel)). Its
  `snapshot-candidate` job records this; a failed nightly makes no candidate.
- **Security-audited.** The commit lies on `main`'s first-parent history at or behind the
  [security audit cursor](security-audit.md) `refs/heads/security-audit`.

The security-audit pool in TauCetiWorker pushes the tag, as the security-audit GitHub App,
when it sees the candidate and again after each cursor advance, re-reading the cursor and `main`
just before the push. If the audit lags, the tag arrives late but keeps the nightly's date; a nightly the audit has not reached within 30 days is never tagged. If one UTC date has several candidates, the tag names the newest-created one that the audit
covers and that is new. A candidate is new unless it is already tagged or is not after the commit
of an earlier date's tag, so a day with no new verified commit gets no tag. Tags are annotated;
the message names the nightly run and the cursor commit it was checked against. A tag is never
moved or deleted, and each date gets at most one. Repository rulesets enforce this: only the
security-audit App may create a `main-*` tag, and nobody may update or delete one. No `main-*`
tag existed before this rule, so every one is covered by it.

A tag gets an exact map in the trusted Lake cache channel once its clean build has run and
published. Every `main-YYYY-MM-DD` tag has one, since only a published nightly is a candidate.
A toolchain tag has one only if its clean build ran (automatic for new tags, by hand for older
ones) and passed; otherwise it is still a valid pin but builds from source. The newest snapshot is the last
line of `git ls-remote --tags https://github.com/TauCetiProject/TauCeti 'main-*'`; put its commit
(or the tag name) in the project's `lakefile` and run `lake update TauCeti`.

## What it does not cover

The tool tags only commits on `main`. A release mathlib has tagged but `main` has not
reached yet is reported `ahead`: nothing is wrong, the bump has not got there, and it will
be tagged like any other release when it does. A release `main` went past without stopping
is reported `unreachable`. Two things cause that, and they differ in what can be done about them: the
daily bump stepped over the release's window on Mathlib master, which a later bump could
avoid, or Mathlib cut the release on its `stable` branch, which `check-bump.sh` will not let
this repository pin at all.

Historically, such releases were tagged by hand off a `main` commit. `v4.33.0` is one: a commit
off `afb1aacb` changing only the two pin files, built from source, with its cache uploaded
manually. The report marks it `tagged`, notes that it was constructed, and says whether it
found a cache. These existing tags remain unchanged. Constructing a new side-branch
release is no longer an exception: future tags must use audited main history.

Releases older than `v4.33.0-rc1` are out of scope, because the Lake cache has no older
entries. That bound is `EARLIEST_RELEASE` in the script; raise it if the cache is pruned,
never lower it.

## Reporting

`.github/workflows/toolchain-tags.yml` posts to Zulip (Tau Ceti > "Toolchain tags") when a
release becomes taggable or turns out not to be taggable. It runs on a push to `main` that
changes `lean-toolchain`, waits for `ci.yml` to conclude on that commit, and then posts only
if the state has changed since its last message. It reads that state from a marker in the
message, so it stores nothing, and it never creates a tag. Before comparing that marker,
the bot repairs the missing `shell` language on its own newest old-style command fence;
that one-time edit leaves the report body unchanged.

The trusted Worker also dispatches this report after advancing the security cursor.
That dispatch uses the workflow on the default branch, even when the cursor still
points at an older commit. A release ahead of the cursor is reported as
`pending-security-audit`; cursor updates only produce a new message when release
readiness changes.

The wait matters: the push lands 40 to 70 minutes before the release is taggable, because
`ci.yml` coalesces bursts of `main` pushes and then takes 20 to 30 minutes, publishing the
Lake cache at the end. Reporting at push time would always say "not yet".

A release waiting on CI shows as `pending` and is left out of the change comparison. It is
not news, and including it would post one message saying "wait" and another when the
waiting ended.

## Using it

```
python3 scripts/toolchain_tags.py                      # the report
python3 scripts/toolchain_tags.py --create v4.34.0     # one tag
python3 scripts/toolchain_tags.py --create --all       # every ready release
```

Run `--create` after a bump lands on a new toolchain and the security cursor covers
its commit. It needs a `gh` login with repository-admin permission; the report needs
only read access.

The tool does not run the co-import check itself. It needs a Lean toolchain and several
gigabytes of cached oleans, and the tool otherwise reads only recorded results, including in
the Zulip report workflow. The tool proposes the first commit on X. The admin runs the
co-import check there before `--create`. If the check fails, the admin finds the first later
commit that passes it and every other requirement, then names it:

```
python3 scripts/toolchain_tags.py --at SHA --reason TEXT                      # the report
python3 scripts/toolchain_tags.py --create v4.37.0-rc2 --at SHA --reason TEXT
```

The tool accepts `SHA` only if it lies on `main`'s first-parent history after the first commit
on X, with `lean-toolchain` unchanged in between. The commit must also pass the usual CI,
cache and security-audit checks. The tag message names the skipped first commit and gives
`TEXT` as the reason on its `Skipped:` line. Later reports read that line and accept the tag.
`--at` does not combine with `--all` or `--post`.

If a tag does not match the rule, the tool reports it and changes nothing.
