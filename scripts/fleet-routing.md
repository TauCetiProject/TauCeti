# CI runner routing

PR builds that have an immutable PR head use only the Fleet PR pool: an idle Fleet PR
runner first, then a small bounded waiting queue, then an unbounded Fleet overflow queue (`pr_order = ["fleet"]`,
`pr_overflow_pool = "fleet"`). They wait for Fleet capacity rather than move to
Namespace or GitHub-hosted runners. The picker still falls back to GitHub-hosted
`ubuntu-24.04` when it cannot read the Fleet inventory or sees no online Fleet PR runner,
and builds without an immutable PR head (manual dispatches without `label_head`, merge
groups) stay on GitHub-hosted runners. Maintenance builds (bot Mathlib bump and lint-repair
PRs and their dispatched rebuilds) target the Fleet PR pool directly. Namespace is
disabled (see `scripts/namespace-controls.md`). The nightly clean build and its reference
build run on Fleet's protected nightly slot (the `TauCetiNightly` runner group), not the
Fleet PR pool.

Staging runs only on tauchonki2. It prefers the exact available staging guest and
otherwise waits for the next guest with tauchonki2's permanent machine and staging
class labels. Missing or stale picker outputs cannot send staging into another pool.
The staging picker, finalizer, and isolated publisher retain their reserved queue-control
slots. Publisher and sandbox must use distinct fresh runners.

Ordinary non-staging picker jobs run on the Fleet PR pool when `FLEET_CI_ENABLED` is
`true` so GitHub-hosted backlogs cannot starve runner selection. The API docs build
(`api-docs.yml`) uses the same pool, so its hours-long re-analysis after a pin bump does not
hold a GitHub-hosted runner. Setting `PICKER_GITHUB_FALLBACK` to `true` returns both to
GitHub-hosted `ubuntu-24.04` without a source PR. The CI label dispatcher
(`full-lint-label.yml`) always runs on GitHub-hosted `ubuntu-24.04`: it only dispatches
`pr-build` with the workflow token, so it must not wait in the Fleet PR queue behind the
builds it replaces. None of them receives `APP_PRIVATE_KEY`.

Native Actions concurrency groups cap GitHub-hosted bulk builds across workflows at
`HOSTED_RUNNER_BUDGET` (default `12`, clamped to `1..19`), reserving the remaining
organization hosted slots for control work (`pr-status`, `pr-labels`, `labels-from-comments`,
and fallback pickers). The runner picker uses the existing observed hosted budget and
complete Fleet inventory; these are advisory observations rather than capacity reservations.
PR placement names the shared runner group so another enrolled host can replace a
busy guest. Staging retains its reserved machine and class.

The shared state service coalesces capacity discovery. Observations must match the
organization, remain unexpired, and be no more than 150 seconds old. Incomplete
observations do not establish spare capacity. Historical Namespace counts can remain
visible for old runs; they never authorize a new Namespace placement.

Fleet startup recovery retains the same workflow run identity. Retry placement uses
current eligible capacity and excludes failed targets; staging's workflow-level machine
restriction still applies. Existing sandbox, approval, status, and cache-publication
checks remain mandatory on every pool.

Pool membership and per-host slot limits are managed through
[Fleet enrollment](https://github.com/TauCetiProject/TauCetiFleet/blob/main/services/ci-broker/README.md).
Keep normal admissions enabled during routine live updates. Draining is reserved for
explicit host retirement or a concrete change that cannot be applied safely to live
jobs. Verify useful completions and repair stranded work after an update.
