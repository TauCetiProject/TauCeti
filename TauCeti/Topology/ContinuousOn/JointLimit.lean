/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.Regular

/-!
# Continuity of joint limits

Let `G i : X → Y` be a family of functions indexed by a filter `l`, and suppose that `G i t`
tends to `g t₀` jointly as `i` tends along `l` and `t` tends to `t₀` within a set `s`, for every
`t₀ ∈ s`. When `l` is nontrivial and `Y` is regular, the limit `g` is continuous on `s`
(`TauCeti.continuousOn_of_tendsto_prod`), whether or not the `G i` are. Joint convergence is
locally uniform convergence once the limit is known to be continuous, so this is the step that
turns joint convergence into locally uniform convergence.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-- **A joint limit is continuous.** If `G i t` tends to `g t₀` as `i` tends along a nontrivial
filter `l` and `t` tends to `t₀` within `s`, for every `t₀ ∈ s`, then `g` is continuous on `s`,
for a regular target. No continuity of the `G i` is needed. -/
theorem continuousOn_of_tendsto_prod {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [RegularSpace Y] {l : Filter ι} [l.NeBot] {G : ι → X → Y} {g : X → Y} {s : Set X}
    (hlim : ∀ t ∈ s, Tendsto (fun p : ι × X ↦ G p.1 p.2) (l ×ˢ 𝓝[s] t) (𝓝 (g t))) :
    ContinuousOn g s := by
  refine fun t ht V hV ↦ mem_map.2 ?_
  obtain ⟨C, hC, hCc, hCV⟩ := exists_mem_nhds_isClosed_subset hV
  -- Near `(l, t)` the values `G i t'` lie in the closed neighbourhood `C` of `g t`.
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 (hlim t ht hC)
  filter_upwards [hB, self_mem_nhdsWithin] with t' ht'B ht's
  -- `g t'` is the limit of the `G i t'`, which eventually lie in `C`.
  have hpt : Tendsto (fun i ↦ G i t') l (𝓝 (g t')) :=
    (hlim t' ht's).comp (tendsto_id.prodMk
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, .of_forall fun _ ↦ ht's⟩))
  exact hCV (hCc.mem_of_tendsto hpt (mem_of_superset hA fun i hi ↦ hAB (mk_mem_prod hi ht'B)))

end TauCeti
