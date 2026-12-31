/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Topology.Instances.AddCircle.Coe
import TauCeti.Topology.CompactOpen

/-!
# Convergence of loops read on the line

Continuous maps on the circle `AddCircle p` are often given by `p`-periodic maps on `𝕜`, such as the
loops `t ↦ u(s, t)` of a cylinder `u` (`AddCircle.liftCurry`). This file proves that their
convergence in the compact-open topology can be tested on `𝕜`
(`TauCeti.AddCircle.tendsto_nhds_of_forall_tendsto_prod_coe`): it is enough that `f a t'` tends to
`g t` as `a` runs along the filter and `t' → t` in `𝕜`. In particular the loops at heights `y a` of
periodic maps `u a` converge when the maps converge in the compact-open topology and the heights
converge (`AddCircle.tendsto_liftCurry`).

## Main results

* `TauCeti.AddCircle.tendsto_nhds_of_forall_tendsto_prod_coe`: a criterion for the convergence of
  loops.
* `AddCircle.tendsto_liftCurry`: convergence of the loops of converging periodic maps.
-/

public section

open Filter Topology

variable {𝕜 : Type*} [AddCommGroup 𝕜] [TopologicalSpace 𝕜] [SeparatelyContinuousAdd 𝕜] {p : 𝕜}
  {α Y Z : Type*} [TopologicalSpace Z] {l : Filter α}

/-- **Joint convergence on the line implies convergence of loops.** Let `f a` and `g` be continuous
maps on `AddCircle p`. If for every `t` the values `f a t'` tend to `g t` as `a` runs along `l` and
`t' → t` in `𝕜`, then `f a` converges to `g` in the compact-open topology. -/
theorem TauCeti.AddCircle.tendsto_nhds_of_forall_tendsto_prod_coe {f : α → C(AddCircle p, Z)}
    {g : C(AddCircle p, Z)}
    (h : ∀ t : 𝕜, Tendsto (fun q : α × 𝕜 ↦ f q.1 q.2) (l ×ˢ 𝓝 t) (𝓝 (g t))) :
    Tendsto f l (𝓝 g) := by
  refine ContinuousMap.tendsto_nhds_of_forall_tendsto_prod fun x ↦ ?_
  induction x using QuotientAddGroup.induction_on with | H t => ?_
  rw [← QuotientAddGroup.isOpenQuotientMap_mk.map_nhds_eq, prod_map_right, tendsto_map'_iff]
  exact h t

/-- **The loops of converging periodic maps converge.** If maps `u a` on `Y × 𝕜`, `p`-periodic in
the second variable, converge to `v` in the compact-open topology, and `y a → y₀`, then the loops
`t ↦ u a (y a, t)` converge to the loop `t ↦ v (y₀, t)`. -/
theorem AddCircle.tendsto_liftCurry [TopologicalSpace Y] [LocallyCompactPair (Y × 𝕜) Z]
    {u : α → C(Y × 𝕜, Z)} {v : C(Y × 𝕜, Z)} {y : α → Y} {y₀ : Y}
    (hu : ∀ a y x, u a (y, x + p) = u a (y, x)) (hv : ∀ y x, v (y, x + p) = v (y, x))
    (huv : Tendsto u l (𝓝 v)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun a ↦ liftCurry (u a) (u a).continuous (hu a) (y a)) l
      (𝓝 (liftCurry v v.continuous hv y₀)) := by
  refine TauCeti.AddCircle.tendsto_nhds_of_forall_tendsto_prod_coe fun t ↦ ?_
  simp only [liftCurry_apply_coe]
  exact (continuous_eval.tendsto (v, (y₀, t))).comp
    ((huv.comp tendsto_fst).prodMk_nhds ((hy.comp tendsto_fst).prodMk_nhds tendsto_snd))
