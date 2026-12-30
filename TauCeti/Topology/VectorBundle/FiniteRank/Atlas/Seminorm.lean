/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Chart
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import TauCeti.Analysis.Normed.Module.Seminorm.Comparison

/-!
# Continuous families of seminorms on the fibres of a bundle

Let `A` be a bundle atlas over a space `X`. A family of seminorms `p x` on the fibres of `A` is
continuous when `p` is a continuous function on the total space. Such a family is bounded near each
point `z` by the norm of the coordinates in the chart at `z`
(`TauCeti.FiniteRankAtlas.exists_eventually_seminorm_chartSymmCLM_le`). If the scalars form a proper
field, such as `ℝ` or `ℂ`, and `p z` is a norm, then it bounds the norm of the coordinates in turn
(`TauCeti.FiniteRankAtlas.exists_eventually_norm_chartCLM_le`). So estimates in a continuous family
of norms can be checked locally in charts.

In coordinates these are statements about a family of seminorms on one normed space, near a point of
the parameter space (`ContinuousAt.exists_eventually_forall_seminorm_le_mul_norm` and
`TauCeti.exists_eventually_forall_norm_le_mul_seminorm`).
-/

public section

open Bundle Filter Topology

namespace TauCeti

namespace FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]
  {A : FiniteRankAtlas 𝕜 X} {p : ∀ x, Seminorm 𝕜 (A.Fiber x)}

/-- A continuous family of seminorms on the fibres of a bundle is continuous in charts. -/
theorem continuousAt_seminorm_chartSymmCLM
    (hp : Continuous fun e : TotalSpace Unit A.Fiber ↦ p e.proj e.snd) (z : X)
    (v : Fin (A.rank z) → 𝕜) :
    ContinuousAt (fun w : X × (Fin (A.rank z) → 𝕜) ↦ p w.1 (A.chartSymmCLM z w.1 w.2)) (z, v) :=
  hp.continuousAt.comp <| (A.continuousOn_mk_chartSymmCLM z).continuousAt <| prod_mem_nhds
    ((A.isOpen_chartBaseSet z).mem_nhds (A.mem_chartBaseSet_self z)) univ_mem

/-- Near `z`, a continuous family of seminorms on the fibres of a bundle is bounded by a constant
multiple of the norm of the coordinates in the chart at `z`. -/
theorem exists_eventually_seminorm_chartSymmCLM_le
    (hp : Continuous fun e : TotalSpace Unit A.Fiber ↦ p e.proj e.snd) (z : X) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 z, ∀ v, p x (A.chartSymmCLM z x v) ≤ C * ‖v‖ := by
  simpa only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe] using
    ContinuousAt.exists_eventually_forall_seminorm_le_mul_norm
      (p := fun x ↦ (p x).comp (A.chartSymmCLM z x).toLinearMap) <| by
        simpa only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe] using
          continuousAt_seminorm_chartSymmCLM hp z 0

/-- Near `z`, the norm of the coordinates in the chart at `z` is bounded by a constant multiple of
any continuous family of seminorms on the fibres that is a norm over `z`. -/
theorem exists_eventually_norm_chartCLM_le [ProperSpace 𝕜]
    (hp : Continuous fun e : TotalSpace Unit A.Fiber ↦ p e.proj e.snd) (z : X)
    (hp₀ : ∀ v, p z v = 0 → v = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 z, ∀ v, ‖A.chartCLM z x v‖ ≤ C * p x v := by
  obtain ⟨C, hC, h⟩ := exists_eventually_forall_norm_le_mul_seminorm
    (p := fun x ↦ (p x).comp (A.chartSymmCLM z x).toLinearMap)
    (by simpa only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe] using
      continuousAt_seminorm_chartSymmCLM hp z) fun v hv ↦ by
      rw [Seminorm.comp_apply, ContinuousLinearMap.coe_coe] at hv
      exact norm_eq_zero.2 <|
        (isInvertible_chartSymmCLM (A.mem_chartBaseSet_self z)).bijective.injective <|
          (hp₀ _ hv).trans (map_zero _).symm
  simp only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe] at h
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, (A.isOpen_chartBaseSet z).mem_nhds (A.mem_chartBaseSet_self z)] with x hx hxz v
  exact (hx (A.chartCLM z x v)).trans_eq <| congrArg (C * p x ·) <|
    DFunLike.congr_fun (chartSymmCLM_comp_chartCLM hxz) v

end FiniteRankAtlas

end TauCeti
