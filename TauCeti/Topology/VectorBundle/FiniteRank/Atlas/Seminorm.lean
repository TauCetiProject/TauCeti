/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Chart
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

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
the parameter space (`TauCeti.exists_eventually_forall_seminorm_le_mul_norm` and
`TauCeti.exists_eventually_forall_norm_le_mul_seminorm`).
-/

public section

open Bundle Filter Topology

namespace TauCeti

variable {𝕜 X E : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {p : X → Seminorm 𝕜 E} {x₀ : X}

/-- If the seminorm `p x v` is continuous in `(x, v)` at `(x₀, 0)`, then it is bounded by a constant
multiple of the norm of `v`, for all `x` near `x₀`. -/
theorem exists_eventually_forall_seminorm_le_mul_norm
    (hp : ContinuousAt (fun w : X × E ↦ p w.1 w.2) (x₀, 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 x₀, ∀ v, p x v ≤ C * ‖v‖ := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1
    (hp.eventually_lt continuousAt_const (by simp : p x₀ 0 < 1))
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨r⁻¹ * ‖c‖, mul_pos (inv_pos.2 hr) (one_pos.trans hc), ?_⟩
  filter_upwards [hU] with x hx v
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  obtain ⟨a, ha, har, -, ha'⟩ := rescale_to_shell hc hr hv
  have h : p x (a • v) < 1 := hUV (a := (x, a • v)) ⟨hx, hrV (mem_ball_zero_iff.2 har)⟩
  rw [map_smul_eq_mul, ← lt_inv_mul_iff₀ (norm_pos_iff.2 ha), mul_one] at h
  exact h.le.trans ha'

/-- Let `p x` be seminorms on a proper normed space `E` that depend continuously on `x` near `x₀`.
If `p x₀` is a norm, then the norm of `v` is bounded by a constant multiple of `p x v`, for all `x`
near `x₀`. -/
theorem exists_eventually_forall_norm_le_mul_seminorm [ProperSpace E]
    (hp : ∀ v, ContinuousAt (fun w : X × E ↦ p w.1 w.2) (x₀, v))
    (hp₀ : ∀ v, p x₀ v = 0 → v = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 x₀, ∀ v, ‖v‖ ≤ C * p x v := by
  -- Every nonzero vector has a multiple in the compact shell `K`.
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  let K : Set E := Metric.closedBall 0 1 ∩ {v | 1 / ‖c‖ ≤ ‖v‖}
  have hK : IsCompact K := (isCompact_closedBall 0 1).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hpos {v : E} (hv : v ∈ K) : 0 < p x₀ v :=
    (apply_nonneg _ _).lt_of_ne' fun h ↦ (one_div_pos.2 (one_pos.trans hc)).not_ge <| by
      simpa [hp₀ v h] using hv.2
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn (f := fun v ↦ (p x₀ v)⁻¹) fun v hv ↦
    (((hp v).comp (f := fun v ↦ (x₀, v)) (by fun_prop)).inv₀
      (hpos hv).ne').continuousWithinAt).bddAbove
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ v ∈ K, 1 < (max C 0 + 1) * p x v :=
    hK.eventually_forall_of_forall_eventually fun v hv ↦
      continuousAt_const.eventually_lt (continuousAt_const.mul (hp v)) <| by
        have h := (inv_le_iff_one_le_mul₀ (hpos hv)).1 (hC ⟨v, hv, rfl⟩)
        nlinarith [le_max_left C 0, hpos hv]
  filter_upwards [hev] with x hx v
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  obtain ⟨a, ha, ha₁, ha₂, -⟩ := rescale_to_shell hc one_pos hv
  have h := ha₁.le.trans (hx (a • v) ⟨mem_closedBall_zero_iff.2 ha₁.le, ha₂⟩).le
  rw [norm_smul, map_smul_eq_mul, mul_left_comm] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.2 ha)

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
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 z, ∀ v, p x (A.chartSymmCLM z x v) ≤ C * ‖v‖ :=
  exists_eventually_forall_seminorm_le_mul_norm
    (p := fun x ↦ (p x).comp (A.chartSymmCLM z x).toLinearMap)
    (continuousAt_seminorm_chartSymmCLM hp z 0)

/-- Near `z`, the norm of the coordinates in the chart at `z` is bounded by a constant multiple of
any continuous family of seminorms on the fibres that is a norm over `z`. -/
theorem exists_eventually_norm_chartCLM_le [ProperSpace 𝕜]
    (hp : Continuous fun e : TotalSpace Unit A.Fiber ↦ p e.proj e.snd) (z : X)
    (hp₀ : ∀ v, p z v = 0 → v = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 z, ∀ v, ‖A.chartCLM z x v‖ ≤ C * p x v := by
  obtain ⟨C, hC, h⟩ := exists_eventually_forall_norm_le_mul_seminorm
    (p := fun x ↦ (p x).comp (A.chartSymmCLM z x).toLinearMap)
    (continuousAt_seminorm_chartSymmCLM hp z) fun v hv ↦
      (isInvertible_chartSymmCLM (A.mem_chartBaseSet_self z)).bijective.injective <|
        (hp₀ _ hv).trans (map_zero _).symm
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, (A.isOpen_chartBaseSet z).mem_nhds (A.mem_chartBaseSet_self z)] with x hx hxz v
  exact (hx (A.chartCLM z x v)).trans_eq <| congrArg (C * p x ·) <|
    DFunLike.congr_fun (chartSymmCLM_comp_chartCLM hxz) v

end FiniteRankAtlas

end TauCeti
