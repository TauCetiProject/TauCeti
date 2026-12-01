/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.Compact

/-!
# Closed annuli in proper metric spaces

The closed annulus `{z | a ≤ dist z c ∧ dist z c ≤ b}` about `c` is compact in a proper space
(`Metric.isCompact_annulus`), and likewise when it is written with the norm. Shrinking the radii
gives a smaller annulus (`TauCeti.setOf_le_norm_sub_le_subset`), an annulus of inner radius `a > 0`
and outer radius `b < R` about `c` lies in the punctured ball of radius `R`
(`TauCeti.setOf_le_norm_sub_le_subset_ball_sdiff_singleton`), and a closed ball about `z` of
radius `ρ` lies in the annulus about `c` with radii `‖z - c‖ ∓ ρ`
(`TauCeti.closedBall_subset_setOf_le_norm_sub_le`).

A map continuous on a closed annulus `a ≤ ‖z - c‖ ≤ b` of a proper real normed space maps it into
a closed set `S` as soon as its inner sphere goes into an open set `O ⊇ S` and, for each outer
radius `ρ ≤ b`, mapping the annulus `a ≤ ‖z - c‖ ≤ ρ` into `O` forces mapping it into `S`
(`TauCeti.mapsTo_setOf_le_norm_sub_le_of_forall_mapsTo`). This is an induction on the outer
radius: at the smallest radius of a point mapped outside `O`, every point inside is mapped into
`S`, and so is that point, as a limit along its ray.
-/

public section

open Filter Metric Set Topology

namespace Metric

/-- A closed annulus is compact in a proper space. -/
theorem isCompact_annulus {E : Type*} [PseudoMetricSpace E] [ProperSpace E] (c : E) (a b : ℝ) :
    IsCompact {z : E | a ≤ dist z c ∧ dist z c ≤ b} :=
  (isCompact_closedBall c b).of_isClosed_subset
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const))
    fun _ hz ↦ hz.2

end Metric

namespace TauCeti

/-- A closed annulus written with the norm is compact in a proper seminormed group. -/
theorem isCompact_setOf_le_norm_sub_le {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    (c : E) (a b : ℝ) : IsCompact {z : E | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b} := by
  simpa only [dist_eq_norm] using Metric.isCompact_annulus c a b

/-- The closed annulus `r₁ ≤ ‖z - c‖ ≤ r₂` lies in `a ≤ ‖z - c‖ ≤ b` when `a ≤ r₁` and
`r₂ ≤ b`. -/
theorem setOf_le_norm_sub_le_subset {E : Type*} [SeminormedAddCommGroup E] {c : E}
    {a b r₁ r₂ : ℝ} (h₁ : a ≤ r₁) (h₂ : r₂ ≤ b) :
    {z : E | r₁ ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r₂} ⊆ {z : E | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b} :=
  fun _ hz ↦ ⟨h₁.trans hz.1, hz.2.trans h₂⟩

/-- The closed annulus `a ≤ ‖z - c‖ ≤ b` with `0 < a` and `b < R` lies in the punctured ball
`ball c R \ {c}`. -/
theorem setOf_le_norm_sub_le_subset_ball_sdiff_singleton {E : Type*} [SeminormedAddCommGroup E]
    {c : E} {a b R : ℝ} (ha : 0 < a) (hbR : b < R) :
    {z : E | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b} ⊆ ball c R \ {c} := by
  rintro z ⟨haz, hzb⟩
  refine ⟨by rw [mem_ball, dist_eq_norm]; linarith, ?_⟩
  rintro rfl
  rw [sub_self, norm_zero] at haz
  linarith

/-- The closed ball of radius `ρ` about `z` lies in the closed annulus about `c` with radii
`‖z - c‖ - ρ` and `‖z - c‖ + ρ`. -/
theorem closedBall_subset_setOf_le_norm_sub_le {E : Type*} [SeminormedAddCommGroup E] (c z : E)
    (ρ : ℝ) : closedBall z ρ ⊆ {w : E | ‖z - c‖ - ρ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ ‖z - c‖ + ρ} := by
  intro w hw
  rw [mem_closedBall, dist_eq_norm] at hw
  have h₁ := norm_sub_le_norm_sub_add_norm_sub z w c
  have h₂ := norm_sub_le_norm_sub_add_norm_sub w z c
  rw [norm_sub_rev z w] at h₁
  exact ⟨by linarith, by linarith⟩

/-- **Induction on the outer radius of an annulus.** Let `f` be continuous on the closed annulus
`a ≤ ‖z - c‖ ≤ b`, `0 ≤ a`, of a proper real normed space, let `S ⊆ O` with `S` closed and `O`
open, and let `f` map the inner sphere `‖z - c‖ = a` into `O`. Suppose that for every `ρ ≤ b`,
whenever `f` maps the annulus `a ≤ ‖z - c‖ ≤ ρ` into `O`, it maps it into `S`. Then `f` maps the
whole annulus into `S`. -/
theorem mapsTo_setOf_le_norm_sub_le_of_forall_mapsTo {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [TopologicalSpace X] {f : E → X} {c : E} {a b : ℝ}
    {O S : Set X} (ha : 0 ≤ a) (hO : IsOpen O) (hS : IsClosed S) (hSO : S ⊆ O)
    (hf : ContinuousOn f {z | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b})
    (hsph : ∀ z, ‖z - c‖ = a → f z ∈ O)
    (hstep : ∀ ρ ≤ b, MapsTo f {z | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ ρ} O →
      MapsTo f {z | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ ρ} S) :
    MapsTo f {z | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b} S := by
  set A := {z : E | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b}
  refine hstep b le_rfl fun z hz ↦ ?_
  by_contra hzO
  -- The points of the annulus mapped outside `O` form a nonempty compact set.
  have hAc : IsCompact A := isCompact_setOf_le_norm_sub_le c a b
  have hY : IsCompact (A ∩ f ⁻¹' Oᶜ) :=
    hAc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hAc.isClosed hO.isClosed_compl)
      inter_subset_left
  obtain ⟨z₁, hz₁, hmin⟩ := hY.exists_isMinOn ⟨z, hz, hzO⟩
    (continuous_norm.comp (continuous_sub_right c)).continuousOn
  set ρ₁ := ‖z₁ - c‖
  have hρ₁ : a < ρ₁ := hz₁.1.1.lt_of_ne fun h ↦ hz₁.2 (hsph z₁ h.symm)
  -- Below the radius `ρ₁` every point of the annulus is mapped into `O`, hence into `S`.
  have hlow (w : E) (hw₁ : a ≤ ‖w - c‖) (hw₂ : ‖w - c‖ < ρ₁) : f w ∈ S := by
    refine hstep ‖w - c‖ (hw₂.le.trans hz₁.1.2) (fun w' hw' ↦ ?_) ⟨hw₁, le_rfl⟩
    by_contra hw'O
    have h : ρ₁ ≤ ‖w' - c‖ := hmin ⟨⟨hw'.1, hw'.2.trans (hw₂.le.trans hz₁.1.2)⟩, hw'O⟩
    linarith [hw'.2]
  -- `z₁` is the limit of the points `c + t (z₁ - c)`, `t → 1⁻`, of radius `t ρ₁ < ρ₁`.
  have hρ₁0 : 0 < ρ₁ := ha.trans_lt hρ₁
  have hray : Tendsto (fun t : ℝ ↦ c + t • (z₁ - c)) (𝓝[<] 1) (𝓝[A] z₁) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun t : ℝ ↦ c + t • (z₁ - c) := by fun_prop
      simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT ((div_lt_one hρ₁0).2 hρ₁)] with t ht
      have ht₀ : 0 < t := (div_nonneg ha hρ₁0.le).trans_lt ht.1
      simp only [A, mem_ofPred_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀.le]
      exact ⟨(div_le_iff₀ hρ₁0).1 ht.1.le, by nlinarith [hz₁.1.2, ht.2]⟩
  have hfz₁ : f z₁ ∈ S := by
    refine hS.mem_of_tendsto ((hf z₁ hz₁.1).tendsto.comp hray) ?_
    filter_upwards [Ioo_mem_nhdsLT ((div_lt_one hρ₁0).2 hρ₁)] with t ht
    have ht₀ : 0 < t := (div_nonneg ha hρ₁0.le).trans_lt ht.1
    refine hlow _ ?_ ?_ <;>
      simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀.le]
    · exact (div_le_iff₀ hρ₁0).1 ht.1.le
    · nlinarith [ht.2]
  exact hz₁.2 (hSO hfz₁)

end TauCeti
