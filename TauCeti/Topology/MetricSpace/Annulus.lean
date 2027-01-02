/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.Compact

/-!
# Closed, open and rescaled annuli

In any metric space, `rescaledClosedAnnulus` selects points whose distance from the center,
divided by a positive scale `L`, lies between the given radii. The metric on
`RescaledClosedAnnulus` also divides the original distance by `L`
(`dist_rescaledClosedAnnulus`). This is the source space in
`TauCeti.Topology.MetricSpace.AsymptoticCone.Annulus`.

The closed annulus `{z | a ≤ dist z c ∧ dist z c ≤ b}` about `c` is compact in a proper space
(`Metric.isCompact_annulus`), and likewise when it is written with the norm; in a proper normed
division ring the units in a closed annulus `a ≤ ‖x‖ ≤ b` about `0` with `0 < a` are compact
(`TauCeti.isCompact_setOf_le_norm_val_le`). The open annulus `{a < ‖x‖ < b}` about `0`, written as
the preimage of `Ioo a b` under the norm, is open (`TauCeti.isOpen_preimage_norm_Ioo`). Its closure
lies in the closed annulus (`TauCeti.closure_preimage_norm_Ioo_subset`), and is compact in a proper
space (`TauCeti.isCompact_closure_preimage_norm_Ioo`). Dilation by a nonzero scalar `c` multiplies
both radii by `‖c‖` (`TauCeti.smul_preimage_norm_Ioo`).

Shrinking the radii of a closed annulus gives a smaller annulus
(`TauCeti.setOf_le_norm_sub_le_subset`); in particular
`a ≤ ‖z - c‖ ≤ b` lies in `a / 2 ≤ ‖z - c‖ ≤ 3b / 2` for radii of any sign
(`TauCeti.setOf_le_norm_sub_le_subset_half_three_halves`). An annulus of inner radius `a > 0`
and outer radius `b < R` about `c` lies in the punctured ball of radius `R`
(`TauCeti.setOf_le_norm_sub_le_subset_ball_sdiff_singleton`), and a closed ball about `z` of
radius `ρ` lies in the annulus about `c` with radii `‖z - c‖ ∓ ρ`
(`TauCeti.closedBall_subset_setOf_le_norm_sub_le`).

A map continuous on a closed annulus `a ≤ ‖z - c‖ ≤ b` of a proper real normed space maps it into
a closed set `S` as soon as its inner sphere goes into an open set `O ⊇ S` and, for each outer
radius `ρ ≤ b`, mapping the annulus `a ≤ ‖z - c‖ ≤ ρ` into `O` forces mapping it into `S`
(`TauCeti.mapsTo_setOf_le_norm_sub_le_of_forall_mapsTo`). This is an induction on the outer
radius: at the smallest radius of a point mapped outside `O`, every point inside is mapped into
`S`, and so is that point, as a limit along its ray. A variant keeps an annulus inside a chart,
measuring closeness through a map `ψ` continuous on an open set `s`: if the inner sphere goes near
`y₀`, and every annulus mapped into the piece of `s` over `closedBall y₀ r` has image within
`r / 4` of a point `p` mapped near `y₀`, then the whole annulus is mapped into the piece over
`closedBall y₀ (3 r / 8)` (`TauCeti.mapsTo_setOf_le_norm_sub_le_of_norm_sub_le`).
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

section Rescaled

variable {X : Type*} [MetricSpace X] {p : X}

/-- The closed source annulus with radii `a, b` after rescaling distances by `1 / L`.
For positive `L`, its radii in the original metric are `a * L` and `b * L`. -/
def rescaledClosedAnnulus (p : X) (L a b : ℝ) : Set X :=
  {x | a ≤ dist p x / L ∧ dist p x / L ≤ b}

/-- Membership in the source annulus is determined by the rescaled radius. -/
@[simp] theorem mem_rescaledClosedAnnulus {L a b : ℝ} {x : X} :
    x ∈ rescaledClosedAnnulus p L a b ↔ a ≤ dist p x / L ∧ dist p x / L ≤ b := Iff.rfl

/-- At positive scale, the zero-inner-radius annulus has the carrier of the source closed ball
with radius `b * L`. -/
theorem rescaledClosedAnnulus_zero_eq_closedBall {L : ℝ} (hL : 0 < L) (b : ℝ) :
    rescaledClosedAnnulus p L 0 b = closedBall p (b * L) := by
  ext x
  rw [mem_rescaledClosedAnnulus, mem_closedBall, dist_comm x p,
    and_iff_right (div_nonneg dist_nonneg hL.le), div_le_iff₀ hL]

/-- The closed source annulus equipped with distances divided by the positive scale `L`. -/
@[ext] structure RescaledClosedAnnulus (p : X) (L : ℝ) (_ : 0 < L) (a b : ℝ) where
  /-- The underlying source point. -/
  val : X
  /-- The underlying point belongs to the closed annulus. -/
  property : val ∈ rescaledClosedAnnulus p L a b

noncomputable instance {L a b : ℝ} (hL : 0 < L) :
    MetricSpace (RescaledClosedAnnulus p L hL a b) where
  dist x y := dist x.val y.val / L
  dist_self x := by rw [dist_self, zero_div]
  dist_comm x y := by rw [dist_comm x.val y.val]
  dist_triangle x y z := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) hL.le
  eq_of_dist_eq_zero h := by
    apply RescaledClosedAnnulus.ext
    exact dist_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hL.ne')

/-- Distance on the rescaled source annulus is the original distance divided by the scale. -/
@[simp] theorem dist_rescaledClosedAnnulus {L a b : ℝ} {hL : 0 < L}
    (x y : RescaledClosedAnnulus p L hL a b) : dist x y = dist x.val y.val / L := rfl

end Rescaled

/-- A closed annulus written with the norm is compact in a proper seminormed group. -/
theorem isCompact_setOf_le_norm_sub_le {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    (c : E) (a b : ℝ) : IsCompact {z : E | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b} := by
  simpa only [dist_eq_norm] using Metric.isCompact_annulus c a b

/-- In a proper normed division ring, the units in a closed annulus `a ≤ ‖x‖ ≤ b` with `0 < a`
form a compact set: the annulus is compact in `K` and avoids `0`. -/
theorem isCompact_setOf_le_norm_val_le {K : Type*} [NormedDivisionRing K] [ProperSpace K] {a : ℝ}
    (ha : 0 < a) (b : ℝ) :
    IsCompact {x : Kˣ | a ≤ ‖(x : K)‖ ∧ ‖(x : K)‖ ≤ b} := by
  have h : ((↑) : Kˣ → K) '' {x | a ≤ ‖(x : K)‖ ∧ ‖(x : K)‖ ≤ b} = {w | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} := by
    ext w
    refine ⟨?_, fun hw ↦ ⟨Units.mk0 w (norm_pos_iff.1 (ha.trans_le hw.1)), hw, rfl⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact hx
  rw [Units.isEmbedding_val₀.isCompact_iff, h]
  simpa only [sub_zero] using isCompact_setOf_le_norm_sub_le (0 : K) a b

/-- In a proper normed division ring, the units of norm one form a compact set. -/
theorem isCompact_setOf_norm_val_eq_one {K : Type*} [NormedDivisionRing K] [ProperSpace K] :
    IsCompact {x : Kˣ | ‖(x : K)‖ = 1} := by
  simpa only [← Set.mem_Icc, Set.Icc_self, Set.mem_singleton_iff] using
    isCompact_setOf_le_norm_val_le (K := K) one_pos 1

section Shell

variable {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ}

/-- The shell `{a < ‖x‖ < b}` is open. -/
theorem isOpen_preimage_norm_Ioo : IsOpen ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b) :=
  isOpen_Ioo.preimage continuous_norm

/-- The closure of the shell `{a < ‖x‖ < b}` lies in the closed shell `{a ≤ ‖x‖ ≤ b}`. -/
theorem closure_preimage_norm_Ioo_subset :
    closure ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b) ⊆ (fun x : E ↦ ‖x‖) ⁻¹' Icc a b :=
  closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_norm)

/-- In a proper space the shell `{a < ‖x‖ < b}` has compact closure. -/
theorem isCompact_closure_preimage_norm_Ioo [ProperSpace E] :
    IsCompact (closure ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b)) :=
  (isCompact_closedBall (0 : E) b).of_isClosed_subset isClosed_closure fun _ hx ↦
    mem_closedBall_zero_iff.2 (closure_preimage_norm_Ioo_subset hx).2

end Shell

open scoped Pointwise in
/-- Dilating the shell `{a < ‖x‖ < b}` by a nonzero scalar `c` gives the shell
`{‖c‖ * a < ‖x‖ < ‖c‖ * b}`. -/
theorem smul_preimage_norm_Ioo {𝕜 E : Type*} [NormedDivisionRing 𝕜] [Norm E] [MulAction 𝕜 E]
    [NormSMulClass 𝕜 E] {c : 𝕜} (hc : c ≠ 0) (a b : ℝ) :
    c • ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b) = (fun x : E ↦ ‖x‖) ⁻¹' Ioo (‖c‖ * a) (‖c‖ * b) := by
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  ext x
  simp only [mem_smul_set_iff_inv_smul_mem₀ hc, mem_preimage, mem_Ioo, norm_smul, norm_inv,
    lt_inv_mul_iff₀ hc', inv_mul_lt_iff₀ hc']

/-- The closed annulus `r₁ ≤ ‖z - c‖ ≤ r₂` lies in `a ≤ ‖z - c‖ ≤ b` when `a ≤ r₁` and
`r₂ ≤ b`. -/
theorem setOf_le_norm_sub_le_subset {E : Type*} [SeminormedAddCommGroup E] {c : E}
    {a b r₁ r₂ : ℝ} (h₁ : a ≤ r₁) (h₂ : r₂ ≤ b) :
    {z : E | r₁ ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r₂} ⊆ {z : E | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b} :=
  fun _ hz ↦ ⟨h₁.trans hz.1, hz.2.trans h₂⟩

/-- The closed annulus `a ≤ ‖z - c‖ ≤ b` lies in the annulus `a / 2 ≤ ‖z - c‖ ≤ 3b / 2`, whatever
the signs of `a` and `b`. -/
theorem setOf_le_norm_sub_le_subset_half_three_halves {E : Type*} [SeminormedAddCommGroup E]
    (c : E) (a b : ℝ) :
    {z : E | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b} ⊆ {z : E | a / 2 ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ 3 * b / 2} :=
  fun z hz ↦ ⟨by linarith [hz.1, norm_nonneg (z - c)], by linarith [hz.2, norm_nonneg (z - c)]⟩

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
  have hrad : ∀ᶠ t in 𝓝[<] (1 : ℝ), a ≤ ‖c + t • (z₁ - c) - c‖ ∧ ‖c + t • (z₁ - c) - c‖ < ρ₁ := by
    filter_upwards [Ioo_mem_nhdsLT ((div_lt_one hρ₁0).2 hρ₁)] with t ht
    have ht₀ : 0 < t := (div_nonneg ha hρ₁0.le).trans_lt ht.1
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀.le]
    exact ⟨(div_le_iff₀ hρ₁0).1 ht.1.le, by nlinarith [ht.2]⟩
  have hray : Tendsto (fun t : ℝ ↦ c + t • (z₁ - c)) (𝓝[<] 1) (𝓝[A] z₁) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun t : ℝ ↦ c + t • (z₁ - c) := by fun_prop
      simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [hrad] with t ht
      exact ⟨ht.1, ht.2.le.trans hz₁.1.2⟩
  have hfz₁ : f z₁ ∈ S := by
    refine hS.mem_of_tendsto ((hf z₁ hz₁.1).tendsto.comp hray) ?_
    filter_upwards [hrad] with t ht
    exact hlow _ ht.1 ht.2
  exact hz₁.2 (hSO hfz₁)

/-- **Localization of an annulus.** Let `s ⊆ X` be open and `ψ : X → W` continuous on `s`, with the
piece `s ∩ ψ⁻¹ (closedBall y₀ (3 r / 8))` closed, `r > 0`, and let `f` be continuous on the closed
annulus `a ≤ ‖z - c‖ ≤ b`, `a ≥ 0`. Suppose that `f` maps a point `p` into
`s ∩ ψ⁻¹ (ball y₀ (r / 8))` and the inner sphere `‖z - c‖ = a` into `s ∩ ψ⁻¹ (ball y₀ (r / 4))`,
and that whenever an annulus `a ≤ ‖z - c‖ ≤ ρ`, `ρ ≤ b`, is mapped into `s ∩ ψ⁻¹ (closedBall y₀ r)`,
its points have images under `ψ ∘ f` within `r / 4` of that of `p`. Then `f` maps the whole annulus
into `s ∩ ψ⁻¹ (closedBall y₀ (3 r / 8))`. -/
theorem mapsTo_setOf_le_norm_sub_le_of_norm_sub_le {E X W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [TopologicalSpace X] [SeminormedAddCommGroup W] {s : Set X}
    (hs : IsOpen s) {ψ : X → W} (hψ : ContinuousOn ψ s) {y₀ : W} {r : ℝ} (hr : 0 < r)
    (hS : IsClosed (s ∩ ψ ⁻¹' closedBall y₀ (3 * r / 8))) {f : E → X} {c p : E} {a b : ℝ}
    (ha : 0 ≤ a) (hf : ContinuousOn f {z | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b})
    (hfp : f p ∈ s ∩ ψ ⁻¹' ball y₀ (r / 8))
    (hsph : ∀ z, ‖z - c‖ = a → f z ∈ s ∩ ψ ⁻¹' ball y₀ (r / 4))
    (hstep : ∀ ρ ≤ b, MapsTo f {z | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ ρ} (s ∩ ψ ⁻¹' closedBall y₀ r) →
      ∀ z ∈ {z | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ ρ}, ‖ψ (f z) - ψ (f p)‖ ≤ r / 4) :
    MapsTo f {z | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b} (s ∩ ψ ⁻¹' closedBall y₀ (3 * r / 8)) := by
  refine mapsTo_setOf_le_norm_sub_le_of_forall_mapsTo (O := s ∩ ψ ⁻¹' ball y₀ (r / 2)) ha
    (hψ.isOpen_inter_preimage hs isOpen_ball) hS
    (fun x hx ↦ ⟨hx.1, closedBall_subset_ball (by linarith) hx.2⟩) hf
    (fun z hz ↦ ⟨(hsph z hz).1, ball_subset_ball (by linarith) (hsph z hz).2⟩)
    fun ρ hρ hmaps z hz ↦ ?_
  have hd := hstep ρ hρ (fun x hx ↦ ⟨(hmaps hx).1,
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) (hmaps hx).2⟩) z hz
  have h2 : ‖ψ (f p) - y₀‖ < r / 8 := mem_ball_iff_norm.1 hfp.2
  refine ⟨(hmaps hz).1, ?_⟩
  rw [mem_preimage, mem_closedBall_iff_norm]
  calc ‖ψ (f z) - y₀‖ ≤ ‖ψ (f z) - ψ (f p)‖ + ‖ψ (f p) - y₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 3 * r / 8 := by linarith

end TauCeti
