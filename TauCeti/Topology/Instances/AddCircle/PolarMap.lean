/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Topology.Order.OrderEmbedding

/-!
# Polar coordinates on an annulus

Let `Y` be an interval of `ℝ`, given as a linear order with an order embedding `j : Y ↪o ℝ` with
order-connected range. The annulus `AddCircle ℓ × Y` is mapped to the punctured plane by
`(x, y) ↦ exp (j y) · exp (2πix/ℓ)`, and this map is an embedding when `ℓ ≠ 0`.

## Main definitions

* `TauCeti.polarMap ℓ j`: the map `(x, y) ↦ exp (j y) · exp (2πix/ℓ)`.

## Main results

* `TauCeti.norm_polarMap`: the image of `(x, y)` has modulus `exp (j y)`.
* `TauCeti.isEmbedding_polarMap`: for `ℓ ≠ 0`, the map is an embedding.
* `TauCeti.exists_retraction_polarMap`: the punctured plane retracts to the closed annuli
  `a ≤ y ≤ b`.
* `TauCeti.range_polarMap_mem_nhds`: the range is a neighbourhood of the images of the points that
  are not on the boundary of the annulus.
* `TauCeti.image_preimage_polarMap`: if the annulus has a lower boundary circle, a set in the closed
  disc of radius `exp (j q)` meets the range in its points outside the open disc bounded by the
  image of that circle.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {ℓ : ℝ} {Y : Type*} [LinearOrder Y] {j : Y ↪o ℝ}

/-- The map `(x, y) ↦ exp (j y) · exp (2πix/ℓ)` of an annulus to the plane. -/
noncomputable def polarMap (ℓ : ℝ) (j : Y ↪o ℝ) (p : AddCircle ℓ × Y) : ℂ :=
  Real.exp (j p.2) * (AddCircle.toCircle p.1 : ℂ)

theorem polarMap_apply (ℓ : ℝ) (j : Y ↪o ℝ) (p : AddCircle ℓ × Y) :
    polarMap ℓ j p = Real.exp (j p.2) * (AddCircle.toCircle p.1 : ℂ) := (rfl)

/-- The polar map sends the circle at height `y` to the circle of radius `exp (j y)`. -/
@[simp]
theorem norm_polarMap (p : AddCircle ℓ × Y) : ‖polarMap ℓ j p‖ = Real.exp (j p.2) := by
  simp [polarMap]

/-- The polar map takes values in the punctured plane. -/
@[simp]
theorem polarMap_ne_zero (p : AddCircle ℓ × Y) : polarMap ℓ j p ≠ 0 := by
  rw [← norm_pos_iff, norm_polarMap]
  exact Real.exp_pos _

/-- For a nonzero period, the polar map is an embedding of the annulus in the plane. -/
theorem isEmbedding_polarMap [TopologicalSpace Y] [OrderTopology Y] (hℓ : ℓ ≠ 0)
    (hj : (range j).OrdConnected) : IsEmbedding (polarMap ℓ j) := by
  have hemb : IsEmbedding j := j.isEmbedding_of_ordConnected hj
  have h1 : IsEmbedding (Prod.map (AddCircle.homeomorphCircle hℓ)
      (Real.expOrderIso.toHomeomorph ∘ j)) :=
    (Homeomorph.isEmbedding _).prodMap ((Homeomorph.isEmbedding _).comp hemb)
  have h2 := (IsEmbedding.subtypeVal.comp (homeomorphUnitSphereProd ℂ).symm.isEmbedding).comp
    (((Circle.homeomorphSphere.prodCongr (Homeomorph.refl _)).isEmbedding).comp h1)
  convert h2 using 1
  ext1 p
  simp [polarMap, AddCircle.homeomorphCircle_apply]

/-- For `ℓ ≠ 0` and `a ≤ b`, there is a continuous retraction `r` of the punctured plane to the
closed annulus `a ≤ y ≤ b`, given by the angle and by the logarithm of the modulus clamped to
`[j a, j b]`. It is inverse to the polar map at the points where the modulus is not changed. -/
theorem exists_retraction_polarMap [TopologicalSpace Y] [OrderTopology Y] (hℓ : ℓ ≠ 0)
    (hj : (range j).OrdConnected) {a b : Y} (hab : a ≤ b) :
    ∃ r : ℂ → AddCircle ℓ × Y, ContinuousOn r {0}ᶜ ∧
      (∀ z ≠ 0, j (r z).2 = max (j a) (min (Real.log ‖z‖) (j b))) ∧
      (∀ z ≠ 0, Real.log ‖z‖ = j (r z).2 → polarMap ℓ j (r z) = z) ∧
      ∀ p, j (r (polarMap ℓ j p)).2 = j p.2 → r (polarMap ℓ j p) = p := by
  have hemb : IsEmbedding j := j.isEmbedding_of_ordConnected hj
  let c : ℝ → range j := fun t ↦ ⟨max (j a) (min t (j b)),
    hj.out (mem_range_self a) (mem_range_self b)
      ⟨le_max_left _ _, max_le (j.monotone hab) (min_le_right _ _)⟩⟩
  have hc : Continuous c := by fun_prop
  have hangle : ∀ z : ℂ, z ≠ 0 → z / (‖z‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun z hz ↦ by
    simp [Submonoid.unitSphere, hz]
  classical
  let u : ℂ → Circle := fun z ↦ if hz : z ≠ 0 then ⟨z / (‖z‖ : ℂ), hangle z hz⟩ else 1
  have hu : ∀ z ≠ 0, (u z : ℂ) = z / (‖z‖ : ℂ) := fun z hz ↦ by simp [u, hz]
  have huc : ContinuousOn u {0}ᶜ := by
    have hval : IsInducing ((↑) : Circle → ℂ) := IsInducing.subtypeVal
    refine hval.continuousOn_iff.2 (ContinuousOn.congr (f := fun z : ℂ ↦ z / (‖z‖ : ℂ)) ?_ hu)
    exact continuousOn_id.div (by fun_prop) fun z hz ↦ by simpa using hz
  refine ⟨fun z ↦ ((AddCircle.homeomorphCircle hℓ).symm (u z),
    hemb.toHomeomorph.symm (c (Real.log ‖z‖))), ?_, ?_, ?_, ?_⟩
  · refine ((Homeomorph.continuous _).comp_continuousOn huc).prodMk
      ((hemb.toHomeomorph.symm.continuous.comp hc).comp_continuousOn ?_)
    exact continuous_norm.continuousOn.log fun z hz ↦ by simpa using hz
  · exact fun z _ ↦ congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply (c (Real.log ‖z‖)))
  · intro z hz h
    simp only [polarMap_apply] at h ⊢
    rw [← h, Real.exp_log (norm_pos_iff.2 hz), ← AddCircle.homeomorphCircle_apply hℓ,
      Homeomorph.apply_symm_apply, hu z hz]
    exact mul_div_cancel₀ _ (by simpa using hz)
  · intro p h
    refine Prod.ext ?_ (j.injective h)
    simp only
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply hℓ]
    ext1
    rw [hu _ (polarMap_ne_zero p), norm_polarMap, polarMap_apply]
    exact mul_div_cancel_left₀ _ (by simp)

/-- For `ℓ ≠ 0`, the range of the polar map is a neighbourhood of the image of every point whose
height is neither the least nor the greatest. -/
theorem range_polarMap_mem_nhds [TopologicalSpace Y] [OrderTopology Y] (hℓ : ℓ ≠ 0)
    (hj : (range j).OrdConnected) {p : AddCircle ℓ × Y} {a b : Y} (ha : a < p.2) (hb : p.2 < b) :
    range (polarMap ℓ j) ∈ 𝓝 (polarMap ℓ j p) := by
  obtain ⟨r, -, hr2, hr, -⟩ := exists_retraction_polarMap (ℓ := ℓ) hℓ hj (ha.trans hb).le
  have hopen : IsOpen {z : ℂ | Real.exp (j a) < ‖z‖ ∧ ‖z‖ < Real.exp (j b)} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  refine mem_of_superset (hopen.mem_nhds ?_) ?_
  · simpa [norm_polarMap] using And.intro ha hb
  · rintro z ⟨h1, h2⟩
    have hz : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans h1)
    refine ⟨r z, hr z hz ?_⟩
    rw [hr2 z hz, min_eq_left ((Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz)).2 h2).le,
      max_eq_right ((Real.lt_log_iff_exp_lt (norm_pos_iff.2 hz)).2 h1).le]

/-- Let `ℓ ≠ 0`, let `Y` have a least element, and let `S` be a set in the closed disc of radius
`exp (j q)`. The points of `S` in the range of the polar map are those outside the open disc bounded
by the image of the lower boundary circle. -/
theorem image_preimage_polarMap [TopologicalSpace Y] [OrderTopology Y] [OrderBot Y] (hℓ : ℓ ≠ 0)
    (hj : (range j).OrdConnected) {S : Set ℂ} {q : Y} (hq : ∀ z ∈ S, ‖z‖ ≤ Real.exp (j q)) :
    polarMap ℓ j '' (polarMap ℓ j ⁻¹' S) = S \ Metric.ball 0 (Real.exp (j ⊥)) := by
  obtain ⟨r, -, hr2, hr, -⟩ := exists_retraction_polarMap (ℓ := ℓ) hℓ hj (bot_le (a := q))
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp, by simp [norm_polarMap]⟩
  · rintro ⟨hw, hle⟩
    rw [mem_ball_zero_iff, not_lt] at hle
    have hw0 : 0 < ‖w‖ := (Real.exp_pos _).trans_le hle
    have h := hr w (norm_pos_iff.1 hw0) (by
      rw [hr2 w (norm_pos_iff.1 hw0), min_eq_left ((Real.log_le_iff_le_exp hw0).2 (hq w hw)),
        max_eq_right ((Real.le_log_iff_exp_le hw0).2 hle)])
    exact ⟨r w, by rwa [mem_preimage, h], h⟩

end TauCeti
