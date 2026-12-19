/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# Translation length of an isometric action

`TauCeti.translationLength X g` is the infimum of the distances that `g` moves points of `X`.
Pointwise lower bounds characterize lower bounds on the length when `X` is nonempty.
The length is nonnegative and is invariant under conjugation and inversion for an isometric
group action. The identity has zero length.

The definition and displacement estimates generalize the upper half-plane formulas in PaperLib,
originally from Google DeepMind formal-papers and distributed under Apache 2.0.
[Definition](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Geometry/Hyperbolic/GeodesicReflection.lean#L64),
[displacement estimates](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Geometry/Hyperbolic/GeodesicReflection.lean#L70),
[original file](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Geometry/Hyperbolic/GeodesicReflection.lean).
-/

public section

namespace TauCeti

variable {G : Type*} (X : Type*) [PseudoMetricSpace X]

section SMul

variable [SMul G X]

/-- The infimum of the displacements of points under the action of `g`. -/
noncomputable def translationLength (g : G) : ℝ :=
  ⨅ x : X, dist (g • x) x

/-- The translation length is the infimum of the pointwise displacements. -/
theorem translationLength_def (g : G) :
    translationLength X g = ⨅ x : X, dist (g • x) x := by rfl

/-- The displacement of any point bounds the translation length above. -/
theorem translationLength_le_dist_smul (g : G) (x : X) :
    translationLength X g ≤ dist (g • x) x := by
  rw [translationLength_def]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩ x

/-- On a nonempty space, a lower bound on every displacement bounds the translation length. -/
theorem le_translationLength_iff [Nonempty X] (g : G) (r : ℝ) :
    r ≤ translationLength X g ↔ ∀ x : X, r ≤ dist (g • x) x := by
  refine ⟨fun h x ↦ h.trans (translationLength_le_dist_smul X g x), fun h ↦ ?_⟩
  rw [translationLength_def]
  exact le_ciInf h

/-- Translation length is nonnegative, including on the empty space. -/
theorem translationLength_nonneg (g : G) : 0 ≤ translationLength X g := by
  rw [translationLength_def]
  exact Real.iInf_nonneg fun _ ↦ dist_nonneg

end SMul

/-- The identity has zero translation length. -/
@[simp]
theorem translationLength_one [Monoid G] [MulAction G X] :
    translationLength X (1 : G) = 0 := by
  simp only [translationLength_def, one_smul, dist_self, Real.iInf_const_zero]

variable [Group G] [MulAction G X] [IsIsometricSMul G X]

/-- Conjugation preserves translation length. -/
@[simp]
theorem translationLength_conj (h g : G) :
    translationLength X (h * g * h⁻¹) = translationLength X g := by
  have hs : Function.Surjective (fun x : X ↦ h⁻¹ • x) :=
    fun x ↦ ⟨h • x, inv_smul_smul h x⟩
  simp only [translationLength_def, dist_conj_smul]
  have hrange := hs.range_comp (fun x ↦ dist (g • x) x)
  rw [Function.comp_def] at hrange
  exact congrArg sInf hrange

/-- An element and its inverse have equal translation length. -/
@[simp]
theorem translationLength_inv (g : G) : translationLength X g⁻¹ = translationLength X g := by
  rw [translationLength_def, translationLength_def]
  congr 1
  funext x
  rw [← dist_smul g, smul_inv_smul, dist_comm x (g • x)]

end TauCeti
