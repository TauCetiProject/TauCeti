/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Semiparametric.ScoreSpace

/-!
# Least favourable submodels

Let `N` be a set of nuisance scores in `Lp ℝ 2 P` and let `ℓ` be a score for the parameter of
interest. A one-dimensional submodel of a semiparametric model has a score of the form `ℓ + g`
with `g` in the nuisance tangent space `P.tangentSpace N`, and its information is `‖ℓ + g‖ ^ 2`.
This file shows that this information is at least the efficient information
`‖efficientScore P N ℓ‖ ^ 2`, with equality exactly when `ℓ + g` is the efficient score, that is,
when `g` is minus the projection of `ℓ` onto the nuisance tangent space. A submodel whose score
is the efficient score is called *least favourable*. The matrix version says that the Gram matrix
of a family `ℓ i + g i` dominates the efficient information matrix in the Loewner order.

Both statements come from the decomposition `ℓ + g = efficientScore P N ℓ + (Π ℓ + g)`, where
`Π` is the orthogonal projection onto the nuisance tangent space, whose two summands are
orthogonal: adding an element of the nuisance tangent space does not change the efficient score.

## Main results

* `MeasureTheory.Measure.efficientScore_add_of_mem_tangentSpace`: the efficient score of `ℓ + g`
  is that of `ℓ` when `g` lies in the nuisance tangent space.
* `MeasureTheory.Measure.norm_efficientScore_le_norm_add`,
  `MeasureTheory.Measure.norm_efficientScore_eq_norm_add_iff`: the bound
  `‖efficientScore P N ℓ‖ ≤ ‖ℓ + g‖` and its equality case.
* `MeasureTheory.Measure.efficientInformation_le_norm_sq_add`: the same for the informations
  `‖efficientScore P N ℓ‖ ^ 2` and `‖ℓ + g‖ ^ 2`.
* `MeasureTheory.Measure.add_eq_efficientScore_iff`: `ℓ + g` is the efficient score of `ℓ` if and
  only if `g` is minus the projection of `ℓ` onto the nuisance tangent space.
* `MeasureTheory.Measure.gram_add_sub_efficientInformationMatrix_eq_gram`,
  `MeasureTheory.Measure.posSemidef_gram_add_sub_efficientInformationMatrix`: the Gram matrix of
  the scores `ℓ i + g i` exceeds the efficient information matrix by the Gram matrix of the
  vectors `Π (ℓ i) + g i`, hence dominates it in the Loewner order.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §25.3, p. 362
  (least favourable submodels), and §25.5.1, p. 374 (least favourable directions).
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X] {P : Measure X}

/-- Adding an element of the nuisance tangent space to a score does not change its efficient
score. -/
theorem efficientScore_add_of_mem_tangentSpace (N : Set (Lp ℝ 2 P)) (ℓ : Lp ℝ 2 P)
    {g : Lp ℝ 2 P} (hg : g ∈ tangentSpace P N) :
    efficientScore P N (ℓ + g) = efficientScore P N ℓ := by
  rw [map_add, (efficientScore_eq_zero_iff N g).mpr hg, add_zero]

/-- The efficient score of `ℓ` has norm at most that of `ℓ + g`, for every `g` in the nuisance
tangent space. -/
theorem norm_efficientScore_le_norm_add (N : Set (Lp ℝ 2 P)) (ℓ : Lp ℝ 2 P) {g : Lp ℝ 2 P}
    (hg : g ∈ tangentSpace P N) : ‖efficientScore P N ℓ‖ ≤ ‖ℓ + g‖ := by
  rw [← efficientScore_add_of_mem_tangentSpace N ℓ hg, efficientScore_def]
  exact Submodule.norm_starProjection_apply_le _ _

/-- For `g` in the nuisance tangent space, the score `ℓ + g` has the norm of the efficient score
of `ℓ` if and only if it is the efficient score of `ℓ`. -/
theorem norm_efficientScore_eq_norm_add_iff (N : Set (Lp ℝ 2 P)) (ℓ : Lp ℝ 2 P) {g : Lp ℝ 2 P}
    (hg : g ∈ tangentSpace P N) :
    ‖efficientScore P N ℓ‖ = ‖ℓ + g‖ ↔ ℓ + g = efficientScore P N ℓ := by
  rw [← efficientScore_add_of_mem_tangentSpace N ℓ hg, efficientScore_def,
    ← Submodule.mem_iff_norm_starProjection, eq_comm, Submodule.starProjection_eq_self_iff]

/-- **Least favourable submodels** (van der Vaart, §25.3): among the scores `ℓ + g` with `g` in
the nuisance tangent space, the information `‖ℓ + g‖ ^ 2` is at least the efficient information
`‖efficientScore P N ℓ‖ ^ 2`, with equality exactly when `ℓ + g` is the efficient score. -/
theorem efficientInformation_le_norm_sq_add (N : Set (Lp ℝ 2 P)) (ℓ g : Lp ℝ 2 P)
    (hg : g ∈ tangentSpace P N) :
    ‖efficientScore P N ℓ‖ ^ 2 ≤ ‖ℓ + g‖ ^ 2 ∧
      (‖efficientScore P N ℓ‖ ^ 2 = ‖ℓ + g‖ ^ 2 ↔ ℓ + g = efficientScore P N ℓ) :=
  ⟨pow_le_pow_left₀ (norm_nonneg _) (norm_efficientScore_le_norm_add N ℓ hg) 2,
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).trans
      (norm_efficientScore_eq_norm_add_iff N ℓ hg)⟩

/-- The score `ℓ + g` is the efficient score of `ℓ` if and only if `g` is minus the orthogonal
projection of `ℓ` onto the nuisance tangent space (the least favourable direction). -/
theorem add_eq_efficientScore_iff (N : Set (Lp ℝ 2 P)) (ℓ g : Lp ℝ 2 P) :
    ℓ + g = efficientScore P N ℓ ↔ g = -(tangentSpace P N).toSubmodule.starProjection ℓ := by
  rw [efficientScore_eq_sub_starProjection, sub_eq_add_neg, _root_.add_right_inj]

/-- Adding elements of the nuisance tangent space to a family of scores does not change its
efficient information matrix. -/
theorem efficientInformationMatrix_add_of_mem_tangentSpace {ι : Type*} (N : Set (Lp ℝ 2 P))
    (ℓ : ι → Lp ℝ 2 P) {g : ι → Lp ℝ 2 P} (hg : ∀ i, g i ∈ tangentSpace P N) :
    efficientInformationMatrix P N (fun i ↦ ℓ i + g i) = efficientInformationMatrix P N ℓ := by
  simp only [efficientInformationMatrix_def, efficientScore_add_of_mem_tangentSpace N _ (hg _)]

/-- For nuisance directions `g i` in the nuisance tangent space, the Gram matrix of the scores
`ℓ i + g i` exceeds the efficient information matrix of `ℓ` by the Gram matrix of the vectors
`Π (ℓ i) + g i`, where `Π` is the orthogonal projection onto the nuisance tangent space. -/
theorem gram_add_sub_efficientInformationMatrix_eq_gram {ι : Type*} (N : Set (Lp ℝ 2 P))
    (ℓ : ι → Lp ℝ 2 P) {g : ι → Lp ℝ 2 P} (hg : ∀ i, g i ∈ tangentSpace P N) :
    Matrix.gram ℝ (fun i ↦ ℓ i + g i) - efficientInformationMatrix P N ℓ =
      Matrix.gram ℝ (fun i ↦ (tangentSpace P N).toSubmodule.starProjection (ℓ i) + g i) := by
  rw [← efficientInformationMatrix_add_of_mem_tangentSpace N ℓ hg, ← informationMatrix_def,
    informationMatrix_sub_efficientInformationMatrix_eq_gram]
  simp only [map_add, Submodule.starProjection_eq_self_iff.mpr (hg _)]

/-- **Least favourable submodels, matrix case**: for nuisance directions `g i` in the nuisance
tangent space, the Gram matrix of the scores `ℓ i + g i` dominates the efficient information
matrix of `ℓ` in the Loewner order. -/
theorem posSemidef_gram_add_sub_efficientInformationMatrix {ι : Type*} (N : Set (Lp ℝ 2 P))
    (ℓ g : ι → Lp ℝ 2 P) (hg : ∀ i, g i ∈ tangentSpace P N) :
    (Matrix.gram ℝ (fun i ↦ ℓ i + g i) - efficientInformationMatrix P N ℓ).PosSemidef := by
  rw [gram_add_sub_efficientInformationMatrix_eq_gram N ℓ hg]
  exact Matrix.posSemidef_gram ℝ _

end MeasureTheory.Measure
