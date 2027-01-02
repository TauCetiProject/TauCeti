/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Probability.Distributions.Wishart.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.InnerProductSpace.Gram.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.ChangeOfFamily
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Wilks' ratio and the matrices of projected columns

A sample of `p` real responses on a finite type `ι` of observations is a family
`Y : ι → EuclideanSpace ℝ (Fin p)`; its `j`-th column is the vector `r ↦ Y r j` of
`EuclideanSpace ℝ ι`. For a subspace `K` of the observation space, `projectedSSCP K Y` is the
symmetric `p × p` matrix of sums of squares and products of the columns projected onto `K`: its
`(j, k)` entry is `⟪P_K yⱼ, P_K yₖ⟫`. In a linear model with mean space `L` and a null subspace
`L₀ ≤ L`, the error matrix is `E = projectedSSCP Lᗮ Y`, the hypothesis matrix is
`H = projectedSSCP (L ⊓ L₀ᗮ) Y`, and Wilks' ratio is `wilksLambda E H = det E / det (E + H)`.

## Main definitions

* `Matrix.wilksLambda E H`: Wilks' ratio `det E / det (E + H)`. It is `0` when
  `det (E + H) = 0`, by the convention `x / 0 = 0` (`Matrix.wilksLambda_def`).
* `Submodule.projectedSSCP K Y`: the Gram matrix of the columns of `Y` projected onto `K`, as an
  element of the subspace of symmetric matrices.

## Main statements

* `Submodule.continuous_projectedSSCP` and `Submodule.measurable_projectedSSCP`:
  regularity of the projected Gram matrix in the sample.
* `Matrix.starProjection_toEuclideanLin_add`:
  projection of an affine transformation of the columns.

* `Submodule.IsOrtho.projectedSSCP_sup`: for orthogonal subspaces `K ⟂ K'`,
  `projectedSSCP (K ⊔ K') Y = projectedSSCP K Y + projectedSSCP K' Y`.
* `TauCeti.projectedSSCP_orthogonal_add_projectedSSCP_inf`: for `L₀ ≤ L`,
  `projectedSSCP Lᗮ Y + projectedSSCP (L ⊓ L₀ᗮ) Y = projectedSSCP L₀ᗮ Y`, that is,
  `E + H` is the error matrix of the model with mean space `L₀`.
* `Matrix.projectedSSCP_toEuclideanLin_add`: if every column of `M` lies in `Kᗮ`, then the
  rows `C Yᵣ + Mᵣ` give the matrix `C * projectedSSCP K Y * Cᵀ`.
* `TauCeti.wilksLambda_mul_mul_transpose`: for `det C ≠ 0`,
  `wilksLambda (C * E * Cᵀ) (C * H * Cᵀ) = wilksLambda E H`.
* `TauCeti.wilksLambda_projectedSSCP_toEuclideanLin_add`: for `L₀ ≤ L`, `det C ≠ 0` and a shift
  `M` with columns in `L₀`, Wilks' ratio of the rows `C Yᵣ + Mᵣ` equals Wilks' ratio of the
  rows `Yᵣ`.

## References

* J. I. Marden, *Multivariate Statistics: Old School*, 2015,
  http://istics.net/pdfs/multivariate.pdf: Section 7.2.5 ((7.40)-(7.50), pp. 130-132).
-/

public section

noncomputable section

open Submodule
open scoped Matrix RealInnerProductSpace

variable {p : ℕ}

namespace Matrix

/-- Wilks' ratio `det E / det (E + H)` of an error matrix `E` and a hypothesis matrix `H`.
When `det (E + H) = 0` it is `0` by Lean's division convention. -/
def wilksLambda (E H : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  E.det / (E + H).det

/-- The defining formula of Wilks' ratio. -/
theorem wilksLambda_def (E H : Matrix (Fin p) (Fin p) ℝ) :
    wilksLambda E H = E.det / (E + H).det := by
  rw [wilksLambda]

end Matrix

namespace Submodule

/-- The matrix of sums of squares and products of the columns of a sample projected onto a
subspace `K` of the observation space: its `(j, k)` entry is `⟪P_K yⱼ, P_K yₖ⟫` for the columns
`yⱼ = (r ↦ Y r j)`. -/
def projectedSSCP {ι : Type*} [Fintype ι] (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (Y : ι → EuclideanSpace ℝ (Fin p)) : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
  ⟨Matrix.gram ℝ fun j ↦ K.starProjection (WithLp.toLp 2 fun r ↦ Y r j),
    Matrix.isHermitian_iff_isSelfAdjoint.1 (Matrix.isHermitian_gram ℝ _)⟩

end Submodule

namespace TauCeti

/-- For `det C ≠ 0`, Wilks' ratio is unchanged when `E` and `H` are replaced by `C * E * Cᵀ` and
`C * H * Cᵀ`. This also holds when `det (E + H) = 0`, where both sides are `0`. -/
theorem wilksLambda_mul_mul_transpose {C : Matrix (Fin p) (Fin p) ℝ} (hC : C.det ≠ 0)
    (E H : Matrix (Fin p) (Fin p) ℝ) :
    (C * E * Cᵀ).wilksLambda (C * H * Cᵀ) = E.wilksLambda H := by
  rw [Matrix.wilksLambda_def, Matrix.wilksLambda_def, ← add_mul, ← mul_add]
  simp only [Matrix.det_mul, Matrix.det_transpose]
  rw [mul_div_mul_right _ _ hC, mul_div_mul_left _ _ hC]

end TauCeti

variable {ι : Type*} [Fintype ι]

namespace Submodule

/-- The matrix `projectedSSCP K Y` is the Gram matrix of the columns of `Y` projected onto `K`. -/
theorem coe_projectedSSCP (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (Y : ι → EuclideanSpace ℝ (Fin p)) :
    (K.projectedSSCP Y : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.gram ℝ fun j ↦ K.starProjection (WithLp.toLp 2 fun r ↦ Y r j) :=
  (rfl)

end Submodule

namespace TauCeti

/-- The projection onto the zero subspace gives the zero matrix. -/
@[simp]
theorem projectedSSCP_bot (Y : ι → EuclideanSpace ℝ (Fin p)) : projectedSSCP ⊥ Y = 0 := by
  refine Subtype.ext ?_
  rw [coe_projectedSSCP, starProjection_bot, ZeroMemClass.coe_zero]
  exact Matrix.gram_zero

/-- The projection onto the whole observation space gives the Gram sum `∑ᵣ Yᵣ Yᵣᵀ`. -/
@[simp]
theorem projectedSSCP_top (Y : ι → EuclideanSpace ℝ (Fin p)) :
    projectedSSCP ⊤ Y = Probability.wishartGram Y := by
  refine Subtype.ext ?_
  simp only [coe_projectedSSCP, starProjection_top, ContinuousLinearMap.id_apply,
    Probability.coe_wishartGram_eq_gram]

end TauCeti

namespace Submodule

/-- The projected sum-of-squares-and-products matrix `K.projectedSSCP Y` is continuous in `Y`. -/
theorem continuous_projectedSSCP (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    Continuous (K.projectedSSCP (p := p)) := by
  refine continuous_induced_rng.2 (continuous_matrix fun j k ↦ ?_)
  simp only [Function.comp_def, coe_projectedSSCP, Matrix.gram_apply]
  have hcol (l : Fin p) :
      Continuous fun Y : ι → EuclideanSpace ℝ (Fin p) ↦
        K.starProjection (WithLp.toLp 2 fun r ↦ Y r l) :=
    K.starProjection.continuous.comp <| (PiLp.continuous_toLp 2 _).comp <|
      continuous_pi fun r ↦ (PiLp.continuous_apply 2 _ l).comp (continuous_apply r)
  exact (hcol j).inner (hcol k)

/-- The projected sum-of-squares-and-products matrix `K.projectedSSCP Y` is measurable in `Y`. -/
@[fun_prop]
theorem measurable_projectedSSCP (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    Measurable (K.projectedSSCP (p := p)) :=
  K.continuous_projectedSSCP.measurable

end Submodule

namespace Submodule.IsOrtho

/-- For orthogonal subspaces `K ⟂ K'`,
`projectedSSCP (K ⊔ K') Y = projectedSSCP K Y + projectedSSCP K' Y`. -/
theorem projectedSSCP_sup {K K' : Submodule ℝ (EuclideanSpace ℝ ι)} (h : K ⟂ K')
    (Y : ι → EuclideanSpace ℝ (Fin p)) :
    projectedSSCP (K ⊔ K') Y = projectedSSCP K Y + projectedSSCP K' Y := by
  have hcol : (fun j ↦ (K ⊔ K').starProjection (WithLp.toLp 2 fun r ↦ Y r j)) =
      (fun j ↦ K.starProjection (WithLp.toLp 2 fun r ↦ Y r j)) +
        fun j ↦ K'.starProjection (WithLp.toLp 2 fun r ↦ Y r j) := by
    ext1 j
    rw [Pi.add_apply]
    exact (DFunLike.congr_fun h.starProjection_sup _).trans (add_apply _ _ _)
  refine Subtype.ext ?_
  rw [Submodule.coe_add, coe_projectedSSCP, coe_projectedSSCP, coe_projectedSSCP, hcol]
  exact Matrix.gram_add_of_inner_eq_zero fun _ _ ↦
    h.inner_eq (K.starProjection_apply_mem _) (K'.starProjection_apply_mem _)

end Submodule.IsOrtho

namespace TauCeti

/-- For `L₀ ≤ L`, `projectedSSCP Lᗮ Y + projectedSSCP (L ⊓ L₀ᗮ) Y = projectedSSCP L₀ᗮ Y`:
the error matrix plus the hypothesis matrix is the error matrix of the model with mean
space `L₀`. -/
theorem projectedSSCP_orthogonal_add_projectedSSCP_inf {L L₀ : Submodule ℝ (EuclideanSpace ℝ ι)}
    (h : L₀ ≤ L) (Y : ι → EuclideanSpace ℝ (Fin p)) :
    projectedSSCP Lᗮ Y + projectedSSCP (L ⊓ L₀ᗮ) Y = projectedSSCP L₀ᗮ Y := by
  have hsup : Lᗮ ⊔ L ⊓ L₀ᗮ = L₀ᗮ := by
    simpa only [orthogonal_orthogonal] using
      sup_orthogonal_inf_of_hasOrthogonalProjection (Submodule.orthogonal_le h)
  rw [← ((isOrtho_orthogonal_left L).mono_right inf_le_left).projectedSSCP_sup, hsup]

end TauCeti

namespace Matrix

/-- Projecting an affine transformation of the sample rows acts columnwise, with the
projected shift retained for an arbitrary mean matrix. -/
theorem starProjection_toEuclideanLin_add {q : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (C : Matrix (Fin q) (Fin p) ℝ) (Y : ι → EuclideanSpace ℝ (Fin p))
    (M : ι → EuclideanSpace ℝ (Fin q)) (j : Fin q) :
    K.starProjection (WithLp.toLp 2 fun r ↦ (C.toEuclideanLin (Y r) + M r) j) =
      (∑ k, C j k • K.starProjection (WithLp.toLp 2 fun r ↦ Y r k)) +
        K.starProjection (WithLp.toLp 2 fun r ↦ M r j) := by
  have hsplit : (WithLp.toLp 2 fun r ↦ (C.toEuclideanLin (Y r) + M r) j :
        EuclideanSpace ℝ ι) =
      (∑ k, C j k • WithLp.toLp 2 fun r ↦ Y r k) + WithLp.toLp 2 fun r ↦ M r j := by
    ext r
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hsplit, map_add, map_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _)

/-- If every column `r ↦ M r j` of `M` lies in `Kᗮ`, then replacing every row `Y r` by
`C Y r + M r` replaces `projectedSSCP K Y` by `C * projectedSSCP K Y * Cᵀ`. -/
theorem projectedSSCP_toEuclideanLin_add {q : ℕ} {K : Submodule ℝ (EuclideanSpace ℝ ι)}
    (C : Matrix (Fin q) (Fin p) ℝ) (Y : ι → EuclideanSpace ℝ (Fin p))
    {M : ι → EuclideanSpace ℝ (Fin q)} (hM : ∀ j, (WithLp.toLp 2 fun r ↦ M r j) ∈ Kᗮ) :
    K.projectedSSCP (fun r ↦ Matrix.toEuclideanLin C (Y r) + M r) =
      Matrix.symmetricCongruenceLinearMap C (K.projectedSSCP Y) := by
  have hcol (j : Fin q) :
      K.starProjection (WithLp.toLp 2 fun r ↦ (Matrix.toEuclideanLin C (Y r) + M r) j) =
        ∑ k, C j k • K.starProjection (WithLp.toLp 2 fun r ↦ Y r k) := by
    rw [starProjection_toEuclideanLin_add, K.starProjection_apply_eq_zero_iff.mpr (hM j), add_zero]
  have hconj : C.map (starRingEnd ℝ) = C := by
    ext
    exact conj_trivial _
  refine Subtype.ext ?_
  rw [Matrix.coe_symmetricCongruenceLinearMap_apply, coe_projectedSSCP, coe_projectedSSCP,
    funext hcol, Matrix.gram_sum_smul, hconj]

end Matrix

namespace TauCeti

/-- For `L₀ ≤ L`, `det C ≠ 0` and a shift `M` whose columns `r ↦ M r j` lie in `L₀`, Wilks'
ratio of the error and hypothesis matrices of the rows `C Y r + M r` equals Wilks' ratio of the
error and hypothesis matrices of the rows `Y r`. -/
theorem wilksLambda_projectedSSCP_toEuclideanLin_add
    {L L₀ : Submodule ℝ (EuclideanSpace ℝ ι)} (h : L₀ ≤ L) {C : Matrix (Fin p) (Fin p) ℝ}
    (hC : C.det ≠ 0) (Y : ι → EuclideanSpace ℝ (Fin p)) {M : ι → EuclideanSpace ℝ (Fin p)}
    (hM : ∀ j, (WithLp.toLp 2 fun r ↦ M r j) ∈ L₀) :
    Matrix.wilksLambda (projectedSSCP Lᗮ (fun r ↦ Matrix.toEuclideanLin C (Y r) + M r) :
        Matrix (Fin p) (Fin p) ℝ)
        (projectedSSCP (L ⊓ L₀ᗮ) fun r ↦ Matrix.toEuclideanLin C (Y r) + M r) =
      Matrix.wilksLambda (projectedSSCP Lᗮ Y : Matrix (Fin p) (Fin p) ℝ)
        (projectedSSCP (L ⊓ L₀ᗮ) Y) := by
  have hE (j : Fin p) : (WithLp.toLp 2 fun r ↦ M r j) ∈ Lᗮᗮ :=
    L.le_orthogonal_orthogonal (h (hM j))
  have hH (j : Fin p) : (WithLp.toLp 2 fun r ↦ M r j) ∈ (L ⊓ L₀ᗮ)ᗮ :=
    Submodule.orthogonal_le inf_le_right (L₀.le_orthogonal_orthogonal (hM j))
  rw [C.projectedSSCP_toEuclideanLin_add Y hE, C.projectedSSCP_toEuclideanLin_add Y hH,
    Matrix.coe_symmetricCongruenceLinearMap_apply, Matrix.coe_symmetricCongruenceLinearMap_apply,
    wilksLambda_mul_mul_transpose hC]

/-- For one response, `E = 2` and `H = 2` give Wilks' ratio `1 / 2`. -/
example : Matrix.wilksLambda (p := 1) 2 2 = 1 / 2 := by
  norm_num [Matrix.wilksLambda_def, Matrix.det_fin_one, Matrix.ofNat_apply]

/-- For one response, `E = 0` and `H = 0` give Wilks' ratio `0 / 0 = 0`. -/
example : Matrix.wilksLambda (p := 1) 0 0 = 0 := by
  simp [Matrix.wilksLambda_def]

end TauCeti
