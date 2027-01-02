/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.NoncentralF.Basic
public import TauCeti.Probability.Distributions.Wishart.Basic
public import TauCeti.Probability.Distributions.Wishart.Nonsingular

import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Reflection
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Distributions.NoncentralF.Moments
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Congruence
import TauCeti.Probability.Distributions.Wishart.Inverse.Marginal
import TauCeti.Probability.HasLaw

/-!
# Distribution of a Gaussian quadratic form inverted by an independent Wishart matrix

If `y` has multivariate Gaussian law `N(δ, S)` with positive-definite covariance `S` in dimension
`p ≥ 1`, and `W` is independent of `y` with Wishart law `W(n, S)` of real degree `n > p - 1`
(in particular, Gaussian-Gram Wishart law `W(m, S)` of natural degree `m ≥ p`), then `W` is almost
surely positive definite and hence invertible
(`TauCeti.Probability.ae_posDef_nonsingularWishartMeasure` and
`TauCeti.Probability.ae_posDef_wishartGramMeasure`), and the scaled Hotelling-type quadratic form

`((n - p + 1) / p) * ⟪y, W⁻¹ y⟫`

has the noncentral `F` law with degrees of freedom `p` and `n - p + 1` and noncentrality
`⟪δ, S⁻¹ δ⟫`. Equivalently, with the averaged Wishart matrix `n⁻¹ • W`, the statistic
`((n - p + 1) / (p * n)) * ⟪y, (n⁻¹ • W)⁻¹ y⟫` has the same noncentral `F` law. When `δ = 0`,
this reduces to Fisher's central `F(p, n - p + 1)` law.

The proof reduces to `S = 1` by whitening with `(CFC.sqrt S)⁻¹` and then conjugates the Wishart
matrix by the measurable Householder reflection `TauCeti.reflectionMatrix` sending `u` to
`‖u‖ • e₀`. Orthogonal invariance of `W(n, 1)` leaves the joint law of `(u, H_u W H_uᵀ)` unchanged
by `MeasureTheory.MeasurePreserving.skew_product`, which splits `⟪u, W⁻¹ u⟫` into the independent
squared norm `‖u‖²` (noncentral chi-squared) and the reciprocal `(0, 0)` entry of
`(H_u W H_uᵀ)⁻¹` (central chi-squared of degree `n - p + 1`).

## Main results

* `TauCeti.map_inner_inv_nonsingularWishartMeasure` and
  `TauCeti.map_inner_inv_wishartGramMeasure`: the measure-level law of
  `((n - p + 1) / p) * ⟪y, W⁻¹ y⟫` under `N(δ, S) ⊗ W(n, S)` (for real `n` and natural `m ≥ p`).
* `TauCeti.hasLaw_noncentralF_inner_inv_nonsingularWishart` and
  `TauCeti.hasLaw_noncentralF_inner_inv_wishartGram`: the random-variable noncentral `F` laws for
  independent Gaussian `y` and Wishart `W`.
* `TauCeti.hasLaw_fisherSnedecor_inner_inv_nonsingularWishart` and
  `TauCeti.hasLaw_fisherSnedecor_inner_inv_wishartGram`: the central specializations (`δ = 0`).
* `TauCeti.hasLaw_noncentralF_inner_inv_inv_smul_nonsingularWishart` and
  `TauCeti.hasLaw_noncentralF_inner_inv_inv_smul_wishartGram`: the averaged-Wishart Hotelling `T²`
  scaling `((n - p + 1) / (p * n)) * ⟪y, (n⁻¹ • W)⁻¹ y⟫`.
* `TauCeti.integrable_inner_inv_nonsingularWishart_iff` and
  `TauCeti.integrable_inner_inv_wishartGram_iff`: exact integrability thresholds (`p + 1 < n` and
  `p + 1 < m`).
* `TauCeti.integral_inner_inv_nonsingularWishart` and `TauCeti.integral_inner_inv_wishartGram`:
  expectation `(p + ⟪δ, S⁻¹ δ⟫) / (n - p - 1)` when `p + 1 < n`.

## References

* R. Wilkinson, *MATH3030 Multivariate Statistics*, lecture notes, Section 7.3, Definition 7.4,
  Proposition 7.11 and Proposition 7.12.
* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, Chapter 3, Section 3.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder NNReal RealInnerProductSpace

namespace TauCeti

open TauCeti.Probability

/-! ### Householder reflection and orthogonal invariance -/

section Helpers

variable {p : ℕ}

/-- The first standard basis vector in `EuclideanSpace ℝ (Fin p)` for `1 ≤ p`. -/
private abbrev e0 (hp : 1 ≤ p) : EuclideanSpace ℝ (Fin p) :=
  EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ)

/-- The measurable Householder reflection mapping `u` to `‖u‖ • e₀`, built from
`TauCeti.reflectionMatrix`. When `u = ‖u‖ • e₀`, the division-by-zero convention `2 / 0 = 0`
evaluates it to the identity matrix with no case split. -/
private def householderMatrix (hp : 1 ≤ p) (u : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  let d := (u - ‖u‖ • e0 hp).ofLp
  reflectionMatrix d (2 / (d ⬝ᵥ d))

private theorem householderMatrix_toEuclideanLin_self (hp : 1 ≤ p)
    (u : EuclideanSpace ℝ (Fin p)) :
    (householderMatrix hp u).toEuclideanLin u = ‖u‖ • e0 hp := by
  apply WithLp.ofLp_injective
  rw [Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, householderMatrix]
  have hdot : u.ofLp ⬝ᵥ u.ofLp = (‖u‖ • e0 hp).ofLp ⬝ᵥ (‖u‖ • e0 hp).ofLp := by
    simp only [dotProduct, ← sq]
    change ∑ i : Fin p, u i ^ 2 = ∑ i : Fin p, (‖u‖ • e0 hp) i ^ 2
    rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq]
    simp [e0, norm_smul]
  simpa only [WithLp.ofLp_sub] using reflectionMatrix_sub_mulVec hdot

/-- Congruence invariance of the inverse quadratic form `⟪u, V⁻¹ u⟫` under any invertible matrix
`A`, including when `V` is singular (both sides vanish via Mathlib's totalized inverse). -/
private theorem inner_inv_symmetricCongruenceLinearMap {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsUnit A.det) (u : EuclideanSpace ℝ (Fin p))
    (V : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    ⟪A.toEuclideanLin u,
        ((Matrix.symmetricCongruenceLinearMap A V :
            Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin (A.toEuclideanLin u)⟫ =
      ⟪u, ((V : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin u⟫ := by
  have hAT : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  rw [Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.coe_symmetricCongruenceLinearMap_apply, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have hmul : Aᵀ * ((Aᵀ)⁻¹ * ((V : Matrix (Fin p) (Fin p) ℝ)⁻¹ * A⁻¹)) * A =
      (V : Matrix (Fin p) (Fin p) ℝ)⁻¹ := by
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hAT, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA,
      Matrix.mul_one]
  rw [hmul]

private theorem inner_inv_eq_norm_sq_mul_inv_householder (hp : 1 ≤ p)
    (u : EuclideanSpace ℝ (Fin p)) (V : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    ⟪u, ((V : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin u⟫ =
      ‖u‖ ^ 2 *
        ((Matrix.symmetricCongruenceLinearMap (householderMatrix hp u) V :
            Matrix (Fin p) (Fin p) ℝ)⁻¹ ⟨0, hp⟩ ⟨0, hp⟩) := by
  have hH : IsUnit (householderMatrix hp u).det :=
    Matrix.isUnit_det_of_left_inverse (by
      rw [householderMatrix]
      exact reflectionMatrix_two_div_dotProduct_mul_self _)
  rw [← inner_inv_symmetricCongruenceLinearMap hH u V, householderMatrix_toEuclideanLin_self hp u,
    map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc, ← sq]
  congr 1
  simp [e0, EuclideanSpace.inner_single_left, Matrix.toEuclideanLin]

private theorem measurable_householderMatrix (hp : 1 ≤ p) :
    Measurable (householderMatrix hp) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  have hv : Continuous (fun u : EuclideanSpace ℝ (Fin p) ↦ u - ‖u‖ • e0 hp) := by fun_prop
  have hd : ∀ k : Fin p, Measurable (fun u : EuclideanSpace ℝ (Fin p) ↦
      (u - ‖u‖ • e0 hp).ofLp k) :=
    fun k ↦ ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) k).comp hv).measurable
  have hdot : Measurable (fun u : EuclideanSpace ℝ (Fin p) ↦
      (u - ‖u‖ • e0 hp).ofLp ⬝ᵥ (u - ‖u‖ • e0 hp).ofLp) :=
    Finset.measurable_sum _ fun k _ ↦ (hd k).mul (hd k)
  have hfun : (fun u : EuclideanSpace ℝ (Fin p) ↦ householderMatrix hp u i j) =
      fun u ↦ (if i = j then (1 : ℝ) else 0) -
        2 / ((u - ‖u‖ • e0 hp).ofLp ⬝ᵥ (u - ‖u‖ • e0 hp).ofLp) *
          ((u - ‖u‖ • e0 hp).ofLp i * (u - ‖u‖ • e0 hp).ofLp j) := by
    funext u
    exact reflectionMatrix_apply _ _ i j
  rw [hfun]
  exact measurable_const.sub ((measurable_const.div hdot).mul ((hd i).mul (hd j)))

private theorem measurable_uncurry_householderCongruence (hp : 1 ≤ p) :
    Measurable (Function.uncurry fun (u : EuclideanSpace ℝ (Fin p))
        (V : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) ↦
      Matrix.symmetricCongruenceLinearMap (householderMatrix hp u) V) := by
  have hH : ∀ a b : Fin p, Measurable (fun z : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦ householderMatrix hp z.fst a b) :=
    fun a b ↦ ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
      (measurable_householderMatrix hp))).comp measurable_fst
  have hV : ∀ a b : Fin p, Measurable (fun z : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (z.snd : Matrix (Fin p) (Fin p) ℝ) a b) :=
    fun a b ↦ (selfAdjoint.measurable_coe_apply a b).comp measurable_snd
  have hcoe : Measurable (fun z : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (Matrix.symmetricCongruenceLinearMap (householderMatrix hp z.fst) z.snd :
        Matrix (Fin p) (Fin p) ℝ)) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    have hfun : (fun z : EuclideanSpace ℝ (Fin p) ×
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (Matrix.symmetricCongruenceLinearMap (householderMatrix hp z.fst) z.snd :
          Matrix (Fin p) (Fin p) ℝ) i j) =
        fun z ↦ ∑ l : Fin p, (∑ k : Fin p, householderMatrix hp z.fst i k *
          (z.snd : Matrix (Fin p) (Fin p) ℝ) k l) * householderMatrix hp z.fst j l := by
      funext ⟨u, V⟩
      simp [Matrix.coe_symmetricCongruenceLinearMap_apply, Matrix.mul_apply]
    rw [hfun]
    exact Finset.measurable_sum _ fun l _ ↦
      (Finset.measurable_sum _ fun k _ ↦ (hH i k).mul (hV k l)).mul (hH j l)
  exact hcoe.subtype_mk

private theorem measurePreserving_householderCongruence_prod (hp : 1 ≤ p) (n : ℝ)
    (η : EuclideanSpace ℝ (Fin p)) :
    MeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (z.fst, Matrix.symmetricCongruenceLinearMap (householderMatrix hp z.fst) z.snd))
      ((multivariateGaussian η (1 : Matrix (Fin p) (Fin p) ℝ)).prod
        (nonsingularWishartMeasure n (1 : Matrix (Fin p) (Fin p) ℝ)))
      ((multivariateGaussian η (1 : Matrix (Fin p) (Fin p) ℝ)).prod
        (nonsingularWishartMeasure n (1 : Matrix (Fin p) (Fin p) ℝ))) := by
  rcases le_or_gt n ((p : ℝ) - 1) with hn | hn
  · rw [nonsingularWishartMeasure_of_le 1 hn, Measure.prod_zero]
    exact ⟨measurable_fst.prodMk (measurable_uncurry_householderCongruence hp), Measure.map_zero _⟩
  have := isProbabilityMeasure_nonsingularWishartMeasure (p := p) Matrix.PosDef.one hn
  refine (MeasurePreserving.id _).skew_product (measurable_uncurry_householderCongruence hp)
    (.of_forall fun u ↦ ?_)
  have hdet : (householderMatrix hp u).det ≠ 0 :=
    (Matrix.isUnit_det_of_left_inverse (by
      rw [householderMatrix]
      exact reflectionMatrix_two_div_dotProduct_mul_self _)).ne_zero
  rw [map_symmetricCongruenceLinearMap_nonsingularWishartMeasure_of_det_ne_zero n 1 hdet,
    Matrix.mul_one, householderMatrix, transpose_reflectionMatrix,
    reflectionMatrix_two_div_dotProduct_mul_self]

private theorem measurable_inner_inv_toEuclideanLin :
    Measurable (fun z : EuclideanSpace ℝ (Fin p) ×
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ⟪z.fst, ((z.snd : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin z.fst⟫) := by
  have hsum : (fun z : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ⟪z.fst, ((z.snd : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin z.fst⟫) =
      fun z ↦ ∑ i : Fin p, ∑ j : Fin p,
        ((symmetricInv z.snd : Matrix (Fin p) (Fin p) ℝ) i j * z.fst j) * z.fst i := by
    funext ⟨x, W⟩
    simp only [coe_symmetricInv, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [hsum]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  have hentry : Measurable (fun z : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (symmetricInv z.snd : Matrix (Fin p) (Fin p) ℝ) i j) :=
    ((selfAdjoint.measurable_coe_apply i j).comp measurable_symmetricInv).comp measurable_snd
  have hx : ∀ k : Fin p, Measurable (fun z : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦ z.fst k) :=
    fun k ↦ (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) k).measurable.comp measurable_fst
  exact (hentry.mul (hx j)).mul (hx i)

private theorem map_inner_inv_nonsingularWishartMeasure_one (hp : 1 ≤ p) (n : ℝ)
    (η : EuclideanSpace ℝ (Fin p)) :
    ((multivariateGaussian η (1 : Matrix (Fin p) (Fin p) ℝ)).prod
        (nonsingularWishartMeasure n (1 : Matrix (Fin p) (Fin p) ℝ))).map
        (fun z ↦ (n - p + 1) / p *
          ⟪z.fst, ((z.snd : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin z.fst⟫) =
      noncentralFMeasure p (n - p + 1) (‖η‖₊ ^ 2) := by
  rcases le_or_gt n ((p : ℝ) - 1) with hn | hn
  · rw [nonsingularWishartMeasure_of_le 1 hn, Measure.prod_zero, Measure.map_zero,
      noncentralFMeasure_of_not_pos (fun h ↦ by linarith [h.right])]
  have := isProbabilityMeasure_nonsingularWishartMeasure (p := p) Matrix.PosDef.one hn
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hk0 : (0 : ℝ) < n - p + 1 := by linarith
  have hmp := measurePreserving_householderCongruence_prod hp n η
  let f₁ : EuclideanSpace ℝ (Fin p) → ℝ := fun u ↦ ‖u‖ ^ 2
  let f₂ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) → ℝ :=
    fun V ↦ ((V : Matrix (Fin p) (Fin p) ℝ)⁻¹ ⟨0, hp⟩ ⟨0, hp⟩)⁻¹
  let r : ℝ × ℝ → ℝ := fun z ↦ z.fst / p / (z.snd / (n - p + 1))
  have hf₁ : Measurable f₁ := by fun_prop
  have hf₂ : Measurable f₂ := by
    have h : Measurable (fun V : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((symmetricInv V : Matrix (Fin p) (Fin p) ℝ) ⟨0, hp⟩ ⟨0, hp⟩)⁻¹) :=
      ((selfAdjoint.measurable_coe_apply ⟨0, hp⟩ ⟨0, hp⟩).comp measurable_symmetricInv).inv
    simpa only [coe_symmetricInv] using h
  have hr : Measurable r := by fun_prop
  have hdiag : (nonsingularWishartMeasure n (1 : Matrix (Fin p) (Fin p) ℝ)).map f₂ =
      chiSquaredMeasure (n - p + 1) := by
    have h := map_inv_inv_apply_nonsingularWishartMeasure (S := (1 : Matrix (Fin p) (Fin p) ℝ))
      Matrix.PosDef.one hn ⟨0, hp⟩
    rw [inv_one] at h
    simpa [f₂] using h
  have hcomp : (fun z : EuclideanSpace ℝ (Fin p) ×
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (n - p + 1) / p *
          ⟪z.fst, ((z.snd : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin z.fst⟫) =
      (r ∘ Prod.map f₁ f₂) ∘ fun z ↦
        (z.fst, Matrix.symmetricCongruenceLinearMap (householderMatrix hp z.fst) z.snd) := by
    funext ⟨u, V⟩
    simp only [Function.comp_apply, Prod.map_apply, r, f₁, f₂,
      inner_inv_eq_norm_sq_mul_inv_householder hp u V, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [hcomp, ← Measure.map_map (hr.comp (hf₁.prodMap hf₂)) hmp.measurable, hmp.map_eq,
    ← Measure.map_map hr (hf₁.prodMap hf₂), ← Measure.map_prod_map _ _ hf₁ hf₂,
    map_norm_sq_multivariateGaussian_noncentral η, Fintype.card_fin, hdiag,
    noncentralFMeasure_eq_map hp0 hk0]

end Helpers

/-! ### Nonsingular Wishart ratio law (real degree) -/

section NonsingularWishart

variable {p : ℕ}

/-- **Measure-level Gaussian-Wishart ratio law (real degree).** Under the product of `N(δ, S)` and
`nonsingularWishartMeasure n S` with `1 ≤ p` and `S` positive definite, the scaled quadratic form
`((n - p + 1) / p) * ⟪y, W⁻¹ y⟫` pushes forward to `noncentralFMeasure p (n - p + 1) ⟪δ, S⁻¹ δ⟫`.
When `n ≤ p - 1`, both sides are the zero measure. -/
theorem map_inner_inv_nonsingularWishartMeasure (hp : 1 ≤ p) (n : ℝ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (δ : EuclideanSpace ℝ (Fin p)) :
    ((multivariateGaussian δ S).prod (nonsingularWishartMeasure n S)).map
        (fun z ↦ (n - p + 1) / p *
          ⟪z.fst, ((z.snd : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin z.fst⟫) =
      noncentralFMeasure p (n - p + 1) (Real.toNNReal ⟪δ, (S⁻¹).toEuclideanLin δ⟫) := by
  rcases le_or_gt n ((p : ℝ) - 1) with hn | hn
  · rw [nonsingularWishartMeasure_of_le S hn, Measure.prod_zero, Measure.map_zero,
      noncentralFMeasure_of_not_pos (fun h ↦ by linarith [h.right])]
  have := isProbabilityMeasure_nonsingularWishartMeasure hS hn
  let L₁ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := (CFC.sqrt S)⁻¹.toEuclideanLin
  let L₂ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) →
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
    Matrix.symmetricCongruenceLinearMap (CFC.sqrt S)⁻¹
  let F : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) → ℝ :=
    fun z ↦ (n - p + 1) / p *
      ⟪z.fst, ((z.snd : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin z.fst⟫
  have hL₁ : Measurable L₁ := (LinearMap.continuous_of_finiteDimensional _).measurable
  have hL₂ : Measurable L₂ := (LinearMap.continuous_of_finiteDimensional _).measurable
  have hF : Measurable F := (measurable_const_mul _).comp measurable_inner_inv_toEuclideanLin
  have hA : IsUnit ((CFC.sqrt S)⁻¹).det :=
    Matrix.isUnit_det_of_left_inverse (Matrix.mul_nonsing_inv _ hS.isUnit_det_sqrt)
  have hgauss : (multivariateGaussian δ S).map L₁ = multivariateGaussian (L₁ δ) 1 := by
    have h := map_affine_multivariateGaussian δ hS.posSemidef (CFC.sqrt S)⁻¹ 0
    simpa only [L₁, add_zero, hS.inv_sqrt_mul_mul_transpose_inv_sqrt] using h
  have hwish : (nonsingularWishartMeasure n S).map L₂ = nonsingularWishartMeasure n 1 := by
    rw [map_symmetricCongruenceLinearMap_nonsingularWishartMeasure_of_det_ne_zero n S hA.ne_zero,
      hS.inv_sqrt_mul_mul_transpose_inv_sqrt]
  have hcomp : F = F ∘ Prod.map L₁ L₂ := by
    funext ⟨y, W⟩
    simp only [Function.comp_apply, Prod.map_apply, F, L₁, L₂,
      inner_inv_symmetricCongruenceLinearMap hA]
  have hnc : Real.toNNReal ⟪δ, (S⁻¹).toEuclideanLin δ⟫ = ‖L₁ δ‖₊ ^ 2 := by
    rw [← hS.posSemidef.norm_sq_toEuclideanLin_inv_sqrt δ]
    ext
    simp [L₁]
  change ((multivariateGaussian δ S).prod (nonsingularWishartMeasure n S)).map F = _
  rw [hcomp, ← Measure.map_map hF (hL₁.prodMap hL₂), ← Measure.map_prod_map _ _ hL₁ hL₂,
    hgauss, hwish, hnc]
  exact map_inner_inv_nonsingularWishartMeasure_one hp n (L₁ δ)

/-- **Gaussian vector against an independent nonsingular Wishart matrix (real degree).** If `y`
has law `N(δ, S)` and `W` is independent of `y` with `nonsingularWishartMeasure n S` in dimension
`p ≥ 1`, then `((n - p + 1) / p) * ⟪y, W⁻¹ y⟫` has the noncentral `F` law with degrees `p` and
`n - p + 1` and noncentrality `⟪δ, S⁻¹ δ⟫`. Positive definiteness of `S` and `p - 1 < n` are
inferred automatically from `hy` and `hW`. -/
theorem hasLaw_noncentralF_inner_inv_nonsingularWishart {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℝ} (hp : 1 ≤ p) {S : Matrix (Fin p) (Fin p) ℝ}
    (δ : EuclideanSpace ℝ (Fin p)) {y : Ω → EuclideanSpace ℝ (Fin p)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hy : HasLaw y (multivariateGaussian δ S) P)
    (hW : HasLaw W (nonsingularWishartMeasure n S) P) (hyW : IndepFun y W P) :
    HasLaw (fun ω ↦ (n - p + 1) / p *
        ⟪y ω, ((W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin (y ω)⟫)
      (noncentralFMeasure p (n - p + 1) (Real.toNNReal ⟪δ, (S⁻¹).toEuclideanLin δ⟫)) P := by
  have : IsProbabilityMeasure P := hy.isProbabilityMeasure
  have hprobW : IsProbabilityMeasure (nonsingularWishartMeasure n S) :=
    hW.isProbabilityMeasure_iff.mp inferInstance
  obtain ⟨hS, _⟩ := isProbabilityMeasure_nonsingularWishartMeasure_iff.mp hprobW
  have hF : Measurable (fun z : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (n - p + 1) / p *
        ⟪z.fst, ((z.snd : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin z.fst⟫) :=
    (measurable_const_mul _).comp measurable_inner_inv_toEuclideanLin
  have hlaw := (HasLaw.mk hF.aemeasurable
    (map_inner_inv_nonsingularWishartMeasure hp n hS δ)).fun_comp (hyW.hasLaw_prod hy hW)
  dsimp only at hlaw
  exact hlaw

/-- **Central Gaussian-Wishart ratio law (real degree).** When `y` is centred (`N(0, S)`) and
independent of `W ~ nonsingularWishartMeasure n S` in dimension `p ≥ 1`,
`((n - p + 1) / p) * ⟪y, W⁻¹ y⟫` has Fisher's central `F` law with degrees `p` and `n - p + 1`. -/
theorem hasLaw_fisherSnedecor_inner_inv_nonsingularWishart {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℝ} (hp : 1 ≤ p) {S : Matrix (Fin p) (Fin p) ℝ}
    {y : Ω → EuclideanSpace ℝ (Fin p)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hy : HasLaw y (multivariateGaussian 0 S) P)
    (hW : HasLaw W (nonsingularWishartMeasure n S) P) (hyW : IndepFun y W P) :
    HasLaw (fun ω ↦ (n - p + 1) / p *
        ⟪y ω, ((W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin (y ω)⟫)
      (fisherSnedecorMeasure p (n - p + 1)) P := by
  simpa [noncentralFMeasure_zero_noncentrality] using
    hasLaw_noncentralF_inner_inv_nonsingularWishart hp 0 hy hW hyW

/-- **Hotelling `T²` scaling for an averaged nonsingular Wishart matrix (real degree).** With
`S_hat = n⁻¹ • W`, the rescaled form `((n - p + 1) / (p * n)) * ⟪y, (n⁻¹ • W)⁻¹ y⟫` has the
noncentral `F` law with degrees `p` and `n - p + 1` and noncentrality `⟪δ, S⁻¹ δ⟫`. -/
theorem hasLaw_noncentralF_inner_inv_inv_smul_nonsingularWishart {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℝ} (hp : 1 ≤ p) {S : Matrix (Fin p) (Fin p) ℝ}
    (δ : EuclideanSpace ℝ (Fin p)) {y : Ω → EuclideanSpace ℝ (Fin p)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hy : HasLaw y (multivariateGaussian δ S) P)
    (hW : HasLaw W (nonsingularWishartMeasure n S) P) (hyW : IndepFun y W P) :
    HasLaw (fun ω ↦ (n - p + 1) / (p * n) *
        ⟪y ω, (((n⁻¹ • (W ω : Matrix (Fin p) (Fin p) ℝ))⁻¹)).toEuclideanLin (y ω)⟫)
      (noncentralFMeasure p (n - p + 1) (Real.toNNReal ⟪δ, (S⁻¹).toEuclideanLin δ⟫)) P := by
  have : IsProbabilityMeasure P := hy.isProbabilityMeasure
  obtain ⟨_, hn⟩ := isProbabilityMeasure_nonsingularWishartMeasure_iff.mp
    (hW.isProbabilityMeasure_iff.mp inferInstance)
  have hn0 : n ≠ 0 := by
    have : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp
    linarith
  refine (hasLaw_noncentralF_inner_inv_nonsingularWishart hp δ hy hW hyW).congr
    (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Matrix.nonsing_inv_smul, inv_inv, map_smul, LinearMap.smul_apply, inner_smul_right]
  field_simp

/-- **Integrability threshold for the Gaussian-Wishart quadratic form (real degree).** In
dimension `p ≥ 1`, `⟪y, W⁻¹ y⟫` is integrable if and only if `p + 1 < n`. -/
theorem integrable_inner_inv_nonsingularWishart_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℝ} (hp : 1 ≤ p) {S : Matrix (Fin p) (Fin p) ℝ}
    (δ : EuclideanSpace ℝ (Fin p)) {y : Ω → EuclideanSpace ℝ (Fin p)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hy : HasLaw y (multivariateGaussian δ S) P)
    (hW : HasLaw W (nonsingularWishartMeasure n S) P) (hyW : IndepFun y W P) :
    Integrable (fun ω ↦ ⟪y ω, ((W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin (y ω)⟫) P ↔
      (p : ℝ) + 1 < n := by
  have : IsProbabilityMeasure P := hy.isProbabilityMeasure
  obtain ⟨_, hn⟩ := isProbabilityMeasure_nonsingularWishartMeasure_iff.mp
    (hW.isProbabilityMeasure_iff.mp inferInstance)
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hk0 : (0 : ℝ) < n - p + 1 := by linarith
  have hc : (n - p + 1) / p ≠ 0 := div_ne_zero hk0.ne' hp0.ne'
  have hlaw := hasLaw_noncentralF_inner_inv_nonsingularWishart hp δ hy hW hyW
  rw [← integrable_const_mul_iff (isUnit_iff_ne_zero.2 hc)]
  have hint := hlaw.integrable_comp_iff aestronglyMeasurable_id
  rw [Function.id_comp, integrable_id_noncentralFMeasure_iff hp0 hk0] at hint
  rw [hint]
  constructor <;> intro h <;> linarith

/-- **Mean of the Gaussian-Wishart quadratic form (real degree).** When `p + 1 < n` (the exact
integrability threshold for `p ≥ 1`; in dimension `0`, both sides vanish), the unscaled quadratic
form `⟪y, W⁻¹ y⟫` has expectation `(p + ⟪δ, S⁻¹ δ⟫) / (n - p - 1)`. -/
theorem integral_inner_inv_nonsingularWishart {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℝ} (hpn : (p : ℝ) + 1 < n) {S : Matrix (Fin p) (Fin p) ℝ}
    (δ : EuclideanSpace ℝ (Fin p)) {y : Ω → EuclideanSpace ℝ (Fin p)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hy : HasLaw y (multivariateGaussian δ S) P)
    (hW : HasLaw W (nonsingularWishartMeasure n S) P) (hyW : IndepFun y W P) :
    ∫ ω, ⟪y ω, ((W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin (y ω)⟫ ∂P =
      ((p : ℝ) + ⟪δ, (S⁻¹).toEuclideanLin δ⟫) / (n - p - 1) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have h0 (v : EuclideanSpace ℝ (Fin 0)) : v = 0 := Subsingleton.elim _ _
    simp [h0]
  have : IsProbabilityMeasure P := hy.isProbabilityMeasure
  obtain ⟨hS, _⟩ := isProbabilityMeasure_nonsingularWishartMeasure_iff.mp
    (hW.isProbabilityMeasure_iff.mp inferInstance)
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hk2 : (2 : ℝ) < n - p + 1 := by linarith
  have hk0 : (0 : ℝ) < n - p + 1 := by linarith
  have hlaw := hasLaw_noncentralF_inner_inv_nonsingularWishart hp δ hy hW hyW
  have hint := hlaw.integral_eq.trans (integral_id_noncentralFMeasure hp0 hk2 _)
  have hnn : 0 ≤ ⟪δ, (S⁻¹).toEuclideanLin δ⟫ := by
    rw [← hS.posSemidef.norm_sq_toEuclideanLin_inv_sqrt δ]
    positivity
  rw [integral_const_mul, Real.coe_toNNReal _ hnn] at hint
  have hdiv : (n - p + 1) / p ≠ 0 := div_ne_zero hk0.ne' hp0.ne'
  have hsub : n - p + 1 - 2 = n - p - 1 := by ring
  rw [hsub] at hint
  have hden : n - p - 1 ≠ 0 := by linarith
  have hkey : ∫ ω, ⟪y ω, ((W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin (y ω)⟫ ∂P =
      ((n - p + 1) / p)⁻¹ *
        ((n - p + 1) * ((p : ℝ) + ⟪δ, (S⁻¹).toEuclideanLin δ⟫) /
          ((p : ℝ) * (n - p - 1))) := by
    rw [← hint, inv_mul_cancel_left₀ hdiv]
  rw [hkey]
  field_simp

end NonsingularWishart

/-! ### Gaussian-Gram Wishart ratio law (natural degree) -/

section WishartGram

variable {p : ℕ}

/-- **Measure-level Gaussian-Wishart ratio law.** Under the product of `N(δ, S)` and `W(m, S)`
with `1 ≤ p ≤ m` and `S` positive definite, the scaled quadratic form
`((m - p + 1) / p) * ⟪y, W⁻¹ y⟫` pushes forward to the noncentral `F` law with degrees `p` and
`m - p + 1` and noncentrality `⟪δ, S⁻¹ δ⟫`. -/
theorem map_inner_inv_wishartGramMeasure {m : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (δ : EuclideanSpace ℝ (Fin p)) :
    ((multivariateGaussian δ S).prod (wishartGramMeasure m S)).map
        (fun z ↦ ((m : ℝ) - p + 1) / p *
          ⟪z.fst, ((z.snd : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin z.fst⟫) =
      noncentralFMeasure p ((m : ℝ) - p + 1) (Real.toNNReal ⟪δ, (S⁻¹).toEuclideanLin δ⟫) := by
  rw [wishartGramMeasure_eq_nonsingularWishartMeasure hS hpm]
  exact map_inner_inv_nonsingularWishartMeasure hp m hS δ

/-- **Gaussian vector against an independent Wishart matrix.** If `y` has law `N(δ, S)` with `S`
positive definite and `W` is independent of `y` with Wishart law `W(m, S)` of degree `m ≥ p ≥ 1`,
then `((m - p + 1) / p) * ⟪y, W⁻¹ y⟫` has the noncentral `F` law with degrees `p` and `m - p + 1`
and noncentrality `⟪δ, S⁻¹ δ⟫`. -/
theorem hasLaw_noncentralF_inner_inv_wishartGram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (δ : EuclideanSpace ℝ (Fin p)) {y : Ω → EuclideanSpace ℝ (Fin p)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hy : HasLaw y (multivariateGaussian δ S) P) (hW : HasLaw W (wishartGramMeasure m S) P)
    (hyW : IndepFun y W P) :
    HasLaw (fun ω ↦ ((m : ℝ) - p + 1) / p *
        ⟪y ω, ((W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin (y ω)⟫)
      (noncentralFMeasure p ((m : ℝ) - p + 1) (Real.toNNReal ⟪δ, (S⁻¹).toEuclideanLin δ⟫)) P :=
  hasLaw_noncentralF_inner_inv_nonsingularWishart hp δ hy
    (wishartGramMeasure_eq_nonsingularWishartMeasure hS hpm ▸ hW) hyW

/-- **Central Gaussian-Wishart ratio law.** When `y` is centred (`N(0, S)`) and independent of
`W ~ W(m, S)` with `S` positive definite and `1 ≤ p ≤ m`, `((m - p + 1) / p) * ⟪y, W⁻¹ y⟫` has
Fisher's central `F` law with degrees `p` and `m - p + 1`. -/
theorem hasLaw_fisherSnedecor_inner_inv_wishartGram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {y : Ω → EuclideanSpace ℝ (Fin p)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hy : HasLaw y (multivariateGaussian 0 S) P) (hW : HasLaw W (wishartGramMeasure m S) P)
    (hyW : IndepFun y W P) :
    HasLaw (fun ω ↦ ((m : ℝ) - p + 1) / p *
        ⟪y ω, ((W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin (y ω)⟫)
      (fisherSnedecorMeasure p ((m : ℝ) - p + 1)) P :=
  hasLaw_fisherSnedecor_inner_inv_nonsingularWishart hp hy
    (wishartGramMeasure_eq_nonsingularWishartMeasure hS hpm ▸ hW) hyW

/-- **Hotelling `T²` scaling for an averaged Wishart matrix.** With `S_hat = m⁻¹ • W` estimating
`S`, the rescaled Hotelling form `((m - p + 1) / (p * m)) * ⟪y, (m⁻¹ • W)⁻¹ y⟫` has the
noncentral `F` law with degrees `p` and `m - p + 1` and noncentrality `⟪δ, S⁻¹ δ⟫`. -/
theorem hasLaw_noncentralF_inner_inv_inv_smul_wishartGram {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (δ : EuclideanSpace ℝ (Fin p)) {y : Ω → EuclideanSpace ℝ (Fin p)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hy : HasLaw y (multivariateGaussian δ S) P) (hW : HasLaw W (wishartGramMeasure m S) P)
    (hyW : IndepFun y W P) :
    HasLaw (fun ω ↦ ((m : ℝ) - p + 1) / (p * m) *
        ⟪y ω, ((((m : ℝ)⁻¹ • (W ω : Matrix (Fin p) (Fin p) ℝ))⁻¹)).toEuclideanLin (y ω)⟫)
      (noncentralFMeasure p ((m : ℝ) - p + 1) (Real.toNNReal ⟪δ, (S⁻¹).toEuclideanLin δ⟫)) P :=
  hasLaw_noncentralF_inner_inv_inv_smul_nonsingularWishart hp δ hy
    (wishartGramMeasure_eq_nonsingularWishartMeasure hS hpm ▸ hW) hyW

/-- **Integrability threshold for the Gaussian-Wishart quadratic form.** With `1 ≤ p ≤ m` and `S`
positive definite, `⟪y, W⁻¹ y⟫` is integrable if and only if `p + 1 < m`. -/
theorem integrable_inner_inv_wishartGram_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (δ : EuclideanSpace ℝ (Fin p)) {y : Ω → EuclideanSpace ℝ (Fin p)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hy : HasLaw y (multivariateGaussian δ S) P) (hW : HasLaw W (wishartGramMeasure m S) P)
    (hyW : IndepFun y W P) :
    Integrable (fun ω ↦ ⟪y ω, ((W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin (y ω)⟫) P ↔
      p + 1 < m := by
  have h := integrable_inner_inv_nonsingularWishart_iff hp δ hy
    (wishartGramMeasure_eq_nonsingularWishartMeasure hS hpm ▸ hW) hyW
  exact h.trans (by exact_mod_cast Iff.rfl)

/-- **Mean of the Gaussian-Wishart quadratic form.** When `p + 1 < m` (so `m - p + 1 > 2`), the
unscaled quadratic form `⟪y, W⁻¹ y⟫` has expectation `(p + ⟪δ, S⁻¹ δ⟫) / (m - p - 1)`. -/
theorem integral_inner_inv_wishartGram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (hpm : p + 1 < m) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (δ : EuclideanSpace ℝ (Fin p)) {y : Ω → EuclideanSpace ℝ (Fin p)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hy : HasLaw y (multivariateGaussian δ S) P) (hW : HasLaw W (wishartGramMeasure m S) P)
    (hyW : IndepFun y W P) :
    ∫ ω, ⟪y ω, ((W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin (y ω)⟫ ∂P =
      ((p : ℝ) + ⟪δ, (S⁻¹).toEuclideanLin δ⟫) / ((m : ℝ) - p - 1) :=
  integral_inner_inv_nonsingularWishart (by exact_mod_cast hpm) δ hy
    (wishartGramMeasure_eq_nonsingularWishartMeasure hS (by omega : p ≤ m) ▸ hW) hyW

end WishartGram

/-! ### Checks and sharpness examples -/

section Checks

/-- Univariate check (`p = 1`): for a positive scalar variance `v`, `m * ⟪y, W⁻¹ y⟫` has the
noncentral `F(1, m; δ₀² / v)` law. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ} (hm : 1 ≤ m) {v : ℝ}
    (hv : 0 < v) (δ : EuclideanSpace ℝ (Fin 1)) {y : Ω → EuclideanSpace ℝ (Fin 1)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ)}
    (hy : HasLaw y (multivariateGaussian δ (v • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P)
    (hW : HasLaw W (wishartGramMeasure m (v • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P)
    (hyW : IndepFun y W P) :
    HasLaw (fun ω ↦ (m : ℝ) * ⟪y ω, ((W ω : Matrix (Fin 1) (Fin 1) ℝ)⁻¹).toEuclideanLin (y ω)⟫)
      (noncentralFMeasure 1 m (Real.toNNReal (δ 0 ^ 2 / v))) P := by
  have hS : (v • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := Matrix.PosDef.one.smul hv
  have h := hasLaw_noncentralF_inner_inv_wishartGram (p := 1) le_rfl hm hS δ hy hW hyW
  have hnc : ⟪δ, ((v • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹).toEuclideanLin δ⟫ = δ 0 ^ 2 / v := by
    rw [Matrix.inner_toEuclideanLin_smul_one_inv]
    simp only [RCLike.ofReal_real_eq_id, id_eq, EuclideanSpace.real_norm_sq_eq]
    simp
  simpa only [Nat.cast_one, sub_add_cancel, div_one, hnc] using h

/-- Numerical mean check: for `p = 2`, `m = 6` (`k = 5`), `S = 1`, and noncentrality `3`, the
expectation of `((m - p + 1) / p) * ⟪y, W⁻¹ y⟫` is `25 / 6`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {y : Ω → EuclideanSpace ℝ (Fin 2)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)}
    (hy : HasLaw y (multivariateGaussian (WithLp.toLp 2 ![Real.sqrt 3, 0]) 1) P)
    (hW : HasLaw W (wishartGramMeasure 6 1) P) (hyW : IndepFun y W P) :
    ∫ ω, ((6 : ℝ) - 2 + 1) / 2 *
        ⟪y ω, ((W ω : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).toEuclideanLin (y ω)⟫ ∂P = 25 / 6 := by
  have hlaw := hasLaw_noncentralF_inner_inv_wishartGram (p := 2) (m := 6) (by decide) (by decide)
    Matrix.PosDef.one (WithLp.toLp 2 ![Real.sqrt 3, 0]) hy hW hyW
  have hnc : ⟪WithLp.toLp 2 ![Real.sqrt 3, 0],
      ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).toEuclideanLin (WithLp.toLp 2 ![Real.sqrt 3, 0])⟫ = 3 := by
    rw [inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hint := hlaw.integral_eq.trans
    (integral_id_noncentralFMeasure (by norm_num) (by norm_num) _)
  rw [hnc] at hint
  norm_num at hint ⊢
  exact hint

/-- Sharpness of `p ≤ m`: when `p = 2` and `m = 1`, the pushforward of the quadratic form is a
probability measure, whereas `noncentralFMeasure 2 0 0` is the zero measure. -/
example :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).prod
        (wishartGramMeasure 1 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
        (fun z ↦ ((1 : ℝ) - 2 + 1) / 2 *
          ⟪z.fst, ((z.snd : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).toEuclideanLin z.fst⟫) ≠
      noncentralFMeasure 2 ((1 : ℝ) - 2 + 1) 0 := by
  intro h
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ×
      selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
      ((1 : ℝ) - 2 + 1) / 2 *
        ⟪z.fst, ((z.snd : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).toEuclideanLin z.fst⟫) :=
    (measurable_const_mul _).comp measurable_inner_inv_toEuclideanLin
  have hprob : IsProbabilityMeasure (((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).prod
      (wishartGramMeasure 1 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun z ↦ ((1 : ℝ) - 2 + 1) / 2 *
        ⟪z.fst, ((z.snd : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).toEuclideanLin z.fst⟫)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  rw [h, noncentralFMeasure_of_not_pos (by norm_num)] at hprob
  exact not_isProbabilityMeasure_zero hprob

/-- Sharpness of `1 ≤ p`: when `p = 0` and `m = 1`, the pushforward is a probability measure while
`noncentralFMeasure 0 2 0` is the zero measure. -/
example :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 0)) 1).prod
        (wishartGramMeasure 1 (1 : Matrix (Fin 0) (Fin 0) ℝ))).map
        (fun z ↦ ((1 : ℝ) - 0 + 1) / 0 *
          ⟪z.fst, ((z.snd : Matrix (Fin 0) (Fin 0) ℝ)⁻¹).toEuclideanLin z.fst⟫) ≠
      noncentralFMeasure 0 ((1 : ℝ) - 0 + 1) 0 := by
  intro h
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 0) ×
      selfAdjoint.submodule ℝ (Matrix (Fin 0) (Fin 0) ℝ) ↦
      ((1 : ℝ) - 0 + 1) / 0 *
        ⟪z.fst, ((z.snd : Matrix (Fin 0) (Fin 0) ℝ)⁻¹).toEuclideanLin z.fst⟫) :=
    (measurable_const_mul _).comp measurable_inner_inv_toEuclideanLin
  have hprob : IsProbabilityMeasure (((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 0)) 1).prod
      (wishartGramMeasure 1 (1 : Matrix (Fin 0) (Fin 0) ℝ))).map
      (fun z ↦ ((1 : ℝ) - 0 + 1) / 0 *
        ⟪z.fst, ((z.snd : Matrix (Fin 0) (Fin 0) ℝ)⁻¹).toEuclideanLin z.fst⟫)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  rw [h, noncentralFMeasure_of_not_pos (by norm_num)] at hprob
  exact not_isProbabilityMeasure_zero hprob

/-- Sharpness of `S.PosDef`: when `p = m = 1` and `S = 0` (positive semidefinite but singular),
the statistic is identically `0` and puts mass `1` at `{0}`, whereas `noncentralFMeasure 1 1 0` is
atomless. -/
example :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 0).prod
        (wishartGramMeasure 1 (0 : Matrix (Fin 1) (Fin 1) ℝ))).map
        (fun z ↦ ((1 : ℝ) - 1 + 1) / 1 *
          ⟪z.fst, ((z.snd : Matrix (Fin 1) (Fin 1) ℝ)⁻¹).toEuclideanLin z.fst⟫) ≠
      noncentralFMeasure 1 ((1 : ℝ) - 1 + 1) 0 := by
  intro h
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 1) ×
      selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) ↦
      ((1 : ℝ) - 1 + 1) / 1 *
        ⟪z.fst, ((z.snd : Matrix (Fin 1) (Fin 1) ℝ)⁻¹).toEuclideanLin z.fst⟫) :=
    (measurable_const_mul _).comp measurable_inner_inv_toEuclideanLin
  have h0 : ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 0).prod
      (wishartGramMeasure 1 (0 : Matrix (Fin 1) (Fin 1) ℝ))).map
      (fun z ↦ ((1 : ℝ) - 1 + 1) / 1 *
        ⟪z.fst, ((z.snd : Matrix (Fin 1) (Fin 1) ℝ)⁻¹).toEuclideanLin z.fst⟫) {0} = 1 := by
    rw [Measure.map_apply hmeas (measurableSet_singleton 0), multivariateGaussian_zero_right]
    have hwish0 : wishartGramMeasure 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) = Measure.dirac 0 := by
      rw [wishartGramMeasure_eq_map_sqrt 1 Matrix.PosSemidef.zero, CFC.sqrt_zero,
        Matrix.symmetricCongruenceLinearMap_zero]
      change (wishartGramMeasure 1 1).map (fun _ ↦ 0) = Measure.dirac 0
      simp [Measure.map_const]
    rw [hwish0, Measure.dirac_prod_dirac, Measure.dirac_apply_of_mem]
    simp
  rw [h, measure_singleton] at h0
  exact zero_ne_one h0

/-- Sharpness of independence: for `p = m = 1`, `S = 1`, `y ~ N(0, 1)`, and `W = y yᵀ ~ W(1, 1)`,
both marginal laws hold yet `⟪y, W⁻¹ y⟫ = 1` almost surely, so its law cannot equal the atomless
law `noncentralFMeasure 1 1 0`. -/
example :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1))) (y : EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1))
      (W : EuclideanSpace ℝ (Fin 1) → selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ)),
      HasLaw y (multivariateGaussian 0 1) P ∧
      HasLaw W (wishartGramMeasure 1 1) P ∧
      ¬ HasLaw (fun ω ↦ ((1 : ℝ) - 1 + 1) / 1 *
          ⟪y ω, ((W ω : Matrix (Fin 1) (Fin 1) ℝ)⁻¹).toEuclideanLin (y ω)⟫)
        (noncentralFMeasure 1 ((1 : ℝ) - 1 + 1) 0) P := by
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
  let W : EuclideanSpace ℝ (Fin 1) → selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) :=
    fun x ↦ wishartGram (fun _ : Fin 1 ↦ x)
  have hW : HasLaw W (wishartGramMeasure 1 1) P :=
    hasLaw_wishartGram_gaussian (X := fun _ : Fin 1 ↦ id) (fun _ ↦ .id) iIndepFun.of_subsingleton
  refine ⟨P, id, W, .id, hW, fun hlaw ↦ ?_⟩
  have hne : ∀ᵐ x ∂P, x 0 ≠ 0 :=
    ae_eval_ne_multivariateGaussian Matrix.PosSemidef.one 0 (by simp) 0
  have h1 : ∀ᵐ x ∂P, ((1 : ℝ) - 1 + 1) / 1 *
      ⟪x, ((W x : Matrix (Fin 1) (Fin 1) ℝ)⁻¹).toEuclideanLin x⟫ = 1 :=
    hne.mono fun x hx ↦ by
      have hW0 : (W x : Matrix (Fin 1) (Fin 1) ℝ) = (x 0 ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j
        fin_cases i
        fin_cases j
        simp [W, coe_wishartGram, Matrix.vecMulVec_apply, sq]
      rw [hW0, Matrix.inner_toEuclideanLin_smul_one_inv]
      simp only [RCLike.ofReal_real_eq_id, id_eq, EuclideanSpace.real_norm_sq_eq]
      simp [div_self (pow_ne_zero 2 hx)]
  have hne1_law : ∀ᵐ r ∂noncentralFMeasure 1 ((1 : ℝ) - 1 + 1) 0, r ≠ 1 :=
    Measure.ae_ne (noncentralFMeasure 1 ((1 : ℝ) - 1 + 1) 0) 1
  have hfalse : ∀ᵐ _ ∂P, False := (h1.and (hlaw.ae hne1_law)).mono fun _ ⟨ha, hb⟩ ↦ hb ha
  exact absurd (ae_iff.1 hfalse) (by simp)

end Checks

end TauCeti
