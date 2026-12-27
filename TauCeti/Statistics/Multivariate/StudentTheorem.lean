/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Analysis.Matrix.Scatter
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Wishart.Basic
public import TauCeti.Statistics.GaussianSample.Basic

import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Extension
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.PosDef.Smul
import TauCeti.Probability.Distributions.Gaussian.Product
import TauCeti.Probability.Distributions.Wishart.LowDimension

/-!
# The multivariate Student theorem

For `n ≥ 1` (more generally, any nonempty finite index type `ι`) independent observations
`X i` with common multivariate Gaussian law `N(μ, S)` on `EuclideanSpace ℝ (Fin p)`, the sample
mean `finiteMean ℝ X = n⁻¹ • ∑ i, X i` and the scatter matrix
`wishartGram (fun i ↦ X i - finiteMean ℝ X) = ∑ i, (X i - mean) (X i - mean)ᵀ` are independent,
with joint law `N(μ, n⁻¹ • S) ⊗ wishartGramMeasure (n - 1) S`. Viewing this symmetric-matrix
Gram sum as a plain matrix recovers `TauCeti.scatterMatrix X`
(`TauCeti.coe_wishartGram_sub_finiteMean`).

The covariance matrix `S` need not be positive definite or even positive semidefinite: when `S` is
singular the Wishart law is legitimately singular, and outside the positive-semidefinite cone both
`multivariateGaussian` and `wishartGramMeasure` totalize to point masses at `μ` and `0`, so the
product-law identity continues to hold unconditionally for every nonempty finite index type. The
marginal law of the scatter matrix, the marginal law of the sample covariance matrix, and the
independence of the sample mean and scatter matrix hold even for an empty sample.

The proof reduces a scale `S` to the standard Gaussian via `CFC.sqrt S` and
`TauCeti.Probability.wishartGramMeasure_eq_map_sqrt`. On a standard Gaussian sample of size
`m + 1`, applying the coordinate isometry `b.repr` of an orthonormal basis `b` whose first vector
is `(√(m + 1))⁻¹ • (1, …, 1)` column by column preserves the product Gaussian law
(`TauCeti.Probability.measurePreserving_linearIsometryEquiv_pi_stdGaussian`), turns the first
transformed row into `√(m + 1)` times the sample mean, and by Parseval's identity turns the Gram
sum of the remaining `m` rows into the scatter matrix of the original sample.

## Main results

* `TauCeti.coe_wishartGram_sub_finiteMean` — bridge identifying the coercion of the centered
  `wishartGram` with `TauCeti.scatterMatrix`.
* `TauCeti.map_pi_multivariateGaussian_finiteMean_wishartGram` — the joint product law of the
  sample mean and scatter matrix over any nonempty finite index type.
* `TauCeti.map_pi_multivariateGaussian_sampleMean_wishartGram` — the same joint product law on
  `Fin n` for `1 ≤ n`, written directly in terms of `(n : ℝ)⁻¹ • ∑ i, x i`.
* `TauCeti.map_pi_multivariateGaussian_finiteMean` — the marginal Gaussian law
  `N(μ, (card ι)⁻¹ • S)` of the sample mean.
* `TauCeti.map_pi_multivariateGaussian_wishartGram_sub_finiteMean` — the marginal Wishart law
  `wishartGramMeasure (card ι - 1) S` of the scatter matrix, for every finite index type.
* `TauCeti.indepFun_finiteMean_wishartGram_multivariateGaussian` — independence of the sample mean
  and the scatter matrix, for every finite index type.
* `TauCeti.map_pi_multivariateGaussian_sampleCovariance` — the scaled Wishart law of the sample
  covariance matrix `(card ι - 1)⁻¹ • scatter`.
* `ProbabilityTheory.HasLaw.finiteMean_prod_wishartGram_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.sampleMean_prod_wishartGram_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.finiteMean_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.sampleMean_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.wishartGram_sub_finiteMean_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.wishartGram_sub_sampleMean_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.indepFun_finiteMean_wishartGram_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.indepFun_sampleMean_wishartGram_multivariateGaussian`, and
  `ProbabilityTheory.HasLaw.sampleCovariance_multivariateGaussian` — the corresponding statements
  for random samples with product multivariate Gaussian law.
* `TauCeti.map_pi_gaussianReal_finiteMean_residualSumSquares` — the univariate (`p = 1`)
  specialization giving the joint product law of `finiteMean ℝ` and `TauCeti.residualSumSquares` as
  `N(m, v / n) ⊗ (v • χ²(n - 1))`.

## References

* R. Wilkinson, *MATH3030 Multivariate Statistics*, lecture notes, Section 7.1 (Proposition 7.4)
  and Section 7.2 (Proposition 7.10).
* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, Section 3.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix MatrixOrder NNReal RealInnerProductSpace

namespace TauCeti

open TauCeti.Probability

/-! ### Orthogonal change of basis on standard Gaussian samples -/

section OrthogonalHelpers

/-- On `EuclideanSpace ℝ (Fin (m + 1))`, the constant unit vector
`(√(m + 1))⁻¹ • (1, …, 1)` extends to an orthonormal basis with that vector in position `0`. -/
private theorem exists_orthonormalBasis_first_const (m : ℕ) :
    ∃ b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))),
      b 0 = (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ • WithLp.toLp 2 (fun _ : Fin (m + 1) ↦ (1 : ℝ)) := by
  let u : EuclideanSpace ℝ (Fin (m + 1)) :=
    (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ • WithLp.toLp 2 (fun _ : Fin (m + 1) ↦ (1 : ℝ))
  have hnorm : ‖(WithLp.toLp 2 fun _ : Fin (m + 1) ↦ (1 : ℝ))‖ = Real.sqrt ((m + 1 : ℕ) : ℝ) := by
    simpa [Real.sqrt_eq_rpow, ← Function.const_def] using
      PiLp.norm_toLp_const (ι := Fin (m + 1)) (p := 2) (by simp) (1 : ℝ)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, hnorm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (by positivity)
  exact exists_orthonormalBasis_fin_apply_zero_eq (by simp) hu

/-- When the `0`-th basis vector is `(√(m + 1))⁻¹ • (1, …, 1)`, dividing the `0`-th transformed
row by `√(m + 1)` recovers the sample mean. -/
private theorem finiteMean_eq_inv_sqrt_smul_orthonormalMix_zero {m p : ℕ}
    {b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1)))}
    (hb0 : b 0 = (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ • WithLp.toLp 2 (fun _ : Fin (m + 1) ↦ (1 : ℝ)))
    (z : Fin (m + 1) → EuclideanSpace ℝ (Fin p)) :
    finiteMean ℝ z =
      (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ •
        WithLp.toLp 2 fun a : Fin p ↦ b.repr (WithLp.toLp 2 fun i ↦ z i a) 0 := by
  ext a
  have hmean : (finiteMean ℝ z) a = finiteMean ℝ (fun i ↦ z i a) := by
    simpa only [EuclideanSpace.coe_proj] using map_finiteMean (EuclideanSpace.proj (𝕜 := ℝ) a) z
  rw [hmean, finiteMean_eq_inv_smul_sum, Fintype.card_fin, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, PiLp.toLp_apply, b.repr_apply_apply, hb0, real_inner_smul_left,
    EuclideanSpace.inner_const_one_left, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- When the `0`-th basis vector is `(√(m + 1))⁻¹ • (1, …, 1)`, the Gram sum of the remaining `m`
transformed rows equals the scatter matrix of the deviations from the sample mean. -/
private theorem wishartGram_sub_finiteMean_eq_orthonormalMix_succ {m p : ℕ}
    {b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1)))}
    (hb0 : b 0 = (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ • WithLp.toLp 2 (fun _ : Fin (m + 1) ↦ (1 : ℝ)))
    (z : Fin (m + 1) → EuclideanSpace ℝ (Fin p)) :
    wishartGram (fun i ↦ z i - finiteMean ℝ z) =
      wishartGram fun k : Fin m ↦
        WithLp.toLp 2 fun a : Fin p ↦ b.repr (WithLp.toLp 2 fun i ↦ z i a) k.succ := by
  have hhm : (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ =
      (((m + 1 : ℕ) : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hmean (j : Fin p) : (finiteMean ℝ z) j = finiteMean ℝ (fun i ↦ z i j) := by
    simpa only [EuclideanSpace.coe_proj] using map_finiteMean (EuclideanSpace.proj (𝕜 := ℝ) j) z
  refine Subtype.ext ?_
  ext a c
  simp only [coe_wishartGram, Matrix.sum_apply, Matrix.vecMulVec_apply, PiLp.sub_apply, hmean,
    b.repr_apply_apply]
  let col : Fin p → EuclideanSpace ℝ (Fin (m + 1)) := fun j ↦ WithLp.toLp 2 fun i ↦ z i j
  have hparseval :
      ∑ k : Fin (m + 1), ⟪b k, col a⟫ * ⟪b k, col c⟫ = ∑ i : Fin (m + 1), z i a * z i c := by
    calc ∑ k : Fin (m + 1), ⟪b k, col a⟫ * ⟪b k, col c⟫
        = ∑ k : Fin (m + 1), ⟪col a, b k⟫ * ⟪b k, col c⟫ :=
          Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm]
      _ = ⟪col a, col c⟫ := b.sum_inner_mul_inner (col a) (col c)
      _ = ∑ i : Fin (m + 1), z i a * z i c := by
          rw [PiLp.inner_apply]
          simp only [col, RCLike.inner_apply, conj_trivial, mul_comm]
  have hsucc : ∑ k : Fin m, ⟪b k.succ, col a⟫ * ⟪b k.succ, col c⟫ =
      (∑ i : Fin (m + 1), z i a * z i c) - ⟪b 0, col a⟫ * ⟪b 0, col c⟫ := by
    have hsplit := Fin.sum_univ_succ fun k : Fin (m + 1) ↦ ⟪b k, col a⟫ * ⟪b k, col c⟫
    linarith
  have h0 : ⟪b 0, col a⟫ * ⟪b 0, col c⟫ =
      ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ i, z i a) * (∑ i, z i c) := by
    rw [hb0, real_inner_smul_left, EuclideanSpace.inner_const_one_left, real_inner_smul_left,
      EuclideanSpace.inner_const_one_left]
    simp only [col]
    calc _ = (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ *
            (∑ i, z i a) * ∑ i, z i c := by ring
      _ = _ := by rw [hhm]
  have hdev := congrArg (((m + 1 : ℕ) : ℝ) * ·)
    (finiteMean_sub_mul_sub (fun i : Fin (m + 1) ↦ z i a) (fun i : Fin (m + 1) ↦ z i c))
  simp only [finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul] at hdev ⊢
  rw [hsucc, h0]
  have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
  field_simp [hm0] at hdev ⊢
  linarith

/-- Standard Gaussian case of the multivariate Student theorem on `Fin (m + 1)`. -/
private theorem map_pi_stdGaussian_fin_succ {p m : ℕ} :
    (Measure.pi fun _ : Fin (m + 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin p))).map
        (fun z ↦ (finiteMean ℝ z, wishartGram fun i ↦ z i - finiteMean ℝ z)) =
      ((stdGaussian (EuclideanSpace ℝ (Fin p))).map
        fun w ↦ (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ • w).prod (wishartGramMeasure m 1) := by
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_first_const m
  let μ₀ := Measure.pi fun _ : Fin (m + 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin p))
  let T : (Fin (m + 1) → EuclideanSpace ℝ (Fin p)) → (Fin (m + 1) → EuclideanSpace ℝ (Fin p)) :=
    fun z k ↦ WithLp.toLp 2 fun a : Fin p ↦ b.repr (WithLp.toLp 2 fun i ↦ z i a) k
  have hsplit : μ₀.map (fun z ↦ (T z 0, fun k : Fin m ↦ T z k.succ)) =
      (stdGaussian (EuclideanSpace ℝ (Fin p))).prod
        (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin p))) := by
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin p))) 0).comp
        (measurePreserving_linearIsometryEquiv_pi_stdGaussian (κ := Fin p) b.repr)
    convert hmp.map_eq using 2
    funext z
    exact Prod.ext rfl (funext fun k ↦ by simp [T, Fin.tail_def])
  let g₁ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun w ↦ (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ • w
  have hcomp : (fun z : Fin (m + 1) → EuclideanSpace ℝ (Fin p) ↦
        (finiteMean ℝ z, wishartGram fun i ↦ z i - finiteMean ℝ z)) =
      Prod.map g₁ wishartGram ∘ fun z ↦ (T z 0, fun k : Fin m ↦ T z k.succ) := by
    funext z
    exact Prod.ext (finiteMean_eq_inv_sqrt_smul_orthonormalMix_zero hb0 z)
      (wishartGram_sub_finiteMean_eq_orthonormalMix_succ hb0 z)
  have hw : (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin p))).map wishartGram =
      wishartGramMeasure m 1 := by
    simp [wishartGramMeasure_eq_map_pi]
  rw [hcomp, ← Measure.map_map ((by fun_prop : Measurable g₁).prodMap measurable_wishartGram)
    (by fun_prop), hsplit, ← Measure.map_prod_map _ _ (by fun_prop) measurable_wishartGram, hw]

/-- Scaling a standard Gaussian vector by `(√(m + 1))⁻¹`, applying `CFC.sqrt S`, and shifting by
`μ` produces `N(μ, (m + 1)⁻¹ • S)` for any matrix `S` (outside the positive-semidefinite cone both
sides equal `Measure.dirac μ`). -/
private theorem map_stdGaussian_add_sqrt_inv_sqrt {p : ℕ} (m : ℕ)
    (μ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    ((stdGaussian (EuclideanSpace ℝ (Fin p))).map
        fun w ↦ (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ • w).map
        (fun y ↦ μ + (CFC.sqrt S).toEuclideanLin y) =
      multivariateGaussian μ (((m + 1 : ℕ) : ℝ)⁻¹ • S) := by
  by_cases hS : S.PosSemidef
  · let c : ℝ := (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹
    let L : Matrix (Fin p) (Fin p) ℝ := c • CFC.sqrt S
    have hfun : (fun y ↦ μ + (CFC.sqrt S).toEuclideanLin y) ∘ (fun w ↦ c • w) =
        fun w ↦ L.toEuclideanLin w + μ := by
      funext w
      simp only [Function.comp_apply, map_smul, add_comm μ]
      congr 1
      ext a
      simp [L, Matrix.toLpLin_apply]
    have hcov : L * (1 : Matrix (Fin p) (Fin p) ℝ) * Lᵀ = ((m + 1 : ℕ) : ℝ)⁻¹ • S := by
      have hcsq : c * c = ((m + 1 : ℕ) : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      rw [Matrix.mul_one]
      simp only [L, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcsq,
        hS.sqrt_mul_transpose_sqrt]
    rw [Measure.map_map (by fun_prop) (by fun_prop), hfun, ← multivariateGaussian_zero_one,
      map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L μ, map_zero, zero_add, hcov]
  · have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.succ_pos m))
    have hS' : ¬ (((m + 1 : ℕ) : ℝ)⁻¹ • S).PosSemidef :=
      (Matrix.posSemidef_smul_iff_of_pos hpos).not.2 hS
    have hsqrt : CFC.sqrt S = 0 := CFC.sqrt_of_not_nonneg (by rwa [Matrix.nonneg_iff_posSemidef])
    have hconst : (fun y : EuclideanSpace ℝ (Fin p) ↦ μ + (CFC.sqrt S).toEuclideanLin y) =
        fun _ ↦ μ := funext fun _ ↦ by simp [hsqrt]
    rw [hconst, Measure.map_const, multivariateGaussian_of_not_posSemidef μ hS',
      Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ, one_smul]

/-- Multivariate Student theorem on `Fin (m + 1)` for any covariance parameter `S`. -/
private theorem map_pi_multivariateGaussian_fin_succ {p m : ℕ}
    (μ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    (Measure.pi fun _ : Fin (m + 1) ↦ multivariateGaussian μ S).map
        (fun x ↦ (finiteMean ℝ x, wishartGram fun i ↦ x i - finiteMean ℝ x)) =
      (multivariateGaussian μ (((m + 1 : ℕ) : ℝ)⁻¹ • S)).prod (wishartGramMeasure m S) := by
  let K : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt S
  let aff : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun z ↦ μ + K.toEuclideanLin z
  have hfactor : MeasurePreserving aff (stdGaussian (EuclideanSpace ℝ (Fin p)))
      (multivariateGaussian μ S) := ⟨by fun_prop, by simp [multivariateGaussian, aff, K]⟩
  have hpi : (Measure.pi fun _ : Fin (m + 1) ↦ multivariateGaussian μ S) =
      (Measure.pi fun _ : Fin (m + 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin p))).map
        fun z i ↦ aff (z i) :=
    (measurePreserving_pi _ _ fun _ : Fin (m + 1) ↦ hfactor).map_eq.symm
  have hcomp :
      (fun x : Fin (m + 1) → EuclideanSpace ℝ (Fin p) ↦
        (finiteMean ℝ x, wishartGram fun i ↦ x i - finiteMean ℝ x)) ∘ (fun z i ↦ aff (z i)) =
      Prod.map aff (Matrix.symmetricCongruenceLinearMap K) ∘
        fun z ↦ (finiteMean ℝ z, wishartGram fun i ↦ z i - finiteMean ℝ z) := by
    funext z
    have hmean : finiteMean ℝ (fun i ↦ aff (z i)) = aff (finiteMean ℝ z) := by
      simp only [aff, finiteMean_const_add, ← map_finiteMean]
    have hdev : (fun i ↦ aff (z i) - finiteMean ℝ (fun j ↦ aff (z j))) =
        fun i ↦ K.toEuclideanLin (z i - finiteMean ℝ z) := by
      funext i
      rw [hmean, map_sub]
      simp [aff]
    refine Prod.ext hmean ?_
    simp only [Function.comp_apply, Prod.map_apply, hdev, wishartGram_toEuclideanLin]
  have hcong : Measurable (Matrix.symmetricCongruenceLinearMap K) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hwishart :
      (wishartGramMeasure m 1).map (Matrix.symmetricCongruenceLinearMap K) =
        wishartGramMeasure m S := by
    by_cases hS : S.PosSemidef
    · exact (wishartGramMeasure_eq_map_sqrt m hS).symm
    · have hK : K = 0 := CFC.sqrt_of_not_nonneg (by rwa [Matrix.nonneg_iff_posSemidef])
      have hzero : ⇑(Matrix.symmetricCongruenceLinearMap K) = fun _ ↦ 0 :=
        funext fun _ ↦ Subtype.ext (by simp [hK])
      rw [hzero, Measure.map_const, measure_univ, one_smul,
        wishartGramMeasure_of_not_posSemidef m hS]
  rw [hpi, Measure.map_map (by fun_prop) (by fun_prop), hcomp,
    ← Measure.map_map ((by fun_prop : Measurable aff).prodMap hcong) (by fun_prop),
    map_pi_stdGaussian_fin_succ, ← Measure.map_prod_map _ _ (by fun_prop) hcong,
    map_stdGaussian_add_sqrt_inv_sqrt m μ S, hwishart]

end OrthogonalHelpers

/-! ### The multivariate Student theorem -/

section MultivariateStudent

variable {ι : Type*} [Fintype ι] {p n : ℕ}

/-- Viewing the centered Gram sum `wishartGram (fun i ↦ x i - finiteMean ℝ x)` as a plain matrix
recovers the scatter matrix `TauCeti.scatterMatrix x`. -/
theorem coe_wishartGram_sub_finiteMean (x : ι → EuclideanSpace ℝ (Fin p)) :
    (wishartGram fun i ↦ x i - finiteMean ℝ x : Matrix (Fin p) (Fin p) ℝ) = scatterMatrix x := by
  rw [coe_wishartGram, scatterMatrix_eq_sum_vecMulVec]

/-- **The multivariate Student theorem.** For a nonempty finite sample of independent observations
from `N(μ, S)`, the sample mean `finiteMean ℝ x` and the scatter matrix
`wishartGram (fun i ↦ x i - finiteMean ℝ x)` are independent, with joint law
`N(μ, (card ι)⁻¹ • S) ⊗ wishartGramMeasure (card ι - 1) S`.

No positivity hypothesis on `S` is required: singular positive-semidefinite covariances yield
singular Wishart laws, and outside the positive-semidefinite cone both sides totalize to the point
mass at `(μ, 0)`. -/
theorem map_pi_multivariateGaussian_finiteMean_wishartGram [Nonempty ι]
    (μ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    (Measure.pi fun _ : ι ↦ multivariateGaussian μ S).map
        (fun x ↦ (finiteMean ℝ x, wishartGram fun i ↦ x i - finiteMean ℝ x)) =
      (multivariateGaussian μ ((Fintype.card ι : ℝ)⁻¹ • S)).prod
        (wishartGramMeasure (Fintype.card ι - 1) S) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e : Fin (m + 1) ≃ ι :=
    (Equiv.cast (congrArg Fin hm)).symm.trans (Fintype.equivFin ι).symm
  have hcongr := (measurePreserving_piCongrLeft
    (fun _ : ι ↦ multivariateGaussian μ S) e).map_eq
  have hcomp :
      (fun x : ι → EuclideanSpace ℝ (Fin p) ↦
        (finiteMean ℝ x, wishartGram fun i ↦ x i - finiteMean ℝ x)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ EuclideanSpace ℝ (Fin p)) e) =
      fun y : Fin (m + 1) → EuclideanSpace ℝ (Fin p) ↦
        (finiteMean ℝ y, wishartGram fun j ↦ y j - finiteMean ℝ y) := by
    funext y
    have he : ∀ j, (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ EuclideanSpace ℝ (Fin p)) e y)
        (e j) = y j := fun j ↦ by
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    have hmean :
        finiteMean ℝ (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ EuclideanSpace ℝ (Fin p)) e y) =
          finiteMean ℝ y := by
      rw [← finiteMean_comp_equiv _ e]
      simp only [he]
    refine Prod.ext hmean ?_
    dsimp only [Function.comp_apply]
    rw [hmean, ← wishartGram_comp_equiv _ e]
    simp only [he]
  rw [← hcongr, Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), hcomp,
    map_pi_multivariateGaussian_fin_succ μ S, hm, Nat.succ_sub_one]

/-- **The multivariate Student theorem on `Fin n`.** For `n ≥ 1` independent observations with law
`N(μ, S)`, the sample mean `(n : ℝ)⁻¹ • ∑ i, x i` and the scatter matrix
`wishartGram (fun i ↦ x i - (n : ℝ)⁻¹ • ∑ j, x j)` have joint product law
`N(μ, n⁻¹ • S) ⊗ wishartGramMeasure (n - 1) S`.

Neither positive definiteness nor positive semidefiniteness of `S` is needed. -/
theorem map_pi_multivariateGaussian_sampleMean_wishartGram (hn : 1 ≤ n)
    (μ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    (Measure.pi fun _ : Fin n ↦ multivariateGaussian μ S).map
        (fun x ↦ (((n : ℝ)⁻¹ • ∑ i, x i),
          wishartGram fun i ↦ x i - (n : ℝ)⁻¹ • ∑ j, x j)) =
      (multivariateGaussian μ ((n : ℝ)⁻¹ • S)).prod (wishartGramMeasure (n - 1) S) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (by omega)
  simpa only [finiteMean_eq_inv_smul_sum, Fintype.card_fin] using
    map_pi_multivariateGaussian_finiteMean_wishartGram (ι := Fin n) μ S

/-- **Marginal law of the sample mean.** Under a nonempty finite sample of independent `N(μ, S)`
vectors, the sample mean has law `N(μ, (card ι)⁻¹ • S)`. -/
theorem map_pi_multivariateGaussian_finiteMean [Nonempty ι]
    (μ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    (Measure.pi fun _ : ι ↦ multivariateGaussian μ S).map (finiteMean ℝ) =
      multivariateGaussian μ ((Fintype.card ι : ℝ)⁻¹ • S) := by
  have h := congrArg (Measure.map Prod.fst)
    (map_pi_multivariateGaussian_finiteMean_wishartGram (ι := ι) μ S)
  rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_fst_prod] at h
  simpa only [Function.comp_def, measure_univ, one_smul] using h

/-- **Marginal law of the scatter matrix.** Under a finite sample of independent `N(μ, S)` vectors,
the scatter matrix of deviations from the sample mean has the Gaussian-Gram Wishart law of degree
`card ι - 1` and scale `S`. This holds also for an empty sample, where both sides are the Dirac
mass at zero. -/
theorem map_pi_multivariateGaussian_wishartGram_sub_finiteMean
    (μ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    (Measure.pi fun _ : ι ↦ multivariateGaussian μ S).map
        (fun x ↦ wishartGram fun i ↦ x i - finiteMean ℝ x) =
      wishartGramMeasure (Fintype.card ι - 1) S := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hfun : (fun x : ι → EuclideanSpace ℝ (Fin p) ↦
        wishartGram fun i ↦ x i - finiteMean ℝ x) = fun _ ↦ 0 :=
      funext fun _ ↦ Subtype.ext (by simp)
    rw [hfun, Measure.map_const, Fintype.card_eq_zero]
    simp
  · have h := congrArg (Measure.map Prod.snd)
      (map_pi_multivariateGaussian_finiteMean_wishartGram (ι := ι) μ S)
    rw [Measure.map_map measurable_snd (by fun_prop), Measure.map_snd_prod] at h
    simpa only [Function.comp_def, measure_univ, one_smul] using h

/-- **Independence of the sample mean and scatter matrix.** Under a finite sample of independent
`N(μ, S)` vectors, the sample mean and the scatter matrix of deviations from it are independent.
This holds for every finite index type (including empty) and every matrix `S`. -/
theorem indepFun_finiteMean_wishartGram_multivariateGaussian
    (μ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    IndepFun (finiteMean ℝ) (fun x ↦ wishartGram fun i ↦ x i - finiteMean ℝ x)
      (Measure.pi fun _ : ι ↦ multivariateGaussian μ S) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hfun : (finiteMean ℝ : (ι → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) =
        fun _ ↦ 0 := funext fun _ ↦ finiteMean_of_isEmpty _
    rw [hfun]
    exact indepFun_const_left 0 _
  · refine (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).2 ?_
    rw [map_pi_multivariateGaussian_finiteMean_wishartGram,
      map_pi_multivariateGaussian_finiteMean,
      map_pi_multivariateGaussian_wishartGram_sub_finiteMean]

/-- **Law of the sample covariance matrix.** Under a finite sample of independent `N(μ, S)`
vectors, the sample covariance matrix `(card ι - 1)⁻¹ • scatter` has the Gaussian-Gram Wishart law
of degree `card ι - 1` and scale `(card ι - 1)⁻¹ • S`. For `card ι ≤ 1` both sides are the Dirac
mass at zero. -/
theorem map_pi_multivariateGaussian_sampleCovariance
    (μ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    (Measure.pi fun _ : ι ↦ multivariateGaussian μ S).map
        (fun x ↦ ((Fintype.card ι - 1 : ℕ) : ℝ)⁻¹ •
          wishartGram fun i ↦ x i - finiteMean ℝ x) =
      wishartGramMeasure (Fintype.card ι - 1) (((Fintype.card ι - 1 : ℕ) : ℝ)⁻¹ • S) := by
  have hcomp :
      (fun x : ι → EuclideanSpace ℝ (Fin p) ↦
        ((Fintype.card ι - 1 : ℕ) : ℝ)⁻¹ • wishartGram fun i ↦ x i - finiteMean ℝ x) =
      (((Fintype.card ι - 1 : ℕ) : ℝ)⁻¹ • ·) ∘
        fun x ↦ wishartGram fun i ↦ x i - finiteMean ℝ x := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_pi_multivariateGaussian_wishartGram_sub_finiteMean,
    map_smul_wishartGramMeasure _ S (by positivity)]

end MultivariateStudent

end TauCeti

/-! ### Random-variable (`HasLaw`) corollaries -/

namespace ProbabilityTheory

open TauCeti TauCeti.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {p n : ℕ}
  {X : Ω → ι → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
  {S : Matrix (Fin p) (Fin p) ℝ}

/-- **The multivariate Student theorem for a random sample.** If `X` has the product law of
independent `N(μ, S)` vectors over a nonempty finite index type `ι`, then the pair
`(finiteMean ℝ (X ω), wishartGram (fun i ↦ X ω i - finiteMean ℝ (X ω)))` has the product law
`N(μ, (card ι)⁻¹ • S) ⊗ wishartGramMeasure (card ι - 1) S`. -/
theorem HasLaw.finiteMean_prod_wishartGram_multivariateGaussian [Nonempty ι]
    (hX : HasLaw X (Measure.pi fun _ : ι ↦ multivariateGaussian μ S) P) :
    HasLaw (fun ω ↦ (finiteMean ℝ (X ω), wishartGram fun i ↦ X ω i - finiteMean ℝ (X ω)))
      ((multivariateGaussian μ ((Fintype.card ι : ℝ)⁻¹ • S)).prod
        (wishartGramMeasure (Fintype.card ι - 1) S)) P :=
  (HasLaw.mk (by fun_prop)
    (map_pi_multivariateGaussian_finiteMean_wishartGram μ S)).comp hX

/-- **The multivariate Student theorem for a random sample indexed by `Fin n`.** For `n ≥ 1`
independent `N(μ, S)` observations, the sample mean and scatter matrix have the product law
`N(μ, n⁻¹ • S) ⊗ wishartGramMeasure (n - 1) S`. -/
theorem HasLaw.sampleMean_prod_wishartGram_multivariateGaussian
    {X : Ω → Fin n → EuclideanSpace ℝ (Fin p)} (hn : 1 ≤ n)
    (hX : HasLaw X (Measure.pi fun _ : Fin n ↦ multivariateGaussian μ S) P) :
    HasLaw (fun ω ↦ (((n : ℝ)⁻¹ • ∑ i, X ω i),
        wishartGram fun i ↦ X ω i - (n : ℝ)⁻¹ • ∑ j, X ω j))
      ((multivariateGaussian μ ((n : ℝ)⁻¹ • S)).prod (wishartGramMeasure (n - 1) S)) P :=
  (HasLaw.mk (by fun_prop)
    (map_pi_multivariateGaussian_sampleMean_wishartGram hn μ S)).comp hX

/-- The sample mean of a nonempty i.i.d. `N(μ, S)` random sample has law
`N(μ, (card ι)⁻¹ • S)`. -/
theorem HasLaw.finiteMean_multivariateGaussian [Nonempty ι]
    (hX : HasLaw X (Measure.pi fun _ : ι ↦ multivariateGaussian μ S) P) :
    HasLaw (fun ω ↦ finiteMean ℝ (X ω))
      (multivariateGaussian μ ((Fintype.card ι : ℝ)⁻¹ • S)) P :=
  (HasLaw.mk (by fun_prop) (map_pi_multivariateGaussian_finiteMean μ S)).comp hX

/-- The sample mean of `n ≥ 1` independent `N(μ, S)` observations has law `N(μ, n⁻¹ • S)`. -/
theorem HasLaw.sampleMean_multivariateGaussian
    {X : Ω → Fin n → EuclideanSpace ℝ (Fin p)} (hn : 1 ≤ n)
    (hX : HasLaw X (Measure.pi fun _ : Fin n ↦ multivariateGaussian μ S) P) :
    HasLaw (fun ω ↦ (n : ℝ)⁻¹ • ∑ i, X ω i)
      (multivariateGaussian μ ((n : ℝ)⁻¹ • S)) P := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (by omega)
  simpa only [finiteMean_eq_inv_smul_sum, Fintype.card_fin] using
    hX.finiteMean_multivariateGaussian

/-- The scatter matrix of an i.i.d. `N(μ, S)` random sample has the Gaussian-Gram Wishart law of
degree `card ι - 1` and scale `S`. -/
theorem HasLaw.wishartGram_sub_finiteMean_multivariateGaussian
    (hX : HasLaw X (Measure.pi fun _ : ι ↦ multivariateGaussian μ S) P) :
    HasLaw (fun ω ↦ wishartGram fun i ↦ X ω i - finiteMean ℝ (X ω))
      (wishartGramMeasure (Fintype.card ι - 1) S) P :=
  (HasLaw.mk (by fun_prop)
    (map_pi_multivariateGaussian_wishartGram_sub_finiteMean μ S)).comp hX

/-- The scatter matrix of `n` independent `N(μ, S)` observations has the Gaussian-Gram Wishart law
of degree `n - 1` and scale `S`. -/
theorem HasLaw.wishartGram_sub_sampleMean_multivariateGaussian
    {X : Ω → Fin n → EuclideanSpace ℝ (Fin p)}
    (hX : HasLaw X (Measure.pi fun _ : Fin n ↦ multivariateGaussian μ S) P) :
    HasLaw (fun ω ↦ wishartGram fun i ↦ X ω i - (n : ℝ)⁻¹ • ∑ j, X ω j)
      (wishartGramMeasure (n - 1) S) P := by
  simpa only [finiteMean_eq_inv_smul_sum, Fintype.card_fin] using
    hX.wishartGram_sub_finiteMean_multivariateGaussian

/-- The sample mean and scatter matrix of an i.i.d. `N(μ, S)` random sample are independent. -/
theorem HasLaw.indepFun_finiteMean_wishartGram_multivariateGaussian
    (hX : HasLaw X (Measure.pi fun _ : ι ↦ multivariateGaussian μ S) P) :
    IndepFun (fun ω ↦ finiteMean ℝ (X ω))
      (fun ω ↦ wishartGram fun i ↦ X ω i - finiteMean ℝ (X ω)) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hfun : (fun ω ↦ finiteMean ℝ (X ω)) = fun _ ↦ 0 :=
      funext fun _ ↦ finiteMean_of_isEmpty _
    rw [hfun]
    exact indepFun_const_left 0 _
  · exact (indepFun_iff_hasLaw_prodMk_prod hX.finiteMean_multivariateGaussian
      hX.wishartGram_sub_finiteMean_multivariateGaussian).2
        hX.finiteMean_prod_wishartGram_multivariateGaussian

/-- The sample mean and scatter matrix of an i.i.d. `N(μ, S)` random sample indexed by `Fin n`
are independent. -/
theorem HasLaw.indepFun_sampleMean_wishartGram_multivariateGaussian
    {X : Ω → Fin n → EuclideanSpace ℝ (Fin p)}
    (hX : HasLaw X (Measure.pi fun _ : Fin n ↦ multivariateGaussian μ S) P) :
    IndepFun (fun ω ↦ (n : ℝ)⁻¹ • ∑ i, X ω i)
      (fun ω ↦ wishartGram fun i ↦ X ω i - (n : ℝ)⁻¹ • ∑ j, X ω j) P := by
  simpa only [finiteMean_eq_inv_smul_sum, Fintype.card_fin] using
    hX.indepFun_finiteMean_wishartGram_multivariateGaussian

/-- The sample covariance matrix `(card ι - 1)⁻¹ • scatter` of an i.i.d. `N(μ, S)` random sample
has the Gaussian-Gram Wishart law of degree `card ι - 1` and scale `(card ι - 1)⁻¹ • S`. -/
theorem HasLaw.sampleCovariance_multivariateGaussian
    (hX : HasLaw X (Measure.pi fun _ : ι ↦ multivariateGaussian μ S) P) :
    HasLaw (fun ω ↦ ((Fintype.card ι - 1 : ℕ) : ℝ)⁻¹ •
        wishartGram fun i ↦ X ω i - finiteMean ℝ (X ω))
      (wishartGramMeasure (Fintype.card ι - 1) (((Fintype.card ι - 1 : ℕ) : ℝ)⁻¹ • S)) P :=
  hX.wishartGram_sub_finiteMean_multivariateGaussian.smul_wishartGramMeasure (by positivity)

end ProbabilityTheory

/-! ### Univariate (`p = 1`) specialization -/

namespace TauCeti

open TauCeti.Probability

/-- **Univariate Student theorem (`p = 1` specialization).** For a nonempty finite sample of
independent real Gaussian variables with mean `m` and variance `v`, the sample mean and the
residual sum of squares `TauCeti.residualSumSquares` have joint product law
`N(m, v / card ι) ⊗ (v • χ²(card ι - 1))`. -/
theorem map_pi_gaussianReal_finiteMean_residualSumSquares {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ℝ) (v : ℝ≥0) :
    (Measure.pi fun _ : ι ↦ gaussianReal m v).map
        (fun x ↦ (finiteMean ℝ x, residualSumSquares x)) =
      (gaussianReal m (v / Fintype.card ι)).prod
        ((chiSquaredMeasure (Fintype.card ι - 1 : ℕ)).map ((v : ℝ) * ·)) := by
  let μ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ m
  let S : Matrix (Fin 1) (Fin 1) ℝ := (v : ℝ) • 1
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul v.coe_nonneg
  have hS' : ((Fintype.card ι : ℝ)⁻¹ • S).PosSemidef :=
    hS.smul (inv_nonneg.2 (Nat.cast_nonneg _))
  have h1 : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (multivariateGaussian μ S) (gaussianReal m v) := by
    simpa [μ, S] using measurePreserving_eval_multivariateGaussian (μ := μ) hS (i := 0)
  have h2 : (multivariateGaussian μ ((Fintype.card ι : ℝ)⁻¹ • S)).map
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = gaussianReal m (v / Fintype.card ι) := by
    have hval := (measurePreserving_eval_multivariateGaussian (μ := μ) hS' (i := 0)).map_eq
    convert hval using 2
    ext
    simp only [S, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, NNReal.coe_div,
      NNReal.coe_natCast]
    rw [div_eq_inv_mul, Real.coe_toNNReal _ (by positivity)]
  have hpi : (Measure.pi fun _ : ι ↦ multivariateGaussian μ S).map (fun X i ↦ X i 0) =
      Measure.pi fun _ : ι ↦ gaussianReal m v :=
    (measurePreserving_pi _ _ fun _ : ι ↦ h1).map_eq
  let proj : EuclideanSpace ℝ (Fin 1) × selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) →
      ℝ × ℝ := Prod.map (fun x ↦ x 0) symmetricFinOneEquiv
  have hcomp :
      (fun x : ι → ℝ ↦ (finiteMean ℝ x, residualSumSquares x)) ∘ (fun X i ↦ X i 0) =
      proj ∘ fun X ↦ (finiteMean ℝ X, wishartGram fun i ↦ X i - finiteMean ℝ X) := by
    funext X
    have hmean : (finiteMean ℝ X) 0 = finiteMean ℝ (fun i ↦ X i 0) := by
      simpa only [EuclideanSpace.coe_proj] using map_finiteMean (EuclideanSpace.proj (𝕜 := ℝ) 0) X
    refine Prod.ext hmean.symm ?_
    simp [proj, residualSumSquares_def, symmetricFinOneEquiv_apply, coe_wishartGram,
      Matrix.sum_apply, Matrix.vecMulVec_apply, hmean, sq]
  have hwishart : (wishartGramMeasure (Fintype.card ι - 1) S).map symmetricFinOneEquiv =
      (chiSquaredMeasure (Fintype.card ι - 1 : ℕ)).map ((v : ℝ) * ·) := by
    simpa [S] using map_symmetricFinOneEquiv_wishartGramMeasure (Fintype.card ι - 1)
      (S := S) (by simp [S])
  rw [← hpi, Measure.map_map (by fun_prop) (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    map_pi_multivariateGaussian_finiteMean_wishartGram μ S,
    ← Measure.map_prod_map _ _ (by fun_prop) symmetricFinOneEquiv.continuous.measurable,
    h2, hwishart]

/-! ### Concrete checks and sharpness counterexamples -/

section Checks

/-- `n = 1` check: the scatter matrix vanishes (`0` degrees of freedom) and the joint law is
`N(μ, S) ⊗ δ₀`. -/
example (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    (Measure.pi fun _ : Fin 1 ↦ multivariateGaussian μ S).map
        (fun x ↦ (((1 : ℕ) : ℝ)⁻¹ • ∑ i, x i,
          wishartGram fun i ↦ x i - ((1 : ℕ) : ℝ)⁻¹ • ∑ j, x j)) =
      (multivariateGaussian μ S).prod (Measure.dirac 0) := by
  simpa using map_pi_multivariateGaussian_sampleMean_wishartGram (n := 1) le_rfl μ S

/-- Sharpness of `1 ≤ n`: for `n = 0` and `μ ≠ 0`, the sample mean is identically `0` while
`N(μ, 0)` is the point mass at `μ`, so the joint-law identity fails. -/
example :
    let μ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    (Measure.pi fun _ : Fin 0 ↦ multivariateGaussian μ (0 : Matrix (Fin 1) (Fin 1) ℝ)).map
        (fun x ↦ (((0 : ℕ) : ℝ)⁻¹ • ∑ i, x i,
          wishartGram fun i ↦ x i - ((0 : ℕ) : ℝ)⁻¹ • ∑ j, x j)) ≠
      (multivariateGaussian μ (((0 : ℕ) : ℝ)⁻¹ • (0 : Matrix (Fin 1) (Fin 1) ℝ))).prod
        (wishartGramMeasure (0 - 1) (0 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  intro μ h
  have hlhs : (Measure.pi fun _ : Fin 0 ↦ multivariateGaussian μ
      (0 : Matrix (Fin 1) (Fin 1) ℝ)).map
        (fun x ↦ (((0 : ℕ) : ℝ)⁻¹ • ∑ i, x i,
          wishartGram fun i ↦ x i - ((0 : ℕ) : ℝ)⁻¹ • ∑ j, x j)) =
      Measure.dirac (0, 0) := by
    have hconst : (fun x : Fin 0 → EuclideanSpace ℝ (Fin 1) ↦
        (((0 : ℕ) : ℝ)⁻¹ • ∑ i, x i,
          wishartGram fun i ↦ x i - ((0 : ℕ) : ℝ)⁻¹ • ∑ j, x j)) = fun _ ↦ (0, 0) :=
      funext fun _ ↦ Prod.ext (by simp) (Subtype.ext (by simp))
    rw [hconst, Measure.map_const]
    simp
  have hrhs : (multivariateGaussian μ (((0 : ℕ) : ℝ)⁻¹ • (0 : Matrix (Fin 1) (Fin 1) ℝ))).prod
      (wishartGramMeasure (0 - 1) (0 : Matrix (Fin 1) (Fin 1) ℝ)) = Measure.dirac (μ, 0) := by
    simp [Measure.dirac_prod_dirac]
  rw [hlhs, hrhs] at h
  have hne : (μ, (0 : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ))) ≠ (0, 0) := fun heq ↦ by
    have h01 : (1 : ℝ) = 0 := by
      simpa [μ] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (congrArg Prod.fst heq)
    norm_num at h01
  have hmass := congrArg (fun M ↦ M {(0, 0)}) h
  simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne] at hmass

/-- Explicit `n = p = 2` check: for `x = ((1, 2), (0, -1))`, the scatter matrix equals
`(1 / 2) • !![1, 3; 3, 9]` and has determinant `0`. -/
example :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 2], WithLp.toLp 2 ![0, -1]]
    let Sx : Matrix (Fin 2) (Fin 2) ℝ :=
      (wishartGram fun i ↦ x i - finiteMean ℝ x : Matrix (Fin 2) (Fin 2) ℝ)
    Sx = (1 / 2 : ℝ) • !![1, 3; 3, 9] ∧ Sx.det = 0 := by
  intro x Sx
  have hSx : Sx = (1 / 2 : ℝ) • !![1, 3; 3, 9] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Sx, x, coe_wishartGram, finiteMean_eq_inv_smul_sum, Fin.sum_univ_two] <;> norm_num
  refine ⟨hSx, ?_⟩
  rw [hSx, Matrix.det_fin_two]
  norm_num

/-- Non-positive-semidefinite totalization check: at `S = -1` and `n = 2`, both sides of the
multivariate Student theorem equal `Measure.dirac (μ, 0)`. -/
example (μ : EuclideanSpace ℝ (Fin 1)) :
    (Measure.pi fun _ : Fin 2 ↦ multivariateGaussian μ (-(1 : Matrix (Fin 1) (Fin 1) ℝ))).map
        (fun x ↦ (((2 : ℕ) : ℝ)⁻¹ • ∑ i, x i,
          wishartGram fun i ↦ x i - ((2 : ℕ) : ℝ)⁻¹ • ∑ j, x j)) =
      Measure.dirac (μ, 0) := by
  rw [map_pi_multivariateGaussian_sampleMean_wishartGram (by decide : 1 ≤ 2)]
  have hnot : ¬ (-(1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := fun h ↦ by
    have := h.diag_nonneg (i := 0)
    norm_num at this
  have hnot' : ¬ (((2 : ℕ) : ℝ)⁻¹ • -(1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    (Matrix.posSemidef_smul_iff_of_pos (by norm_num)).not.2 hnot
  rw [multivariateGaussian_of_not_posSemidef μ hnot',
    wishartGramMeasure_of_not_posSemidef _ hnot, Measure.dirac_prod_dirac]

end Checks

end TauCeti
