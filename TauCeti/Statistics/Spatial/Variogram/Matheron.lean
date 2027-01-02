/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.PositiveDefinite.CondNegDef
public import TauCeti.Probability.RandomField.Stationary
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Law
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Moments

/-!
# Matheron's variogram estimator

For data sites `sᵢ` and a lag `h`, let `N(h)` be the set of pairs `(i, j)` with `sᵢ - sⱼ = h`.
Matheron's estimator of the semivariogram at `h` from data `z` is
`γ̂(h) = (2 |N(h)|)⁻¹ ∑_{(i, j) ∈ N(h)} (zᵢ - zⱼ)²`. Lags are matched exactly, not in tolerance
classes, and at a lag with `N(h) = ∅` the estimator is `0`.

The estimator is the quadratic form `zᵀ A(h) z` of the matrix
`A(h) = (2 |N(h)|)⁻¹ ∑_{N(h)} (eᵢ - eⱼ)(eᵢ - eⱼ)ᵀ`, which is positive semidefinite and
annihilates the constant vectors; `1` denotes the all-ones vector. Hence, for Gaussian data
`N(μ • 1, S)`, the estimator does not depend on `μ`, it has the law of `∑ᵢ λᵢ uᵢ²` with `u`
standard Gaussian and `λᵢ` the eigenvalues of `√S A(h) √S`. For `S` positive semidefinite,
its mean and variance are `tr(A(h) S)` and `2 tr((A(h) S)²)`.

## Main definitions

* `TauCeti.lagPairs s h`: the set `N(h)`.
* `TauCeti.matheronEstimator s h z`: the estimate `γ̂(h)` from the data `z`.
* `TauCeti.matheronMatrix s h`: the matrix `A(h)`.

## Main results

* `TauCeti.integral_matheronEstimator`: `γ̂(h)` is unbiased, `E γ̂(h) = γ(h)`, for an
  intrinsically stationary field and a lag `h` with `N(h)` nonempty.
* `TauCeti.integral_matheronEstimator_of_trend`: with a deterministic trend `m` added to the field,
  the bias is Matheron's estimate from `m`. Both are cases of
  `TauCeti.integral_matheronEstimator_of_integral_sq_sub_eq`.
* `TauCeti.exists_forall_isCondNegDef_ne_matheronEstimator`: there are sites and data for which no
  conditionally negative definite function agrees with `γ̂` at all lags `h` with `N(h)` nonempty,
  whereas every semivariogram is conditionally negative definite.
* `TauCeti.matheronEstimator_neg`, `TauCeti.matheronEstimator_zero`: `γ̂` is even, and for distinct
  sites it vanishes at `0`.
* `TauCeti.posSemidef_matheronMatrix`, `TauCeti.matheronMatrix_mulVec_const`,
  `TauCeti.matheronEstimator_eq_dotProduct_mulVec`, collected in
  `TauCeti.matheronMatrix_properties`: `A(h)` is positive semidefinite, `A(h) 1 = 0` and
  `γ̂(h) = zᵀ A(h) z`.
* `TauCeti.matheronEstimator_ofLp_eq_inner`: `γ̂(h)` is the quadratic form of `A(h)` at
  `z - μ • 1`, for every `μ`.
* `TauCeti.map_matheronEstimator_multivariateGaussian`: the law of `γ̂(h)` under `N(μ • 1, S)`, and
  for `S` positive semidefinite, the equality of the characteristic polynomials of
  `√S A(h) √S` and `A(h) S`.
* `TauCeti.moments_matheronEstimator_multivariateGaussian`: the mean and the variance of `γ̂(h)`
  under `N(μ • 1, S)` with `S` positive semidefinite.

## References

* N. A. C. Cressie, *Statistics for Spatial Data*, revised ed., Wiley, 1993, (2.4.1)–(2.4.3),
  p. 69, and pp. 70–71.
* C. Gaetan, X. Guyon, *Spatial Statistics and Modeling*, Springer Series in Statistics,
  Springer, 2010, (5.1), p. 151 (with lag classes), and Proposition 5.1, p. 153.

The definitions and proofs are adapted from B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), file `MSSS/Geostatistics/VariogramEstimation.lean`
(`lagPairs`, `matheronEstimator`, `matheronMatrix`, `matheronMatrix_properties`,
`charpoly_sqrt_mul_matheronMatrix_mul_sqrt`, `map_matheronEstimator_gaussianLaw`,
`moments_matheronEstimator_gaussianLaw`, `integral_matheronEstimator`, `integral_sq_sub_of_mean`,
`exists_matheronEstimator_not_condNegDef`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder RealInnerProductSpace

namespace TauCeti

variable {E ι : Type*} [Sub E] [DecidableEq E] [Fintype ι]

/-! ### The estimator -/

/-- The set `N(h)` of pairs `(i, j)` of data sites with `sᵢ - sⱼ = h`. -/
def lagPairs (s : ι → E) (h : E) : Finset (ι × ι) :=
  Finset.univ.filter fun p ↦ s p.1 - s p.2 = h

theorem lagPairs_def (s : ι → E) (h : E) :
    lagPairs s h = Finset.univ.filter fun p ↦ s p.1 - s p.2 = h := (rfl)

@[simp]
theorem mem_lagPairs {s : ι → E} {h : E} {p : ι × ι} : p ∈ lagPairs s h ↔ s p.1 - s p.2 = h := by
  rw [lagPairs_def, Finset.mem_filter_univ]

/-- **Matheron's estimator** `γ̂(h) = (2 |N(h)|)⁻¹ ∑_{N(h)} (zᵢ - zⱼ)²` of the semivariogram at
the lag `h`, from the data `z` at the sites `s`. It is `0` when no pair of sites has lag `h`. -/
def matheronEstimator (s : ι → E) (h : E) (z : ι → ℝ) : ℝ :=
  (2 * (lagPairs s h).card : ℝ)⁻¹ * ∑ p ∈ lagPairs s h, (z p.1 - z p.2) ^ 2

theorem matheronEstimator_def (s : ι → E) (h : E) (z : ι → ℝ) :
    matheronEstimator s h z =
      (2 * (lagPairs s h).card : ℝ)⁻¹ * ∑ p ∈ lagPairs s h, (z p.1 - z p.2) ^ 2 := (rfl)

/-- Matheron's estimator is nonnegative. -/
theorem matheronEstimator_nonneg (s : ι → E) (h : E) (z : ι → ℝ) :
    0 ≤ matheronEstimator s h z := by
  rw [matheronEstimator_def]
  positivity

/-- At a lag that no pair of sites has, Matheron's estimator is `0`. -/
theorem matheronEstimator_of_lagPairs_eq_empty {s : ι → E} {h : E} (hN : lagPairs s h = ∅)
    (z : ι → ℝ) : matheronEstimator s h z = 0 := by
  rw [matheronEstimator_def, hN, Finset.sum_empty, mul_zero]

/-- Subtracting a common constant from the data leaves Matheron's estimator unchanged. -/
@[simp]
theorem matheronEstimator_sub_const (s : ι → E) (h : E) (z : ι → ℝ) (c : ℝ) :
    matheronEstimator s h (fun i ↦ z i - c) = matheronEstimator s h z := by
  simp only [matheronEstimator_def, sub_sub_sub_cancel_right]

/-- Matheron's estimator is a measurable function of the data. -/
@[fun_prop]
theorem measurable_matheronEstimator (s : ι → E) (h : E) : Measurable (matheronEstimator s h) := by
  simp only [funext (matheronEstimator_def s h)]
  fun_prop

/-- At distinct sites, Matheron's estimator is `0` at the lag `0`. -/
theorem matheronEstimator_zero {E : Type*} [SubtractionMonoid E] [DecidableEq E] {s : ι → E}
    (hs : Function.Injective s) (z : ι → ℝ) : matheronEstimator s 0 z = 0 := by
  rw [matheronEstimator_def, Finset.sum_eq_zero, mul_zero]
  intro p hp
  rw [hs (eq_of_sub_eq_zero (mem_lagPairs.1 hp)), sub_self, zero_pow two_ne_zero]

/-- The pairs of sites with lag `-h` are the reversed pairs with lag `h`. -/
theorem map_prodComm_lagPairs {E : Type*} [SubtractionMonoid E] [DecidableEq E] (s : ι → E)
    (h : E) :
    (lagPairs s h).map (Equiv.prodComm ι ι).toEmbedding = lagPairs s (-h) := by
  ext p
  simp only [Finset.mem_map_equiv, mem_lagPairs, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Prod.fst_swap, Prod.snd_swap]
  rw [← neg_sub, neg_eq_iff_eq_neg]

/-- Matheron's estimator is an even function of the lag. -/
@[simp]
theorem matheronEstimator_neg {E : Type*} [SubtractionMonoid E] [DecidableEq E] (s : ι → E)
    (h : E) (z : ι → ℝ) : matheronEstimator s (-h) z = matheronEstimator s h z := by
  rw [matheronEstimator_def, matheronEstimator_def, ← map_prodComm_lagPairs, Finset.card_map,
    Finset.sum_map]
  exact congrArg _ (Finset.sum_congr rfl fun p _ ↦ sub_sq_comm (z p.2) (z p.1))

/-! ### The mean of the estimator -/

section Mean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The mean of Matheron's estimator, for random data `Z` with
`E (Zᵢ - Zⱼ)² = 2 a + (mᵢ - mⱼ)²` for all pairs of sites with lag `h`: `E γ̂(h)` is `a` plus
Matheron's estimate from `m`. -/
theorem integral_matheronEstimator_of_integral_sq_sub_eq {s : ι → E} {h : E}
    (hN : (lagPairs s h).Nonempty) {Z : ι → Ω → ℝ} {a : ℝ} {m : ι → ℝ}
    (hint : ∀ p ∈ lagPairs s h, Integrable (fun ω ↦ (Z p.1 ω - Z p.2 ω) ^ 2) P)
    (hZ : ∀ p ∈ lagPairs s h, ∫ ω, (Z p.1 ω - Z p.2 ω) ^ 2 ∂P = 2 * a + (m p.1 - m p.2) ^ 2) :
    ∫ ω, matheronEstimator s h (fun i ↦ Z i ω) ∂P = a + matheronEstimator s h m := by
  have hcard : ((lagPairs s h).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.card_ne_zero
  simp only [matheronEstimator_def]
  rw [integral_const_mul, integral_finsetSum _ hint, Finset.sum_congr rfl hZ,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
  field_simp

variable {E : Type*} [AddCommGroup E] [DecidableEq E] {Z : E → Ω → ℝ}

/-- **Matheron's estimator is unbiased**: for an intrinsically stationary field `Z` observed at the
sites `s`, `E γ̂(h) = γ(h)` at every lag `h` of some pair of sites. -/
theorem integral_matheronEstimator (hZ : IsIntrinsicallyStationary Z P) (s : ι → E) {h : E}
    (hN : (lagPairs s h).Nonempty) :
    ∫ ω, matheronEstimator s h (fun i ↦ Z (s i) ω) ∂P = semivariogram Z P h := by
  rw [integral_matheronEstimator_of_integral_sq_sub_eq (a := semivariogram Z P h) (m := 0) hN
    (fun p _ ↦ (hZ.memLp_sub' (s p.1) (s p.2)).integrable_sq) fun p hp ↦ by
      rw [hZ.integral_sq_sub, mem_lagPairs.1 hp]
      simp]
  simp [matheronEstimator_def]

/-- **The bias of Matheron's estimator under a trend**: for data `m + Z` with a deterministic trend
`m` and an intrinsically stationary field `Z`, the mean of `γ̂(h)` exceeds the semivariogram of `Z`
by Matheron's estimate from the trend itself. -/
theorem integral_matheronEstimator_of_trend [IsProbabilityMeasure P]
    (hZ : IsIntrinsicallyStationary Z P) (m : E → ℝ) (s : ι → E) {h : E}
    (hN : (lagPairs s h).Nonempty) :
    ∫ ω, matheronEstimator s h (fun i ↦ m (s i) + Z (s i) ω) ∂P =
      semivariogram Z P h + matheronEstimator s h (fun i ↦ m (s i)) := by
  refine integral_matheronEstimator_of_integral_sq_sub_eq hN (fun p _ ↦ ?_) fun p hp ↦ ?_
  · simpa only [Pi.add_apply, add_sub_add_comm] using
      ((memLp_const (m (s p.1) - m (s p.2))).add (hZ.memLp_sub' (s p.1) (s p.2))).integrable_sq
  · rw [hZ.integral_sq_sub_of_trend, mem_lagPairs.1 hp]

end Mean

/-! ### Failure of conditional negative definiteness -/

/-- **Matheron's estimator need not be conditionally negative definite**: there are four sites on
the real line and data at them such that every conditionally negative definite function differs from
`γ̂` at some lag of a pair of sites. -/
theorem exists_forall_isCondNegDef_ne_matheronEstimator :
    ∃ s z : Fin 4 → ℝ, ∀ γ : ℝ → ℝ, IsCondNegDef γ →
      ∃ h, (lagPairs s h).Nonempty ∧ γ h ≠ matheronEstimator s h z := by
  refine ⟨![0, 1, 2, 3], ![0, 1, 3, 4], fun γ hγ ↦ ?_⟩
  by_contra! H
  -- the coefficients `1, -2, 1` at the points `0, 1, 2` give `2 (-2 - 2 + 9/2) = 1 > 0`
  have h0 := H 0 ⟨(0, 0), by simp⟩
  have h1 := H 1 ⟨(1, 0), by simp⟩
  have h2 := H 2 ⟨(2, 0), by simp⟩
  have h1' := H (-1) ⟨(0, 1), by simp⟩
  have h2' := H (-2) ⟨(0, 2), by simp⟩
  rw [matheronEstimator_neg] at h1' h2'
  have hval : matheronEstimator ![(0 : ℝ), 1, 2, 3] 0 ![0, 1, 3, 4] = 0 ∧
      matheronEstimator ![(0 : ℝ), 1, 2, 3] 1 ![0, 1, 3, 4] = 1 ∧
      matheronEstimator ![(0 : ℝ), 1, 2, 3] 2 ![0, 1, 3, 4] = 9 / 2 := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [matheronEstimator_def, lagPairs_def, Finset.card_filter, Finset.sum_filter]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
      norm_num
  have h := hγ.sum_nonpos ![1, -2, 1] ![0, 1, 2] (by norm_num [Fin.sum_univ_three])
  norm_num [Fin.sum_univ_three, h0, h1, h2, h1', h2', hval] at h

/-! ### The matrix of the estimator -/

section Matrix

variable [DecidableEq ι]

/-- The matrix `A(h) = (2 |N(h)|)⁻¹ ∑_{N(h)} (eᵢ - eⱼ)(eᵢ - eⱼ)ᵀ` of Matheron's estimator. It
is `0` when no pair of sites has lag `h`. -/
def matheronMatrix (s : ι → E) (h : E) : Matrix ι ι ℝ :=
  (2 * (lagPairs s h).card : ℝ)⁻¹ • ∑ p ∈ lagPairs s h,
    vecMulVec (Pi.single p.1 1 - Pi.single p.2 1) (Pi.single p.1 1 - Pi.single p.2 1)

theorem matheronMatrix_def (s : ι → E) (h : E) :
    matheronMatrix s h = (2 * (lagPairs s h).card : ℝ)⁻¹ • ∑ p ∈ lagPairs s h,
      vecMulVec (Pi.single p.1 1 - Pi.single p.2 1) (Pi.single p.1 1 - Pi.single p.2 1) := (rfl)

/-- At a lag that no pair of sites has, the matrix of Matheron's estimator is `0`. -/
theorem matheronMatrix_of_lagPairs_eq_empty {s : ι → E} {h : E} (hN : lagPairs s h = ∅) :
    matheronMatrix s h = 0 := by
  rw [matheronMatrix_def, hN, Finset.sum_empty, smul_zero]

/-- The matrix of Matheron's estimator is positive semidefinite. -/
theorem posSemidef_matheronMatrix (s : ι → E) (h : E) : (matheronMatrix s h).PosSemidef := by
  rw [matheronMatrix_def]
  refine (posSemidef_sum _ fun p _ ↦ ?_).smul (by positivity)
  simpa only [star_trivial] using
    posSemidef_vecMulVec_self_star (Pi.single p.1 1 - Pi.single p.2 1 : ι → ℝ)

/-- The matrix of Matheron's estimator annihilates the constant vectors. -/
@[simp]
theorem matheronMatrix_mulVec_const (s : ι → E) (h : E) (c : ℝ) :
    matheronMatrix s h *ᵥ (fun _ ↦ c) = 0 := by
  simp only [matheronMatrix_def, smul_mulVec, sum_mulVec, vecMulVec_single_sub_single_mulVec,
    sub_self, zero_smul, Finset.sum_const_zero, smul_zero]

/-- Matheron's estimator is the quadratic form of its matrix: `γ̂(h) = zᵀ A(h) z`. -/
theorem matheronEstimator_eq_dotProduct_mulVec (s : ι → E) (h : E) (z : ι → ℝ) :
    matheronEstimator s h z = z ⬝ᵥ (matheronMatrix s h *ᵥ z) := by
  simp only [matheronEstimator_def, matheronMatrix_def, smul_mulVec, sum_mulVec,
    vecMulVec_single_sub_single_mulVec, dotProduct_smul, dotProduct_sum, dotProduct_sub,
    dotProduct_single_one, smul_eq_mul, pow_two]

/-- **The quadratic form of Matheron's estimator**: the matrix `A(h)` is positive semidefinite,
`A(h) 1 = 0`, and `γ̂(h) = zᵀ A(h) z`. -/
theorem matheronMatrix_properties (s : ι → E) (h : E) :
    (matheronMatrix s h).PosSemidef ∧ matheronMatrix s h *ᵥ (fun _ ↦ 1) = 0 ∧
      ∀ z, matheronEstimator s h z = z ⬝ᵥ (matheronMatrix s h *ᵥ z) :=
  ⟨posSemidef_matheronMatrix s h, matheronMatrix_mulVec_const s h 1,
    matheronEstimator_eq_dotProduct_mulVec s h⟩

/-! ### Gaussian data -/

/-- Matheron's estimator is the quadratic form of its matrix at the data centred at any
constant vector `μ • 1`: `γ̂(h) = (z - μ • 1)ᵀ A(h) (z - μ • 1)`. -/
theorem matheronEstimator_ofLp_eq_inner (s : ι → E) (h : E) (μ : ℝ) (z : EuclideanSpace ℝ ι) :
    matheronEstimator s h (WithLp.ofLp z) =
      ⟪z - WithLp.toLp 2 (fun _ ↦ μ),
        (matheronMatrix s h).toEuclideanLin (z - WithLp.toLp 2 fun _ ↦ μ)⟫ := by
  have hz : (fun i ↦ WithLp.ofLp z i - μ) = WithLp.ofLp (z - WithLp.toLp 2 fun _ ↦ μ) :=
    funext fun i ↦ by simp
  rw [← matheronEstimator_sub_const s h _ μ, hz, matheronEstimator_eq_dotProduct_mulVec]
  generalize z - WithLp.toLp 2 (fun _ ↦ μ) = w
  simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]

/-- **The law of Matheron's estimator for Gaussian data**: under `N(μ • 1, S)`, `γ̂(h)` has the law
of `∑ᵢ λᵢ uᵢ²` with `u` standard Gaussian and `λᵢ` the eigenvalues of `√S A(h) √S`; and for `S`
positive semidefinite this matrix has the characteristic polynomial of `A(h) S`. The proof `hB`
that `√S A(h) √S` is symmetric only names its eigenvalues. -/
theorem map_matheronEstimator_multivariateGaussian (s : ι → E) (h : E) (μ : ℝ)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hB : (CFC.sqrt S * matheronMatrix s h * CFC.sqrt S).IsHermitian) :
    (multivariateGaussian (WithLp.toLp 2 fun _ ↦ μ) S).map
        (fun z ↦ matheronEstimator s h (WithLp.ofLp z)) =
      (stdGaussian (EuclideanSpace ℝ ι)).map
        (fun u ↦ ∑ i, hB.eigenvalues i * ((WithLp.ofLp u) i) ^ 2) ∧
      (CFC.sqrt S * matheronMatrix s h * CFC.sqrt S).charpoly =
        (matheronMatrix s h * S).charpoly := by
  refine ⟨?_, ?_⟩
  · simp only [matheronEstimator_ofLp_eq_inner s h μ]
    rw [Probability.map_inner_toEuclideanLin_sub_multivariateGaussian _ S hB,
      ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def]
  · rw [hS.charpoly_sqrt_mul_mul_sqrt, Matrix.charpoly_mul_comm]

/-- **The moments of Matheron's estimator for Gaussian data**: under `N(μ • 1, S)` with `S`
positive semidefinite, `γ̂(h)` has mean `tr(A(h) S)` and variance `2 tr((A(h) S)²)`. -/
theorem moments_matheronEstimator_multivariateGaussian (s : ι → E) (h : E) (μ : ℝ)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∫ z, matheronEstimator s h (WithLp.ofLp z) ∂multivariateGaussian (WithLp.toLp 2 fun _ ↦ μ) S =
        (matheronMatrix s h * S).trace ∧
      Var[fun z ↦ matheronEstimator s h (WithLp.ofLp z);
          multivariateGaussian (WithLp.toLp 2 fun _ ↦ μ) S] =
        2 * ((matheronMatrix s h * S) ^ 2).trace := by
  simp only [matheronEstimator_ofLp_eq_inner s h μ]
  exact ⟨Probability.integral_inner_toEuclideanLin_sub_multivariateGaussian _ hS _,
    Probability.variance_inner_toEuclideanLin_sub_multivariateGaussian _ hS
      (posSemidef_matheronMatrix s h).isHermitian⟩

end Matrix

end TauCeti
