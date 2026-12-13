/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.CondNegDef
public import TauCeti.Probability.RandomField.Stationary
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Lp.Matrix

/-!
# Kriging with a variogram

For sites `x : ι → G` in an additive group, a target site `x₀` and weights `λ : ι → ℝ` summing to
`1`, the mean squared error of the predictor `∑ λᵢ Z(xᵢ)` of `Z(x₀)` for an intrinsically
stationary field `Z` with semivariogram `γ` is
`variogramMSE γ x x₀ λ = 2 ∑ λᵢ γ(x₀ - xᵢ) - ∑ λᵢ λⱼ γ(xᵢ - xⱼ)`.
No mean or variance of `Z(t)` itself enters.

For an even conditionally negative definite `γ` the function `variogramMSE γ x x₀` is bounded
below by `γ 0` and convex on the weights summing to `1`. It attains its minimum there, and the
minimizers are the solutions of the variogram kriging system
`∑ⱼ λⱼ γ(xᵢ - xⱼ) + μ = γ(x₀ - xᵢ)`. Write `Γ = (γ(xᵢ - xⱼ))`, `g = (γ(x₀ - xᵢ))ᵢ` and `one`
for the vector of ones. When `Γ` is nonsingular and `oneᵀ Γ⁻¹ one ≠ 0` the minimizer and the
minimum have a closed form.

## Main definitions

* `TauCeti.variogramMSE`: the variogram form `2 ∑ λᵢ γ(x₀ - xᵢ) - ∑ λᵢ λⱼ γ(xᵢ - xⱼ)` of the
  mean squared error.

## Main results

* `TauCeti.integral_sq_sub_eq_variogramMSE`: for an intrinsically stationary field and weights
  summing to `1`, `E (Z(x₀) - ∑ λᵢ Z(xᵢ))² = variogramMSE (semivariogram Z P) x x₀ λ`.
* `TauCeti.le_variogramMSE`: `γ 0 ≤ variogramMSE γ x x₀ λ` for an even conditionally negative
  definite `γ` and weights summing to `1`.
* `TauCeti.variogramMSE_add_const`: replacing `γ` by `γ + c` adds `c` on the weights summing to
  `1`, so the kriging system and its solutions do not change.
* `TauCeti.variogramMSE_eq_sum_add`: at a solution `(λ, μ)` of the kriging system the value is
  `∑ λᵢ γ(x₀ - xᵢ) + μ`.
* `TauCeti.isMinOn_variogramMSE_iff`: the variogram kriging system: a minimizer exists, the
  minimizers are the solutions of the system, and the minimum is `∑ λᵢ γ(x₀ - xᵢ) + μ`.
* `TauCeti.variogramMSE_closedForm`: the minimizer `Γ⁻¹(g - μ one)` and the minimum
  `gᵀΓ⁻¹g - (oneᵀΓ⁻¹g - 1)² / (oneᵀΓ⁻¹one)` when `Γ` is nonsingular and `oneᵀΓ⁻¹one ≠ 0`.

## References

* N. Cressie, *Statistics for Spatial Data*, revised edition, Wiley, 1993, §3.2, (3.2.4)–(3.2.12),
  pp. 120–122.
* J.-P. Chilès and P. Delfiner, *Geostatistics: Modeling Spatial Uncertainty*, 2nd edition,
  Wiley, 2012, (3.19), p. 164.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Finset

namespace TauCeti

variable {ι G : Type*} [Fintype ι] [AddCommGroup G]

/-- The **variogram form of the mean squared error** of weights `λ` for predicting the value at
`x₀` from the values at the sites `x`: `2 ∑ λᵢ γ(x₀ - xᵢ) - ∑ λᵢ λⱼ γ(xᵢ - xⱼ)`. -/
def variogramMSE (γ : G → ℝ) (x : ι → G) (x₀ : G) (lam : ι → ℝ) : ℝ :=
  2 * ∑ i, lam i * γ (x₀ - x i) - ∑ i, ∑ j, lam i * lam j * γ (x i - x j)

/-- The defining formula for `variogramMSE`. -/
theorem variogramMSE_def (γ : G → ℝ) (x : ι → G) (x₀ : G) (lam : ι → ℝ) :
    variogramMSE γ x x₀ lam =
      2 * ∑ i, lam i * γ (x₀ - x i) - ∑ i, ∑ j, lam i * lam j * γ (x i - x j) := (rfl)

section MSE

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : G → Ω → ℝ}

/-- For an intrinsically stationary field, the product of the increments `Z s - Z t` and
`Z s - Z u` is integrable with mean `γ(s - t) + γ(s - u) - γ(u - t)`, with `γ` the
semivariogram. -/
private theorem integral_sub_mul_sub (hZ : IsIntrinsicallyStationary Z P) (s t u : G) :
    Integrable (fun ω ↦ (Z s ω - Z t ω) * (Z s ω - Z u ω)) P ∧
      ∫ ω, (Z s ω - Z t ω) * (Z s ω - Z u ω) ∂P =
        semivariogram Z P (s - t) + semivariogram Z P (s - u) - semivariogram Z P (u - t) := by
  -- Each increment `Z (a + h) - Z a` is square integrable and centred, so its second moment is
  -- its variance `2 γ(h)`; the product is a polarization of three such squares.
  have hsq (a b : G) : Integrable (fun ω ↦ (Z b ω - Z a ω) ^ 2) P ∧
      ∫ ω, (Z b ω - Z a ω) ^ 2 ∂P = 2 * semivariogram Z P (b - a) := by
    have hm := hZ.memLp_sub a (b - a)
    have hc := hZ.integral_sub_eq_zero a (b - a)
    have hv := hZ.variance_sub a (b - a)
    simp only [add_sub_cancel] at hm hc hv
    refine ⟨hm.integrable_sq, ?_⟩
    rw [← hv, variance_of_integral_eq_zero hm.aestronglyMeasurable.aemeasurable hc]
  have hpol : (fun ω ↦ (Z s ω - Z t ω) * (Z s ω - Z u ω)) = fun ω ↦
      ((Z s ω - Z t ω) ^ 2 + (Z s ω - Z u ω) ^ 2 - (Z u ω - Z t ω) ^ 2) / 2 := by
    funext ω
    ring
  have hi := ((hsq t s).1.add (hsq u s).1).sub (hsq t u).1
  rw [hpol]
  refine ⟨hi.div_const 2, ?_⟩
  rw [integral_div, integral_sub, integral_add (hsq t s).1 (hsq u s).1, (hsq t s).2,
    (hsq u s).2, (hsq t u).2]
  · ring
  · exact (hsq t s).1.add (hsq u s).1
  · exact (hsq t u).1

/-- **Mean squared error through the semivariogram**: for an intrinsically stationary field and
weights summing to `1`, `E (Z(x₀) - ∑ λᵢ Z(xᵢ))²` is `variogramMSE` of the semivariogram. -/
theorem integral_sq_sub_eq_variogramMSE (hZ : IsIntrinsicallyStationary Z P) (x : ι → G)
    (x₀ : G) {lam : ι → ℝ} (hlam : ∑ i, lam i = 1) :
    ∫ ω, (Z x₀ ω - ∑ i, lam i * Z (x i) ω) ^ 2 ∂P =
      variogramMSE (semivariogram Z P) x x₀ lam := by
  -- The error is `∑ λᵢ (Z(x₀) - Z(xᵢ))`, and its square is a double sum of increment products.
  have herr (ω : Ω) : (Z x₀ ω - ∑ i, lam i * Z (x i) ω) ^ 2 =
      ∑ i, ∑ j, lam i * lam j * ((Z x₀ ω - Z (x i) ω) * (Z x₀ ω - Z (x j) ω)) := by
    have : Z x₀ ω - ∑ i, lam i * Z (x i) ω = ∑ i, lam i * (Z x₀ ω - Z (x i) ω) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hlam, one_mul]
    rw [this, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have hint (i j : ι) := integral_sub_mul_sub hZ x₀ (x i) (x j)
  simp_rw [herr]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).1.const_mul _]
  simp_rw [integral_finsetSum _ fun j _ ↦ (hint _ j).1.const_mul _, integral_const_mul,
    (hint _ _).2]
  set γ := semivariogram Z P
  -- Two of the three resulting double sums collapse by `∑ λ = 1`; the third is symmetric.
  have h1 : ∑ i, ∑ j, lam i * lam j * γ (x₀ - x i) = ∑ i, lam i * γ (x₀ - x i) :=
    sum_congr rfl fun i _ ↦ by rw [← sum_mul, ← mul_sum, hlam, mul_one]
  have h2 : ∑ i, ∑ j, lam i * lam j * γ (x₀ - x j) = ∑ i, lam i * γ (x₀ - x i) := by
    rw [sum_comm, ← h1]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have h3 : ∑ i, ∑ j, lam i * lam j * γ (x j - x i) =
      ∑ i, ∑ j, lam i * lam j * γ (x i - x j) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, h1, h2, h3, variogramMSE_def]
  ring

end MSE

section System

variable {γ : G → ℝ} (x : ι → G) (x₀ : G)

/-- `variogramMSE` in matrix form: `2 λ ⬝ᵥ g - λ ⬝ᵥ Γ λ`, with `g = (γ(x₀ - xᵢ))ᵢ` and
`Γ = (γ(xᵢ - xⱼ))`. -/
private theorem variogramMSE_eq_dotProduct (lam : ι → ℝ) :
    variogramMSE γ x x₀ lam = 2 * (lam ⬝ᵥ fun i ↦ γ (x₀ - x i)) -
      lam ⬝ᵥ (Matrix.of fun i j ↦ γ (x i - x j)) *ᵥ lam := by
  simp only [variogramMSE_def, dotProduct, mulVec, of_apply, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

omit [Fintype ι] in
/-- For an even `γ`, the matrix `(γ(xᵢ - xⱼ))` is symmetric. -/
private theorem transpose_of_sub (heven : ∀ h, γ (-h) = γ h) :
    (Matrix.of fun i j ↦ γ (x i - x j))ᵀ = Matrix.of fun i j ↦ γ (x i - x j) := by
  ext i j
  simp only [transpose_apply, of_apply]
  rw [← neg_sub, heven]

/-- Expansion of `variogramMSE` along the line `λ + t d`, for an even `γ`. -/
private theorem variogramMSE_add_smul (heven : ∀ h, γ (-h) = γ h) (lam d : ι → ℝ) (t : ℝ) :
    variogramMSE γ x x₀ (lam + t • d) = variogramMSE γ x x₀ lam +
      2 * t * (d ⬝ᵥ ((fun i ↦ γ (x₀ - x i)) - (Matrix.of fun i j ↦ γ (x i - x j)) *ᵥ lam)) -
      t ^ 2 * (d ⬝ᵥ (Matrix.of fun i j ↦ γ (x i - x j)) *ᵥ d) := by
  have hs : lam ⬝ᵥ (Matrix.of fun i j ↦ γ (x i - x j)) *ᵥ d =
      d ⬝ᵥ (Matrix.of fun i j ↦ γ (x i - x j)) *ᵥ lam := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_of_sub x heven, dotProduct_comm]
  rw [variogramMSE_eq_dotProduct, variogramMSE_eq_dotProduct]
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, dotProduct_sub, smul_eq_mul]
  rw [hs]
  ring

/-- For a conditionally negative definite `γ`, the quadratic form of `(γ(xᵢ - xⱼ))` is
nonpositive on the vectors summing to `0`. -/
private theorem dotProduct_mulVec_nonpos (hγ : IsCondNegDef γ) {d : ι → ℝ} (hd : ∑ i, d i = 0) :
    d ⬝ᵥ (Matrix.of fun i j ↦ γ (x i - x j)) *ᵥ d ≤ 0 := by
  refine le_of_eq_of_le ?_ (hγ.sum_nonpos d x hd)
  simp only [dotProduct, mulVec, of_apply, mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- **Lower bound**: for an even conditionally negative definite `γ` and weights summing to `1`,
`γ 0 ≤ variogramMSE γ x x₀ λ`. -/
theorem le_variogramMSE (hγ : IsCondNegDef γ) (heven : ∀ h, γ (-h) = γ h) {lam : ι → ℝ}
    (hlam : ∑ i, lam i = 1) : γ 0 ≤ variogramMSE γ x x₀ lam := by
  -- Apply the defining inequality to the sites `x₀, x₁, …` with coefficients `1, -λ₁, …`.
  have h := hγ.sum_nonpos (fun a : Option ι ↦ a.elim 1 fun i ↦ -lam i)
    (fun a : Option ι ↦ a.elim x₀ x) (by simp [Fintype.sum_option, hlam])
  have hsym : ∑ i, lam i * γ (x i - x₀) = ∑ i, lam i * γ (x₀ - x i) :=
    sum_congr rfl fun i _ ↦ by rw [← neg_sub, heven]
  simp only [Fintype.sum_option, Option.elim, sub_self, sum_add_distrib, neg_mul, mul_neg,
    one_mul, mul_one, sum_neg_distrib] at h
  rw [variogramMSE_def]
  linarith

/-- Adding a constant `c` to `γ` adds `c` to `variogramMSE` on the weights summing to `1`. -/
theorem variogramMSE_add_const (γ : G → ℝ) (c : ℝ) {lam : ι → ℝ} (hlam : ∑ i, lam i = 1) :
    variogramMSE (fun h ↦ γ h + c) x x₀ lam = variogramMSE γ x x₀ lam + c := by
  have h1 : ∑ i, lam i * c = c := by rw [← sum_mul, hlam, one_mul]
  have h2 : ∑ i, ∑ j, lam i * lam j * c = c := by
    simp only [mul_assoc, ← mul_sum, h1]
  simp only [variogramMSE_def, mul_add, sum_add_distrib]
  rw [h1, h2]
  ring

/-- **Value at a solution of the kriging system**: if `∑ⱼ λⱼ γ(xᵢ - xⱼ) + μ = γ(x₀ - xᵢ)` for
all `i` and `∑ λᵢ = 1`, then `variogramMSE γ x x₀ λ = ∑ λᵢ γ(x₀ - xᵢ) + μ`. -/
theorem variogramMSE_eq_sum_add {lam : ι → ℝ} (hlam : ∑ i, lam i = 1) {μ : ℝ}
    (h : ∀ i, ∑ j, lam j * γ (x i - x j) + μ = γ (x₀ - x i)) :
    variogramMSE γ x x₀ lam = ∑ i, lam i * γ (x₀ - x i) + μ := by
  have hrow (i : ι) : ∑ j, lam i * lam j * γ (x i - x j) = lam i * γ (x₀ - x i) - lam i * μ := by
    rw [← h i]
    simp only [mul_add, mul_sum, mul_assoc, add_sub_cancel_right]
  simp only [variogramMSE_def, hrow, sum_sub_distrib, ← sum_mul, hlam, one_mul]
  ring

/-- **First-order condition**: for an even conditionally negative definite `γ`, weights `λ`
summing to `1` minimize `variogramMSE` on the weights summing to `1` if and only if the
gradient `g - Γ λ` is orthogonal to the directions summing to `0`. -/
private theorem isMinOn_variogramMSE_iff_forall (hγ : IsCondNegDef γ)
    (heven : ∀ h, γ (-h) = γ h) {lam : ι → ℝ} (hlam : ∑ i, lam i = 1) :
    IsMinOn (variogramMSE γ x x₀) {l | ∑ i, l i = 1} lam ↔ ∀ d : ι → ℝ, ∑ i, d i = 0 →
      d ⬝ᵥ ((fun i ↦ γ (x₀ - x i)) - (Matrix.of fun i j ↦ γ (x i - x j)) *ᵥ lam) = 0 := by
  constructor
  · intro hmin d hd
    have key (t : ℝ) := variogramMSE_add_smul x x₀ heven lam d t ▸
      isMinOn_iff.1 hmin (lam + t • d) (by simp [sum_add_distrib, ← mul_sum, hlam, hd])
    have hC := dotProduct_mulVec_nonpos x hγ hd
    generalize d ⬝ᵥ (Matrix.of fun i j ↦ γ (x i - x j)) *ᵥ d = C at key hC
    generalize d ⬝ᵥ ((fun i ↦ γ (x₀ - x i)) - (Matrix.of fun i j ↦ γ (x i - x j)) *ᵥ lam) = A
      at key ⊢
    -- Along `λ + t d` with `t = -A / (|C| + 1)` the function would decrease.
    by_contra hA
    have hK : 0 < |C| + 1 := by positivity
    have ht : -A / (|C| + 1) ≠ 0 := div_ne_zero (neg_ne_zero.2 hA) hK.ne'
    have h := key (-A / (|C| + 1))
    have hA' : A = -((-A / (|C| + 1)) * (|C| + 1)) := by field_simp
    generalize -A / (|C| + 1) = t at h ht hA'
    subst hA'
    nlinarith [sq_pos_of_ne_zero ht, mul_nonneg (sq_nonneg t)
      (by linarith [neg_abs_le C] : 0 ≤ |C| + C)]
  · intro h
    refine isMinOn_iff.2 fun l hl ↦ ?_
    have hd : ∑ i, (l - lam) i = 0 := by
      simp only [Set.mem_ofPred_eq] at hl
      simp [sum_sub_distrib, hl, hlam]
    have hl' := variogramMSE_add_smul x x₀ heven lam (l - lam) 1
    rw [one_smul, add_sub_cancel, h _ hd] at hl'
    have hC := dotProduct_mulVec_nonpos x hγ hd
    linarith

/-- A vector orthogonal to all vectors summing to `0` is constant. -/
private theorem forall_dotProduct_eq_zero_iff {w : ι → ℝ} (i₀ : ι) :
    (∀ d : ι → ℝ, ∑ i, d i = 0 → d ⬝ᵥ w = 0) ↔ ∀ i, w i = w i₀ := by
  classical
  constructor
  · intro h i
    have := h (Pi.single i 1 - Pi.single i₀ 1) (by simp [sum_sub_distrib])
    simpa [sub_dotProduct, sub_eq_zero] using this
  · intro h d hd
    simp only [dotProduct, h _]
    rw [← sum_mul, hd, zero_mul]

/-- The kriging system as orthogonality of the gradient to the directions summing to `0`. -/
private theorem exists_system_iff (lam : ι → ℝ) (i₀ : ι) :
    (∃ μ : ℝ, ∀ i, ∑ j, lam j * γ (x i - x j) + μ = γ (x₀ - x i)) ↔ ∀ d : ι → ℝ,
      ∑ i, d i = 0 →
        d ⬝ᵥ ((fun i ↦ γ (x₀ - x i)) - (Matrix.of fun i j ↦ γ (x i - x j)) *ᵥ lam) = 0 := by
  rw [forall_dotProduct_eq_zero_iff i₀]
  have hsum (i : ι) : ∑ j, γ (x i - x j) * lam j = ∑ j, lam j * γ (x i - x j) :=
    sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp only [Pi.sub_apply, mulVec, dotProduct, of_apply, hsum]
  constructor
  · rintro ⟨μ, hμ⟩ i
    linarith [hμ i, hμ i₀]
  · intro h
    exact ⟨γ (x₀ - x i₀) - ∑ j, lam j * γ (x i₀ - x j), fun i ↦ by linarith [h i]⟩

/-- A symmetric real linear system `M w = b` is solvable when `b` is orthogonal to the kernel
of `M`. -/
private theorem exists_mulVec_eq {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : Mᵀ = M) {b : n → ℝ} (hb : ∀ u, M *ᵥ u = 0 → u ⬝ᵥ b = 0) : ∃ w, M *ᵥ w = b := by
  classical
  have hT : M.toEuclideanLin.IsSymmetric := by
    rw [isSymmetric_toEuclideanLin_iff, IsHermitian, conjTranspose_eq_transpose_of_trivial, hM]
  have hmem : WithLp.toLp 2 b ∈ LinearMap.range M.toEuclideanLin := by
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range M.toEuclideanLin),
      hT.orthogonal_range, Submodule.mem_orthogonal]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have h0 : M *ᵥ u.ofLp = 0 := by simpa [toLpLin_apply] using congrArg WithLp.ofLp hu
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using hb u.ofLp h0
  obtain ⟨w, hw⟩ := hmem
  exact ⟨w.ofLp, by simpa [toLpLin_apply] using congrArg WithLp.ofLp hw⟩

/-- The kernel of the bordered kriging matrix is orthogonal to the right-hand side `(g, 1)`:
along a kernel direction `v` the function `variogramMSE` is affine, and it is bounded below. -/
private theorem dotProduct_add_eq_zero_of_mem_ker [Nonempty ι] (hγ : IsCondNegDef γ)
    (heven : ∀ h, γ (-h) = γ h) {v : ι → ℝ} {s : ℝ} (hv : ∑ i, v i = 0)
    (hs : ∀ i, s + ∑ j, γ (x i - x j) * v j = 0) :
    v ⬝ᵥ (fun i ↦ γ (x₀ - x i)) + s = 0 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hΓv : (Matrix.of fun i j ↦ γ (x i - x j)) *ᵥ v = fun _ ↦ -s := by
    funext i
    simp only [mulVec, dotProduct, of_apply]
    linarith [hs i]
  have hvv : v ⬝ᵥ (Matrix.of fun i j ↦ γ (x i - x j)) *ᵥ v = 0 := by
    simp [hΓv, dotProduct, ← sum_mul, hv]
  have hvl : v ⬝ᵥ ((fun i ↦ γ (x₀ - x i)) - (Matrix.of fun i j ↦ γ (x i - x j)) *ᵥ
      Pi.single i₀ 1) = v ⬝ᵥ (fun i ↦ γ (x₀ - x i)) + s := by
    rw [dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, transpose_of_sub x heven, hΓv]
    simp [dotProduct, Pi.single_apply]
  by_contra hA
  set Q := variogramMSE γ x x₀ (Pi.single i₀ 1)
  have key := le_variogramMSE x x₀ hγ heven (lam := Pi.single i₀ 1 +
    ((γ 0 - Q - 1) / (2 * (v ⬝ᵥ (fun i ↦ γ (x₀ - x i)) + s))) • v)
    (by simp [sum_add_distrib, ← mul_sum, hv])
  rw [variogramMSE_add_smul x x₀ heven, hvl, hvv] at key
  have : 2 * ((γ 0 - Q - 1) / (2 * (v ⬝ᵥ (fun i ↦ γ (x₀ - x i)) + s))) *
      (v ⬝ᵥ (fun i ↦ γ (x₀ - x i)) + s) = γ 0 - Q - 1 := by
    field_simp
  linarith

/-- **Existence** of a solution of the variogram kriging system with weights summing to `1`, for
an even conditionally negative definite `γ` and a nonempty set of sites. -/
private theorem exists_system [Nonempty ι] (hγ : IsCondNegDef γ) (heven : ∀ h, γ (-h) = γ h) :
    ∃ lam : ι → ℝ, ∑ i, lam i = 1 ∧
      ∃ μ : ℝ, ∀ i, ∑ j, lam j * γ (x i - x j) + μ = γ (x₀ - x i) := by
  classical
  -- The bordered matrix `[[Γ, one], [oneᵀ, 0]]`, indexed by `Option ι` with `none` the border.
  let M : Matrix (Option ι) (Option ι) ℝ := Matrix.of fun a b ↦
    a.elim (b.elim 0 fun _ ↦ 1) fun i ↦ b.elim 1 fun j ↦ γ (x i - x j)
  have hM : Mᵀ = M := by
    ext (_ | i) (_ | j)
    · rfl
    · rfl
    · rfl
    · simp only [M, transpose_apply, of_apply, Option.elim]
      rw [← neg_sub, heven]
  obtain ⟨w, hw⟩ := exists_mulVec_eq hM (b := fun a ↦ a.elim 1 fun i ↦ γ (x₀ - x i)) (by
    intro u hu
    have h := congrFun hu
    simp only [mulVec, dotProduct, Fintype.sum_option, M, of_apply, Option.elim,
      Pi.zero_apply] at h
    have := dotProduct_add_eq_zero_of_mem_ker x x₀ hγ heven (v := fun i ↦ u (some i))
      (s := u none) (by simpa using h none) (fun i ↦ by simpa using h (some i))
    simpa [dotProduct, Fintype.sum_option, add_comm, mul_comm] using this)
  have h := congrFun hw
  simp only [mulVec, dotProduct, Fintype.sum_option, M, of_apply, Option.elim] at h
  refine ⟨fun i ↦ w (some i), by simpa using h none, w none, fun i ↦ ?_⟩
  have := h (some i)
  simp only [one_mul] at this
  rw [← this, add_comm]
  exact congrArg (w none + ·) (sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- **The variogram kriging system**: for an even conditionally negative definite `γ`, a
minimizer of `variogramMSE` over the weights summing to `1` exists; `λ` is one if and only if
`∑ⱼ λⱼ γ(xᵢ - xⱼ) + μ = γ(x₀ - xᵢ)` for all `i` and some `μ`; and the minimum is then
`∑ λᵢ γ(x₀ - xᵢ) + μ`. -/
theorem isMinOn_variogramMSE_iff [Nonempty ι] (hγ : IsCondNegDef γ)
    (heven : ∀ h, γ (-h) = γ h) :
    (∃ lam, IsMinOn (variogramMSE γ x x₀) {l | ∑ i, l i = 1} lam ∧ ∑ i, lam i = 1) ∧
      ∀ lam : ι → ℝ, ∑ i, lam i = 1 →
        (IsMinOn (variogramMSE γ x x₀) {l | ∑ i, l i = 1} lam ↔
          ∃ μ : ℝ, ∀ i, ∑ j, lam j * γ (x i - x j) + μ = γ (x₀ - x i)) ∧
        ∀ μ : ℝ, (∀ i, ∑ j, lam j * γ (x i - x j) + μ = γ (x₀ - x i)) →
          variogramMSE γ x x₀ lam = ∑ i, lam i * γ (x₀ - x i) + μ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hiff (lam : ι → ℝ) (hlam : ∑ i, lam i = 1) :
      IsMinOn (variogramMSE γ x x₀) {l | ∑ i, l i = 1} lam ↔
        ∃ μ : ℝ, ∀ i, ∑ j, lam j * γ (x i - x j) + μ = γ (x₀ - x i) := by
    rw [isMinOn_variogramMSE_iff_forall x x₀ hγ heven hlam, exists_system_iff x x₀ lam i₀]
  obtain ⟨lam, hlam, hsys⟩ := exists_system x x₀ hγ heven
  exact ⟨⟨lam, (hiff lam hlam).2 hsys, hlam⟩, fun lam hlam ↦
    ⟨hiff lam hlam, fun μ h ↦ variogramMSE_eq_sum_add x x₀ hlam h⟩⟩

/-- **Closed form** (Cressie, p. 122): for an even conditionally negative definite `γ`, with
`Γ = (γ(xᵢ - xⱼ))`, `g = (γ(x₀ - xᵢ))ᵢ` and `one` the vector of ones, if `Γ` is nonsingular and
`oneᵀΓ⁻¹one ≠ 0`, the minimum of `variogramMSE` over the weights summing to `1` is
`gᵀΓ⁻¹g - (oneᵀΓ⁻¹g - 1)² / (oneᵀΓ⁻¹one)`, attained at `Γ⁻¹(g - μ one)` with
`μ = (oneᵀΓ⁻¹g - 1) / (oneᵀΓ⁻¹one)`. -/
theorem variogramMSE_closedForm [DecidableEq ι] (hγ : IsCondNegDef γ)
    (heven : ∀ h, γ (-h) = γ h) :
    let Γ : Matrix ι ι ℝ := Matrix.of fun i j ↦ γ (x i - x j)
    let g : ι → ℝ := fun i ↦ γ (x₀ - x i)
    let one : ι → ℝ := fun _ ↦ 1
    let μ := (one ⬝ᵥ (Γ⁻¹ *ᵥ g) - 1) / (one ⬝ᵥ (Γ⁻¹ *ᵥ one))
    IsUnit Γ.det → one ⬝ᵥ (Γ⁻¹ *ᵥ one) ≠ 0 →
      ∑ i, (Γ⁻¹ *ᵥ (g - μ • one)) i = 1 ∧
      IsMinOn (variogramMSE γ x x₀) {l | ∑ i, l i = 1} (Γ⁻¹ *ᵥ (g - μ • one)) ∧
      variogramMSE γ x x₀ (Γ⁻¹ *ᵥ (g - μ • one)) =
        g ⬝ᵥ (Γ⁻¹ *ᵥ g) - (one ⬝ᵥ (Γ⁻¹ *ᵥ g) - 1) ^ 2 / (one ⬝ᵥ (Γ⁻¹ *ᵥ one)) := by
  intro Γ g one μ hdet hne
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hne (by simp [dotProduct])
  have hsum (v : ι → ℝ) : ∑ i, v i = one ⬝ᵥ v := by simp [dotProduct, one]
  have hΓ : Γ *ᵥ (Γ⁻¹ *ᵥ (g - μ • one)) = g - μ • one := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hlam : ∑ i, (Γ⁻¹ *ᵥ (g - μ • one)) i = 1 := by
    rw [hsum, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    simp only [μ]
    field_simp
    ring
  have hsys : ∀ i, ∑ j, (Γ⁻¹ *ᵥ (g - μ • one)) j * γ (x i - x j) + μ = γ (x₀ - x i) := by
    intro i
    have h : ∑ j, γ (x i - x j) * (Γ⁻¹ *ᵥ (g - μ • one)) j = γ (x₀ - x i) - μ := by
      simpa [mulVec, dotProduct, Γ, g, one] using congrFun hΓ i
    have hc : ∑ j, (Γ⁻¹ *ᵥ (g - μ • one)) j * γ (x i - x j) =
        ∑ j, γ (x i - x j) * (Γ⁻¹ *ᵥ (g - μ • one)) j := sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  have hsymm : (Γ⁻¹)ᵀ = Γ⁻¹ := by rw [transpose_nonsing_inv, transpose_of_sub x heven]
  refine ⟨hlam, ((isMinOn_variogramMSE_iff x x₀ hγ heven).2 _ hlam).1.2 ⟨μ, hsys⟩, ?_⟩
  rw [variogramMSE_eq_sum_add x x₀ hlam hsys]
  have hdot : ∑ i, (Γ⁻¹ *ᵥ (g - μ • one)) i * γ (x₀ - x i) =
      g ⬝ᵥ (Γ⁻¹ *ᵥ g) - μ * (one ⬝ᵥ (Γ⁻¹ *ᵥ g)) := by
    change (Γ⁻¹ *ᵥ (g - μ • one)) ⬝ᵥ g = _
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_comm,
      sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [hdot]
  simp only [μ]
  field_simp
  ring

end System

end TauCeti
