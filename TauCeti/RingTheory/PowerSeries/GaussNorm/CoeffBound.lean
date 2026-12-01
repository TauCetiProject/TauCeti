/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.GaussNorm
import TauCeti.RingTheory.PowerSeries.Binomial
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Coefficient bounds in one variable and integral roots

The weighted bounds of `TauCeti/RingTheory/MvPowerSeries/GaussNorm.lean`, read at radius one for
power series in one variable and in the degrees at most `n`, and an application: over an
ultrametric normed field, a series `f` with `‖f(0)‖ = 1` whose power `f ^ m` is integral (its
coefficients have norm at most `1`) is itself integral, provided `‖m‖ = 1`. The coefficient of
degree `n` of `f ^ m` is `m f(0) ^ (m - 1)` times that of `f`, plus the coefficient of the power of
the truncation of `f` below `n` (`PowerSeries.coeff_pow_eq_coeff_trunc_pow_add`).

## Main results

* `PowerSeries.norm_coeff_single_mul_prod_one`: the weighted coefficient norm at radius one, at
  the index `Finsupp.single () n`, is `‖coeff n g‖`.
* `PowerSeries.norm_coeff_mul_prod_le_of_le`: a bound in degrees at most `n` as a weighted bound
  at radius one.
* `PowerSeries.norm_coeff_mul_le_of_le` and `PowerSeries.norm_coeff_pow_le_of_le`: product and
  power bounds from bounds on the inputs through degree `n`.
* `PowerSeries.norm_coeff_pow_add_two_le_of_X_sq_dvd`: if `X²` divides the input, powers of
  exponent at least two only need coefficient bounds through degree `n - 2`.
* `PowerSeries.norm_coeff_subst_le_of_le`: the ultrametric substitution bound in degrees at
  most `n`.
* `PowerSeries.norm_coeff_le_one_of_norm_coeff_pow_le_one`: integral roots of integral series.
* `PowerSeries.exists_eq_subst_of_pow_eq_subst`: over a `ℚ`-algebra, if `f ^ m = F(T)` with `F`
  integral, then `f = f₀(T)` with `f₀ = F ^ (1 / m)` integral.

## References

* The root lemma is the coefficientwise core of `New.IsSeriesGenerator.expSubst_mem_of_pow_mem`
  in the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file `Lib/General/Algebra/SeriesBounds.lean`.
-/

public section

namespace PowerSeries

section OneVariable

variable {R : Type*} [SeminormedCommRing R]

/-- The weighted coefficient norm at radius one of a series in one variable, at the index
`Finsupp.single () n`, is the norm of its coefficient of degree `n`. -/
theorem norm_coeff_single_mul_prod_one (g : R⟦X⟧) (n : ℕ) :
    ‖MvPowerSeries.coeff (Finsupp.single () n) g‖ *
      (Finsupp.single () n).prod (fun _ e ↦ (1 : ℝ) ^ e) = ‖coeff n g‖ := by
  simp [Finsupp.prod]

/-- A coefficient bound in degrees at most `n` of a series in one variable, read as the weighted
bound at radius one of `PowerSeries.norm_coeff_subst_mul_prod_le` below the index `n`. -/
theorem norm_coeff_mul_prod_le_of_le {g : R⟦X⟧} {n : ℕ} {r : ℝ}
    (hg : ∀ k ≤ n, ‖coeff k g‖ ≤ r) :
    ∀ m ≤ Finsupp.single () n,
      ‖MvPowerSeries.coeff m g‖ * m.prod (fun _ e ↦ (1 : ℝ) ^ e) ≤ r := by
  intro m hm
  rw [Finsupp.unique_single m, norm_coeff_single_mul_prod_one]
  exact hg _ (by simpa using hm ())

variable [IsUltrametricDist R]

/-- The norm of the degree `n` coefficient of a product is bounded by the product of the
coefficient bounds on the factors through degree `n`. -/
theorem norm_coeff_mul_le_of_le (f : R⟦X⟧) {g : R⟦X⟧} {n : ℕ} {r s : ℝ}
    (hf : ∀ j ≤ n, ‖coeff j f‖ ≤ r) (hg : ∀ j ≤ n, ‖coeff j g‖ ≤ s) :
    ‖coeff n (f * g)‖ ≤ r * s :=
  (norm_coeff_single_mul_prod_one _ n).symm.trans_le <|
    MvPowerSeries.norm_coeff_mul_mul_prod_le (c := fun _ : Unit ↦ 1) (fun _ ↦ zero_le_one)
      (norm_coeff_mul_prod_le_of_le hf) (norm_coeff_mul_prod_le_of_le hg)

/-- A bound of `ρ` through degree `n` gives a bound of `ρ ^ k` in degree `n` of the `k`-th power. -/
theorem norm_coeff_pow_le_of_le [NormOneClass R] (f : R⟦X⟧) {n : ℕ} {ρ : ℝ}
    (hf : ∀ j ≤ n, ‖coeff j f‖ ≤ ρ) (k : ℕ) : ‖coeff n (f ^ k)‖ ≤ ρ ^ k :=
  (norm_coeff_single_mul_prod_one _ n).symm.trans_le <|
    MvPowerSeries.norm_coeff_pow_mul_prod_le (c := fun _ : Unit ↦ 1) (fun _ ↦ zero_le_one)
      (norm_coeff_mul_prod_le_of_le hf) k

/-- When `X²` divides `f`, the coefficient of degree `n` in a power with exponent at least two
obeys the power bound using only bounds on coefficients of `f` at degrees `j` with `j + 2 ≤ n`. -/
theorem norm_coeff_pow_add_two_le_of_X_sq_dvd (f : R⟦X⟧) (hX : (X ^ 2 : R⟦X⟧) ∣ f)
    {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hf : ∀ j, j + 2 ≤ n → ‖coeff j f‖ ≤ ρ) (k : ℕ) :
    ‖coeff n (f ^ (k + 2))‖ ≤ ρ ^ (k + 2) := by
  obtain ⟨g, hg⟩ := hX
  have hfactor : f ^ (k + 2) = X ^ 4 * (f ^ k * g ^ 2) := by
    calc
      f ^ (k + 2) = f ^ k * f ^ 2 := pow_add _ _ _
      _ = f ^ k * ((X ^ 2 * g) ^ 2) := by rw [← hg]
      _ = X ^ 4 * (f ^ k * g ^ 2) := by rw [mul_pow, ← pow_mul]; ring
  rw [hfactor, coeff_X_pow_mul']
  split_ifs with hn
  · have hg' (j : ℕ) (hj : j ≤ n - 4) : ‖coeff j g‖ ≤ ρ := by
      rw [← coeff_X_pow_mul g 2 j, ← hg]
      exact hf _ (by omega)
    have hpow (u : R⟦X⟧) {m : ℕ} (hu : ∀ j ≤ m, ‖coeff j u‖ ≤ ρ) (l : ℕ) :
        ‖coeff m (u ^ (l + 1))‖ ≤ ρ ^ (l + 1) :=
      (norm_coeff_single_mul_prod_one _ m).symm.trans_le <|
        MvPowerSeries.norm_coeff_pow_succ_mul_prod_le (c := fun _ : Unit ↦ 1)
          (fun _ ↦ zero_le_one) (norm_coeff_mul_prod_le_of_le hu) l
    cases k with
    | zero => simpa using hpow g hg' 1
    | succ k =>
      rw [pow_add ρ (k + 1) 2]
      exact (f ^ (k + 1)).norm_coeff_mul_le_of_le
        (fun j hj ↦ hpow f (fun i hi ↦ hf i (by omega)) k)
        (fun j hj ↦ hpow g (fun i hi ↦ hg' i (hi.trans hj)) 1)
  · simpa using pow_nonneg hρ (k + 2)

/-- The ultrametric substitution bound in one variable: if `g` has no constant term,
`‖coeff k g‖ ≤ ρ` for `k ≤ n` and `‖coeff j f‖ ρ ^ j ≤ s` for all `j`, then
`‖coeff n (f (g))‖ ≤ s`. -/
theorem norm_coeff_subst_le_of_le {g : R⟦X⟧} (hg : constantCoeff g = 0) {n : ℕ} {ρ s : ℝ}
    (hgn : ∀ k ≤ n, ‖coeff k g‖ ≤ ρ) {f : R⟦X⟧} (hf : ∀ j, ‖coeff j f‖ * ρ ^ j ≤ s) :
    ‖coeff n (f.subst g)‖ ≤ s :=
  (norm_coeff_single_mul_prod_one _ n).symm.trans_le <| norm_coeff_subst_mul_prod_le
    (c := fun _ : Unit ↦ 1) (fun _ ↦ zero_le_one) (HasSubst.of_constantCoeff_zero' hg)
    (norm_coeff_mul_prod_le_of_le hgn) hf

end OneVariable

/-- **Integral roots, coefficientwise.** Over an ultrametric normed field, let `f` have constant
coefficient of norm one and let `‖m‖ = 1`. If `f ^ m` is integral in the degrees at most `n`, then
the coefficient of `f` of degree `n` is integral. -/
theorem norm_coeff_le_one_of_norm_coeff_pow_le_one {K : Type*} [NormedField K]
    [IsUltrametricDist K] {f : K⟦X⟧} (hf : ‖constantCoeff f‖ = 1)
    {m : ℕ} (hm : ‖(m : K)‖ = 1) {n : ℕ} (h : ∀ k ≤ n, ‖coeff k (f ^ m)‖ ≤ 1) :
    ‖coeff n f‖ ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hf]
  have ht : ∀ k ≤ n, ‖coeff k ((trunc n f : Polynomial K) : K⟦X⟧)‖ ≤ 1 := fun k _ ↦ by
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hkn
    · exact ih k hkn fun i hi ↦ h i (hi.trans hkn.le)
    · simp
  have hcoeff : ‖(m : K) * constantCoeff f ^ (m - 1) * coeff n f‖ = ‖coeff n f‖ := by
    simp [hm, hf]
  rw [← hcoeff, eq_sub_of_add_eq' (coeff_pow_eq_coeff_trunc_pow_add f hn m).symm]
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h n le_rfl) ?_)
  rw [norm_neg]
  simpa only [one_pow] using norm_coeff_pow_le_of_le _ ht m

/-- **Integral roots in `T`.** Over an ultrametric normed field which is a `ℚ`-algebra, let `T`
have no constant term, `f` constant coefficient one and `‖m‖ = 1`. If `f ^ m = F(T)` with `F`
integral, then `f = f₀(T)` for an integral `f₀`, namely the formal binomial power
`f₀ = F ^ (1 / m)` (`PowerSeries.binomialPow`). -/
theorem exists_eq_subst_of_pow_eq_subst {K : Type*} [NormedField K] [IsUltrametricDist K]
    [Algebra ℚ K] {T : K⟦X⟧} (hT0 : constantCoeff T = 0) {f : K⟦X⟧} (hf : constantCoeff f = 1)
    {m : ℕ} (hm : ‖(m : K)‖ = 1) {F : K⟦X⟧} (hF : ∀ k, ‖coeff k F‖ ≤ 1)
    (h : f ^ m = F.subst T) :
    ∃ f₀ : K⟦X⟧, (∀ k, ‖coeff k f₀‖ ≤ 1) ∧ f = f₀.subst T := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun hm0 ↦ by simp [hm0] at hm
  have hmr : m • (m : ℚ)⁻¹ = 1 := by rw [nsmul_eq_mul, mul_inv_cancel₀ hm0]
  have hF1 : constantCoeff F = 1 := by
    simpa [hf, constantCoeff_subst_of_constantCoeff_zero' hT0] using (congrArg constantCoeff h).symm
  refine ⟨F.binomialPow (m : ℚ)⁻¹, fun k ↦ norm_coeff_le_one_of_norm_coeff_pow_le_one
    (by simp [constantCoeff_binomialPow hF1]) hm fun j _ ↦ ?_, ?_⟩
  · -- `(F ^ (1 / m)) ^ m = F`
    rw [pow_binomialPow hF1, hmr, binomialPow_one hF1]
    exact hF j
  · -- `(F ^ (1 / m)) (T) = (F (T)) ^ (1 / m) = (f ^ m) ^ (1 / m) = f`
    rw [subst_binomialPow hF1 (.of_constantCoeff_zero' hT0), ← h, binomialPow_pow hf, hmr,
      binomialPow_one hf]

end PowerSeries
