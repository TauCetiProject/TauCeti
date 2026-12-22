/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.GaussNorm
import TauCeti.RingTheory.MvPowerSeries.NormCoeff
import TauCeti.RingTheory.PowerSeries.Binomial.Basic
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
* `PowerSeries.norm_coeff_prod_le_one`: finite products preserve integrality of coefficients.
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

/-- A finite product of one-variable series with integral coefficients (norm at most one) has
integral coefficients, provided `‖1‖ ≤ 1` for the empty product. -/
theorem norm_coeff_prod_le_one (h₁ : ‖(1 : R)‖ ≤ 1) {ι : Type*} (S : Finset ι)
    {f : ι → R⟦X⟧} (hf : ∀ i ∈ S, ∀ n, ‖coeff n (f i)‖ ≤ 1) (n : ℕ) :
    ‖coeff n (∏ i ∈ S, f i)‖ ≤ 1 := by
  have hone (t : Unit →₀ ℕ) : ‖MvPowerSeries.coeff t (1 : R⟦X⟧)‖ ≤ 1 := by
    rw [← coeff_def rfl, coeff_one]
    split_ifs <;> simp [h₁]
  simpa only [pow_one, one_mul, coeff_coeToMvPowerSeries] using
    MvPowerSeries.norm_coeff_mul_prod_pow_le_one (1 : R⟦X⟧) (S := S) (f := f) (fun _ ↦ 1)
      hone (fun i hi t ↦ by
        rw [← coeff_def rfl]
        exact hf i hi (t ())) (Finsupp.single () n)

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
  -- the power bound of `MvPowerSeries.GaussNorm` at radius one, for the truncation
  refine ((norm_coeff_single_mul_prod_one _ n).symm.trans_le ?_).trans_eq (one_pow m)
  exact MvPowerSeries.norm_coeff_pow_mul_prod_le (c := fun _ : Unit ↦ 1) (fun _ ↦ zero_le_one)
    (norm_coeff_mul_prod_le_of_le ht) m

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
