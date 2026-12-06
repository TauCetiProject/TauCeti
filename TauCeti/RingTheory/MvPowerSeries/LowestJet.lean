/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# The lowest jet of a power series under a separate-variable substitution

Let `F` be a multivariate power series of order at least `p`, and let `φ = a X + O(X²)` be a
one-variable power series without constant term. Substituting `φ(X_i)` for every variable `X_i`
multiplies the degree-`p` homogeneous component of `F` by `aᵖ`
(`MvPowerSeries.homogeneousComponent_subst_toMvPowerSeries`): the higher terms of `φ` only
contribute in degrees above `p`. So for a tangent coordinate `χ = X + O(X²)`, the lowest jet of
`F(χ(X_1), …, χ(X_d))` is that of `F`, and substitution preserves the order as soon as `φ'(0)` is
not a zero divisor and `R → S` is injective (`MvPowerSeries.order_subst_toMvPowerSeries`).
Multiplying by a series with constant coefficient `1` changes no coefficient in degrees up to the
order (`MvPowerSeries.coeff_mul_eq_coeff_mul_constantCoeff_of_le_order`).

This is the arithmetic input of the extrapolation step in the transcendence method of Calegari,
Dimitrov and Tang. There `F` is an auxiliary function with rational coefficients such that
`F(χ(t_1), …, χ(t_d))` has integer coefficients. Its lowest jet then has integer coefficients
(`MvPowerSeries.coeff_homogeneousComponent_mem_range_of_subst`). Take for `φ` the Taylor series
at `0` of an analytic map with `φ(0) = 0`, and for `u` that of a multiplier `∏ h(z_j)^D` with
`h(0) = 1`. Then some coefficient of total degree `β = ord F` of `u · F(φ(z_1), …, φ(z_d))` is
`φ'(0)^β` times a nonzero integer (`MvPowerSeries.exists_coeff_mul_subst_eq_pow_mul_intCast`), so
its absolute value is at least `|φ'(0)|^β`
(`MvPowerSeries.exists_pow_norm_le_norm_coeff_mul_subst`). These statements are about formal
power series; Cauchy's estimate bounds the same coefficient of the analytic function from
above.

## Main results

* `PowerSeries.homogeneousComponent_one_toMvPowerSeries`: the linear part of `φ(X_i)` is
  `φ'(0) X_i`.
* `MvPowerSeries.homogeneousComponent_subst_toMvPowerSeries`: the degree-`p` component of
  `F(φ(X_1), …)` is `φ'(0)ᵖ` times that of `F`, when `p ≤ ord F`.
* `MvPowerSeries.order_subst_toMvPowerSeries`: if `φ'(0)` is not a zero divisor and `R → S` is
  injective, substitution preserves the order.
* `MvPowerSeries.coeff_homogeneousComponent_mem_range_of_subst`: if `F(χ(X_1), …)` is integral for
  a tangent coordinate `χ`, so is the degree-`p` component of `F` for every `p ≤ ord F`.
* `MvPowerSeries.exists_coeff_mul_subst_eq_pow_mul_intCast` and
  `MvPowerSeries.exists_pow_norm_le_norm_coeff_mul_subst`: the lowest coefficient after
  substituting `φ(X_i)` and multiplying by `u` with `constantCoeff u = 1`.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), §2.2, (2.2.1)–(2.2.3).
-/

public section

namespace PowerSeries

variable {σ R : Type*} [CommSemiring R]

/-- The linear part of a one-variable power series placed in the variable `i` is its linear
coefficient times `X i`. -/
theorem homogeneousComponent_one_toMvPowerSeries (φ : R⟦X⟧) (i : σ) :
    MvPowerSeries.homogeneousComponent 1 (φ.toMvPowerSeries i) =
      MvPowerSeries.C (coeff 1 φ) * MvPowerSeries.X i := by
  classical
  ext d
  rw [MvPowerSeries.coeff_homogeneousComponent, coeff_toMvPowerSeries,
    MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
  by_cases h : d = Finsupp.single i 1
  · subst h
    simp
  · rw [ite_eq_right h, mul_zero]
    split_ifs with hdeg hd
    · rw [hd, Finsupp.degree_single] at hdeg
      exact absurd (hd.trans (by rw [hdeg])) h
    all_goals rfl

end PowerSeries

namespace MvPowerSeries

variable {σ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- **The lowest jet under a separate-variable substitution.** If `F` has order at least `p` and
`φ` has no constant term, the degree-`p` component of `F(φ(X_1), φ(X_2), …)` is `φ'(0)ᵖ` times the
degree-`p` component of `F`. -/
theorem homogeneousComponent_subst_toMvPowerSeries {F : MvPowerSeries σ R} {p : ℕ}
    (hp : p ≤ F.order) {φ : PowerSeries S} (hφ : PowerSeries.constantCoeff φ = 0) :
    homogeneousComponent p (F.subst fun i ↦ φ.toMvPowerSeries i) =
      PowerSeries.coeff 1 φ ^ p • (homogeneousComponent p F).map (algebraMap R S) := by
  have ha : HasSubst fun i ↦ φ.toMvPowerSeries (σ := σ) i := HasSubst.toMvPowerSeries hφ
  have ha₀ (i : σ) : constantCoeff (φ.toMvPowerSeries i) = 0 := by simpa using hφ
  have hlin : (fun i ↦ homogeneousComponent 1 (φ.toMvPowerSeries (σ := σ) i)) =
      Function.const σ (PowerSeries.coeff 1 φ) • X := by
    ext1 i
    simp only [PowerSeries.homogeneousComponent_one_toMvPowerSeries, Pi.smul_apply',
      Function.const_apply, smul_eq_C_mul]
  rw [homogeneousComponent_subst_of_le_order hp ha ha₀, hlin, ← substAlgHom_apply
    (HasSubst.smul_X _), substAlgHom_apply_eq_subst_map, ← rescale_eq_subst]
  refine rescale_homogeneous_eq_smul fun d hd ↦ ?_
  by_contra hne
  have h0 : coeff d ((homogeneousComponent p F).map (algebraMap R S)) = 0 := by
    rw [coeff_map, coeff_homogeneousComponent, ite_eq_right hne, map_zero]
  exact hd h0

/-- Up to the order of `F`, the coefficients of `F(φ(X_1), φ(X_2), …)` are those of `F`, multiplied
by `φ'(0)` to the power of the total degree. -/
theorem coeff_subst_toMvPowerSeries_of_le_order {F : MvPowerSeries σ R} {d : σ →₀ ℕ}
    (hd : (d.degree : ℕ∞) ≤ F.order) {φ : PowerSeries S} (hφ : PowerSeries.constantCoeff φ = 0) :
    coeff d (F.subst fun i ↦ φ.toMvPowerSeries i) =
      PowerSeries.coeff 1 φ ^ d.degree * algebraMap R S (coeff d F) := by
  have h := congrArg (coeff d) (homogeneousComponent_subst_toMvPowerSeries hd hφ)
  rwa [coeff_homogeneousComponent, ite_eq_left rfl, coeff_smul, coeff_map,
    coeff_homogeneousComponent, ite_eq_left rfl] at h

/-- For a tangent coordinate `χ = X + O(X²)`, the components of `F(χ(X_1), χ(X_2), …)` up to the
order of `F` are those of `F`. -/
theorem homogeneousComponent_subst_toMvPowerSeries_of_coeff_one_eq_one
    {F : MvPowerSeries σ R} {p : ℕ} (hp : p ≤ F.order) {χ : PowerSeries R}
    (hχ₀ : PowerSeries.constantCoeff χ = 0) (hχ₁ : PowerSeries.coeff 1 χ = 1) :
    homogeneousComponent p (F.subst fun i ↦ χ.toMvPowerSeries i) = homogeneousComponent p F := by
  rw [homogeneousComponent_subst_toMvPowerSeries hp hχ₀, hχ₁, one_pow, one_smul,
    Algebra.algebraMap_self, map_id, RingHom.id_apply]

/-- If `algebraMap R S` is injective and the linear coefficient of `φ` is not a zero divisor,
substituting `φ(X_i)` for every variable `X_i` preserves the order. -/
theorem order_subst_toMvPowerSeries [FaithfulSMul R S] (F : MvPowerSeries σ R)
    {φ : PowerSeries S} (hφ₀ : PowerSeries.constantCoeff φ = 0)
    (hφ₁ : PowerSeries.coeff 1 φ ∈ nonZeroDivisors S) :
    (F.subst fun i ↦ φ.toMvPowerSeries i).order = F.order := by
  have ha₀ (i : σ) : constantCoeff (φ.toMvPowerSeries i) = 0 := by simpa using hφ₀
  refine le_antisymm ?_ (order_le_order_subst (HasSubst.toMvPowerSeries hφ₀) ha₀ F)
  rcases eq_or_ne F 0 with rfl | hF
  · simp
  obtain ⟨d, hd, hdeg⟩ := exists_coeff_ne_zero_and_order (ne_zero_iff_order_finite.mp hF)
  rw [← hdeg]
  refine order_le fun h ↦ hd ?_
  rwa [coeff_subst_toMvPowerSeries_of_le_order hdeg.le hφ₀,
    mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hφ₁ _),
    map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R S)] at h

/-- **Integrality of the lowest jet.** If `χ = X + O(X²)` and `F(χ(X_1), χ(X_2), …)` has all its
coefficients in the image of `A`, then so has the degree-`p` component of `F`, for every `p` up to
the order of `F`. -/
theorem coeff_homogeneousComponent_mem_range_of_subst {A : Type*} [CommRing A] [Algebra A R]
    {F : MvPowerSeries σ R} {p : ℕ} (hp : p ≤ F.order) {χ : PowerSeries R}
    (hχ₀ : PowerSeries.constantCoeff χ = 0) (hχ₁ : PowerSeries.coeff 1 χ = 1)
    (hF : ∀ d, coeff d (F.subst fun i ↦ χ.toMvPowerSeries i) ∈ (algebraMap A R).range)
    (d : σ →₀ ℕ) : coeff d (homogeneousComponent p F) ∈ (algebraMap A R).range := by
  rw [← homogeneousComponent_subst_toMvPowerSeries_of_coeff_one_eq_one hp hχ₀ hχ₁,
    coeff_homogeneousComponent]
  split_ifs
  exacts [hF d, zero_mem _]

/-- **The lowest coefficient after substitution and a normalized multiplier.** Let `F ≠ 0` be a
power series such that `F(χ(X_1), χ(X_2), …)` has integer coefficients for a tangent coordinate
`χ = X + O(X²)`. Substitute a series `φ` without constant term for every variable and multiply
by a series `u` with constant coefficient `1`. Then some coefficient of total degree
`β = ord F` is `φ'(0)^β` times a nonzero integer. -/
theorem exists_coeff_mul_subst_eq_pow_mul_intCast {F : MvPowerSeries σ R} (hF : F ≠ 0)
    {χ : PowerSeries R} (hχ₀ : PowerSeries.constantCoeff χ = 0) (hχ₁ : PowerSeries.coeff 1 χ = 1)
    (hFχ : ∀ d, coeff d (F.subst fun i ↦ χ.toMvPowerSeries i) ∈ (algebraMap ℤ R).range)
    {φ : PowerSeries S} (hφ : PowerSeries.constantCoeff φ = 0) {u : MvPowerSeries σ S}
    (hu : constantCoeff u = 1) :
    ∃ d : σ →₀ ℕ, ∃ n : ℤ, n ≠ 0 ∧ (d.degree : ℕ∞) = F.order ∧
      coeff d (u * F.subst fun i ↦ φ.toMvPowerSeries i) = PowerSeries.coeff 1 φ ^ d.degree * n := by
  obtain ⟨d, hd, hp⟩ := exists_coeff_ne_zero_and_order (ne_zero_iff_order_finite.mp hF)
  -- the coefficient of `F` at `d` is integral, because it lies in the lowest jet of `F`
  obtain ⟨n, hn⟩ := coeff_homogeneousComponent_mem_range_of_subst hp.le hχ₀ hχ₁ hFχ d
  rw [coeff_homogeneousComponent, ite_eq_left rfl] at hn
  refine ⟨d, n, fun h ↦ hd (by rw [← hn, h, map_zero]), hp, ?_⟩
  -- below the order of `F(φ(X_1), …)`, multiplying by `u` changes nothing
  have hG : (d.degree : ℕ∞) ≤ (F.subst fun i ↦ φ.toMvPowerSeries i).order :=
    hp.le.trans (order_le_order_subst (HasSubst.toMvPowerSeries hφ)
      (fun i ↦ by simpa using hφ) F)
  rw [mul_comm, coeff_mul_eq_coeff_mul_constantCoeff_of_le_order hG u le_rfl, hu, mul_one,
    coeff_subst_toMvPowerSeries_of_le_order hp.le hφ, ← hn, eq_intCast, map_intCast]

/-- **Lower bound for the lowest coefficient.** Under the hypotheses of
`MvPowerSeries.exists_coeff_mul_subst_eq_pow_mul_intCast`, over a normed field in which every
integer `n` has norm `|n|` (`NormSMulClass ℤ K`, as for `ℝ` and `ℂ`), some coefficient of total
degree `β = ord F` of `u · F(φ(X_1), φ(X_2), …)` has norm at least `‖φ'(0)‖^β`. -/
theorem exists_pow_norm_le_norm_coeff_mul_subst {K : Type*} [NormedField K] [NormSMulClass ℤ K]
    [Algebra R K]
    {F : MvPowerSeries σ R} (hF : F ≠ 0) {χ : PowerSeries R}
    (hχ₀ : PowerSeries.constantCoeff χ = 0) (hχ₁ : PowerSeries.coeff 1 χ = 1)
    (hFχ : ∀ d, coeff d (F.subst fun i ↦ χ.toMvPowerSeries i) ∈ (algebraMap ℤ R).range)
    {φ : PowerSeries K} (hφ : PowerSeries.constantCoeff φ = 0) {u : MvPowerSeries σ K}
    (hu : constantCoeff u = 1) :
    ∃ d : σ →₀ ℕ, (d.degree : ℕ∞) = F.order ∧
      ‖PowerSeries.coeff 1 φ‖ ^ d.degree ≤ ‖coeff d (u * F.subst fun i ↦ φ.toMvPowerSeries i)‖ := by
  obtain ⟨d, n, hn, hp, hcoeff⟩ := exists_coeff_mul_subst_eq_pow_mul_intCast hF hχ₀ hχ₁ hFχ hφ hu
  refine ⟨d, hp, ?_⟩
  rw [hcoeff, norm_mul, norm_pow, norm_intCast_eq_abs_mul_norm_one, norm_one, mul_one]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Int.one_le_abs hn)

end MvPowerSeries
