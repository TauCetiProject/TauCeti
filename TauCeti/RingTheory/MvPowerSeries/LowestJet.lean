/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.Order
public import TauCeti.RingTheory.PowerSeries.ScaledIntegral

/-!
# The lowest jet of a power series under a separate-variable substitution

Let `F` be a multivariate power series of order at least `p`, and let `φ = a X + O(X²)` be a
one-variable power series without constant term. Substituting `φ(X_i)` for every variable `X_i`
multiplies the degree-`p` homogeneous component of `F` by `aᵖ`
(`MvPowerSeries.homogeneousComponent_subst_toMvPowerSeries`, proved with the other general
substitution-order results in `TauCeti.RingTheory.MvPowerSeries.Order`): the higher terms of `φ`
only contribute in degrees above `p`. So for a tangent coordinate `χ = X + O(X²)`, the lowest jet of
`F(χ(X_1), …, χ(X_d))` is that of `F`, and substitution preserves the order as soon as `φ'(0)` is
not a zero divisor and `R → S` is injective (`MvPowerSeries.order_subst_toMvPowerSeries`).
Multiplying by a series with constant coefficient `1` changes no coefficient in degrees up to the
order (`MvPowerSeries.coeff_mul_eq_coeff_mul_constantCoeff_of_le_order`).

This is the arithmetic input of the extrapolation step in the transcendence method of Calegari,
Dimitrov and Tang. There `F` is an auxiliary function with rational coefficients such that
`F(χ(t_1), …, χ(t_d))` has integer coefficients; this holds for every integer combination of
separate-variable products of series whose composites with `χ` are integral
(`MvPowerSeries.coeff_subst_sum_zsmul_prod_mem_range`). Its lowest jet then has integer
coefficients (`MvPowerSeries.coeff_homogeneousComponent_mem_range_of_subst`). Take for `φ` the
Taylor series at `0` of an analytic map with `φ(0) = 0`, and for `u` that of a multiplier
`∏ h(z_j)^D` with `h(0) = 1`. Then some coefficient of total degree `β = ord F` of
`u · F(φ(z_1), …, φ(z_d))` is `φ'(0)^β` times a nonzero integer
(`MvPowerSeries.exists_coeff_mul_subst_eq_pow_mul_intCast`), so its absolute value is at least
`|φ'(0)|^β` (`MvPowerSeries.exists_pow_norm_le_norm_coeff_mul_subst`). These statements are about
formal power series; Cauchy's estimate bounds the same coefficient of the analytic function from
above.

## Main results

* `MvPowerSeries.coeff_subst_sum_zsmul_prod_mem_range`: integer combinations of separate-variable
  products of series with `A`-integral composites have `A`-integral pullbacks along
  `χ(X_1), χ(X_2), …`.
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

namespace MvPowerSeries

variable {σ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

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

section IntegralPullback

open scoped PowerSeries

/-- An integer combination of separate-variable products of series `g j s` whose composites with
`χ` are `A`-integral has an `A`-integral pullback `F(χ(X_1), χ(X_2), …)`. -/
theorem coeff_subst_sum_zsmul_prod_mem_range {A J : Type*} [CommRing A] [Algebra A R]
    [Fintype σ] [Fintype J] {χ : R⟦X⟧} (hχ : PowerSeries.constantCoeff χ = 0)
    {g : J → σ → R⟦X⟧} (hg : ∀ j s, TauCeti.IntegralSeries A ((g j s).subst χ)) (a : J → ℤ)
    (e : σ →₀ ℕ) :
    coeff e ((∑ j, a j • ∏ s, (g j s).toMvPowerSeries s).subst
      fun s ↦ χ.toMvPowerSeries s) ∈ (algebraMap A R).range := by
  have hS : ((∑ j, a j • ∏ s, (g j s).toMvPowerSeries s).subst
      fun s ↦ χ.toMvPowerSeries s) ∈ (map (algebraMap A R)).range := by
    rw [← coe_substAlgHom (HasSubst.toMvPowerSeries hχ)]
    simp only [map_sum, map_zsmul, map_prod, coe_substAlgHom
      (HasSubst.toMvPowerSeries hχ), PowerSeries.subst_toMvPowerSeries_toMvPowerSeries hχ]
    refine sum_mem fun j _ ↦ zsmul_mem (prod_mem fun s _ ↦ ?_) _
    obtain ⟨h, hh⟩ := TauCeti.integralSeries_iff_mem_range_map.mp (hg j s)
    exact ⟨h.toMvPowerSeries s, by rw [PowerSeries.map_toMvPowerSeries, hh]⟩
  obtain ⟨G, hG⟩ := hS
  exact ⟨coeff e G, by rw [← hG, coeff_map]⟩

end IntegralPullback

end MvPowerSeries
