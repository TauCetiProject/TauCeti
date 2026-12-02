/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.PowerSeries.Cubic.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.SubringCoeff
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The unit coefficient of the translated cubic coordinate

For the invariant-differential parametrisation of `y² + axy = x³ + x`, integrality
of the `y`-coordinate through degree `p` forces the degree `p - 1` coefficient of `x`
to be a unit at residue characteristic `p > 2`. This is the coefficient that detects
whether the leading term of the inert-prime theta exponent is a unit. The second derivative
of each power of `x` yields a three-term recurrence after reduction. Its last term, the
leading coefficient of `x^((p - 1) / 2)`, is `1`, so the recurrence cannot start at zero.

This is the coefficient argument of `New.CMLattice.norm_coeff_taylorVia_translatedX_eq_one`
in `New/Derivatives/FormalGroup/FrobeniusCongruence` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`.
-/

public section

open PowerSeries

namespace TauCeti

private theorem derivative_derivative_pow_succ_of_cubic_series {S : Type*} [CommRing S]
    {a : S} {x y : S⟦X⟧} (hx : constantCoeff x = 0) (hy : constantCoeff y = 0)
    (hc : y ^ 2 + C a * x * y = x ^ 3 + x)
    (hd : derivative y = 1 + 3 * x ^ 2 - C a * y) (n : ℕ) :
    derivative (derivative (x ^ (n + 1))) =
      C (((n : S) + 1) * (4 * n + 6)) * x ^ (n + 2) +
      C (((n : S) + 1) ^ 2 * a ^ 2) * x ^ (n + 1) +
      C (((n : S) + 1) * (4 * n + 2)) * x ^ n := by
  have hdx := derivative_eq_of_cubic_series hx hy hc hd
  have hddx : derivative (derivative x) = 2 + 6 * x ^ 2 + C a ^ 2 * x := by
    have htwo : derivative (2 : S⟦X⟧) = 0 := by
      simpa only [map_ofNat] using (derivative_C (r := (2 : S)))
    rw [hdx]
    simp only [map_add, Derivation.leibniz, htwo, derivative_C, smul_eq_mul,
      mul_zero, add_zero, hd, hdx]
    ring
  have hsq : derivative x ^ 2 = 4 * x ^ 3 + C a ^ 2 * x ^ 2 + 4 * x := by
    rw [hdx]
    linear_combination 4 * hc
  have hD (k : ℕ) : derivative (x ^ (k + 1)) = C ((k : S) + 1) * x ^ k * derivative x := by
    simp [Derivation.leibniz_pow, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  cases n with
  | zero =>
    simpa only [Nat.cast_zero, zero_add, mul_zero, one_mul, one_pow, map_ofNat,
      pow_one, pow_zero, mul_one, add_comm, add_left_comm, add_assoc, map_mul, map_pow] using hddx
  | succ k =>
    rw [hD, Derivation.leibniz, Derivation.leibniz, derivative_C, hD]
    simp only [smul_eq_mul, map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one,
      Nat.cast_succ, hddx, pow_succ' x (k + 2), pow_succ' x (k + 1)]
    linear_combination ((k : S⟦X⟧) + 1 + 1) * ((k : S⟦X⟧) + 1) * x ^ k * hsq

-- A zero in degree `p - 1` of `x` would propagate to the leading term of `x^m`.
private theorem cubic_recurrence_ne_zero {K : Type*} [Field K] {p m : ℕ} [CharP K p]
    (hp : 2 < p) (hm : p = 2 * m + 1) {b : ℕ → K} {a : K}
    (hb₀ : b 0 = 0) (hbₘ : b m = 1)
    (hrec : ∀ n : ℕ, 0 = ((n : K) + 1) * (4 * n + 6) * b (n + 2) +
      ((n : K) + 1) ^ 2 * a ^ 2 * b (n + 1) + ((n : K) + 1) * (4 * n + 2) * b n) :
    b 1 ≠ 0 := by
  intro hb
  have hu (i : ℕ) (hi : 0 < i) (hi' : i < p) : (i : K) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hi hi'
  have hz (n : ℕ) (hn : n < m) : b n = 0 ∧ b (n + 1) = 0 := by
    induction n with
    | zero => exact ⟨hb₀, hb⟩
    | succ k ih =>
      obtain ⟨hk, hk'⟩ := ih (by omega)
      have hn₁ : ((k : K) + 1) ≠ 0 := by
        simpa only [Nat.cast_succ] using hu (k + 1) (by omega) (by omega)
      have hn₂ : (4 * (k : K) + 6) ≠ 0 := by
        convert mul_ne_zero (hu 2 (by decide) hp) (hu (2 * k + 3) (by omega) (by omega)) using 1
        push_cast
        ring
      have hh := hrec k
      rw [hk, hk', mul_zero, mul_zero, add_zero, add_zero] at hh
      exact ⟨hk', (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero hn₁ hn₂)⟩
  exact one_ne_zero (hbₘ.symm.trans (by simpa only [show m - 1 + 1 = m by omega] using
    (hz (m - 1) (by omega)).2))

private theorem isUnit_coeff_sub_one_of_cubic_jet {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] {p : ℕ} [CharP (IsLocalRing.ResidueField R) p] (hp : 2 < p)
    {f : R →+* S} (hf : Function.Injective f) {a : R} {x₀ : R⟦X⟧} {x y : S⟦X⟧}
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0)
    (hc : y ^ 2 + C (f a) * x * y = x ^ 3 + x)
    (hd : derivative y = 1 + 3 * x ^ 2 - C (f a) * y)
    (htrunc : (x₀.map f).trunc (p + 2) = x.trunc (p + 2)) : IsUnit (coeff (p - 1) x₀) := by
  classical
  let r := IsLocalRing.residue R
  have hp' := (CharP.char_is_prime_or_zero (IsLocalRing.ResidueField R) p).resolve_right (by omega)
  obtain ⟨m, hm⟩ := hp'.odd_of_ne_two (by omega)
  have hpow (d n : ℕ) (h : d < p + 2) : f (coeff d (x₀ ^ n)) = coeff d (x ^ n) := by
    rw [← coeff_map, map_pow, ← coeff_coe_trunc_of_lt h, ← trunc_trunc_pow, htrunc,
      trunc_trunc_pow, coeff_coe_trunc_of_lt h]
  have h1y : coeff 1 y = 1 := by
    have he := congrArg (coeff 0) hd
    rw [coeff_derivative] at he
    simpa [coeff_zero_eq_constantCoeff, hx, hy] using he
  have h0 : coeff 0 x₀ = 0 :=
    hf (by simpa [coeff_zero_eq_constantCoeff, hx] using hpow 0 1 (by omega))
  have h1 : coeff 1 x₀ = 0 :=
    hf (by simpa [coeff_one_eq_zero_of_cubic_series hx hy hc] using hpow 1 1 (by omega))
  have h2 : coeff 2 x₀ = 1 :=
    hf (by simpa [coeff_two_eq_of_cubic_series hx hy hc, h1y] using hpow 2 1 (by omega))
  let b (n : ℕ) := r (coeff (p - 1) (x₀ ^ n))
  have hb₀ : b 0 = 0 := by simp [b, coeff_one, show p - 1 ≠ 0 by omega]
  have hbₘ : b m = 1 := by
    have ho := nat_le_order x₀ 2 (fun k hk ↦ by interval_cases k <;> assumption)
    simp [b, show p - 1 = 2 * m by omega, coeff_pow_mul_of_le_order ho, h2]
  have hrec (n : ℕ) :
      0 = ((n : IsLocalRing.ResidueField R) + 1) * (4 * n + 6) * b (n + 2) +
        ((n : IsLocalRing.ResidueField R) + 1) ^ 2 * r a ^ 2 * b (n + 1) +
        ((n : IsLocalRing.ResidueField R) + 1) * (4 * n + 2) * b n := by
    have he := congrArg (coeff (p - 1))
      (derivative_derivative_pow_succ_of_cubic_series hx hy hc hd n)
    have he₀ : (p : R) * ((p : R) + 1) * coeff (p + 1) (x₀ ^ (n + 1)) =
        ((n : R) + 1) * (4 * n + 6) * coeff (p - 1) (x₀ ^ (n + 2)) +
        ((n : R) + 1) ^ 2 * a ^ 2 * coeff (p - 1) (x₀ ^ (n + 1)) +
        ((n : R) + 1) * (4 * n + 2) * coeff (p - 1) (x₀ ^ n) := by
      apply hf
      simp only [coeff_derivative, show p - 1 + 1 = p by omega, map_add, coeff_C_mul] at he
      simpa only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one,
        hpow (p + 1) _ (by omega), hpow (p - 1) _ (by omega), Nat.cast_succ,
        Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one, Nat.cast_zero, zero_add,
        sub_add_cancel, mul_assoc, mul_left_comm, mul_comm] using he
    simpa only [b, map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one,
      CharP.cast_eq_zero (IsLocalRing.ResidueField R) p, zero_mul] using congrArg r he₀
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  simpa only [b, pow_one] using cubic_recurrence_ne_zero hp hm hb₀ hbₘ hrec

/-- The degree `p - 1` coefficient of the `x`-coordinate of the normalized cubic is the
image of a unit of `R` if the `y`-coordinate is integral through degree `p`. The differential
equation normalizes the parameter at `(0, 0)` with respect to the invariant differential. -/
theorem _root_.RingHom.exists_unit_map_eq_coeff_sub_one_of_cubic_series {R S : Type*}
    [CommRing R] [IsLocalRing R] [CommRing S] {p : ℕ} [CharP (IsLocalRing.ResidueField R) p]
    (f : R →+* S) (hf : Function.Injective f) (hp : 2 < p) {a : R} {x y : S⟦X⟧}
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0)
    (hc : y ^ 2 + C (f a) * x * y = x ^ 3 + x)
    (hd : derivative y = 1 + 3 * x ^ 2 - C (f a) * y)
    (hint : ∀ n ≤ p, coeff n y ∈ f.range) : ∃ u : Rˣ, f u = coeff (p - 1) x := by
  classical
  obtain ⟨g, hg, hcurve, hsubst⟩ := f.exists_map_subst_eq_of_cubic_series a hx hy hc
  have hg₁ := coeff_one_eq_zero_of_cubic_series hg constantCoeff_X hcurve
  -- The expansion of `x` in `y` starts at degree two, so each degree gains one
  -- degree of integrality over the parameter series.
  have hmem (n : ℕ) : n < p + 2 → coeff n x ∈ f.range := by
    intro hn
    rw [← hsubst, coeff_subst_eq_sum_range _ hy]
    refine f.range.sum_mem fun k _ ↦ ?_
    rcases k with _ | _ | k
    · simp [coeff_map, coeff_zero_eq_constantCoeff, hg]
    · simp [coeff_map, hg₁]
    · rw [smul_eq_mul, coeff_map]
      exact f.range.mul_mem ⟨_, rfl⟩ (PowerSeries.coeff_pow_mem_of_two_le hy
        (fun j hj ↦ hint j (by omega)) (by omega))
  choose v hv using hmem
  let x₀ : R⟦X⟧ := mk fun n ↦ if hn : n < p + 2 then v n hn else 0
  have htrunc : (x₀.map f).trunc (p + 2) = x.trunc (p + 2) := by
    ext n
    by_cases hn : n < p + 2
    · simpa only [coeff_trunc, ite_eq_left hn, coeff_map, coeff_mk, x₀, dite_eq_left hn] using
        hv n hn
    · simp [coeff_trunc, hn]
  obtain ⟨u, hu⟩ := isUnit_coeff_sub_one_of_cubic_jet hp hf hx hy hc hd htrunc
  refine ⟨u, ?_⟩
  rw [hu]
  simpa only [x₀, coeff_mk, dite_eq_left (show p - 1 < p + 2 by omega)] using
    hv (p - 1) (by omega)

end TauCeti
