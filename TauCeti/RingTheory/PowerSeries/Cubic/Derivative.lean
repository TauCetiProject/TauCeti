/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.RingTheory.PowerSeries.NormCoeff

/-!
# The cubic differential equation and a unit Taylor coefficient

For the translated Weierstrass coordinate with initial term `X²`, the cubic equation
`(f′)² = 4f³ + af² + 4f` links the coefficients of successive powers of `f`. At a place
of odd residue characteristic `p`, this gives a unit coefficient in degree `p − 1`
when the coefficient of degree `p + 1` is integral. This is the nonvanishing
calculation used in the exponent of a supersingular CM theta expansion.

The recursion comes from `New.CMLattice.derivative_pow_mul_derivative_taylorVia_translatedX`
in `grh/src/New/Derivatives/FormalGroup/FrobeniusCongruence.lean` of lsernau/grh-lean
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`).
-/

public section

namespace PowerSeries

section Cubic

variable {R : Type*} [CommRing R] [IsDomain R] {f : R⟦X⟧} {a : R}

/-- The normalized cubic equation gives the second derivative after cancelling the nonzero
first derivative in characteristic different from two. -/
theorem derivative_derivative_eq_of_cubic (h₂ : (2 : R) ≠ 0) (hf' : d⁄dX f ≠ 0)
    (hf : (d⁄dX f) ^ 2 = C 4 * f ^ 3 + C a * f ^ 2 + C 4 * f) :
    d⁄dX (d⁄dX f) = C 6 * f ^ 2 + C a * f + C 2 := by
  have hC : C (2 : R) ≠ 0 := fun h ↦ h₂ (C_injective (h.trans (map_zero C).symm))
  apply mul_left_cancel₀ (mul_ne_zero hC hf')
  have hd := congrArg (derivative (R := R)) hf
  simp only [map_add, derivative_pow, Derivation.leibniz, derivative_C, smul_eq_mul,
    mul_zero, add_zero] at hd
  norm_num at hd
  simp only [map_ofNat] at hd ⊢
  linear_combination hd

omit [IsDomain R] in
/-- For a solution of the second-order Weierstrass equation and its cubic first integral,
the derivative of `f ^ n * f′` is a combination of three consecutive powers of `f`. -/
theorem derivative_pow_mul_derivative_eq_of_cubic
    (hf : (d⁄dX f) ^ 2 = C 4 * f ^ 3 + C a * f ^ 2 + C 4 * f)
    (hdd : d⁄dX (d⁄dX f) = C 6 * f ^ 2 + C a * f + C 2) (n : ℕ) :
    d⁄dX (f ^ n * d⁄dX f) = C (2 * (2 * (n : R) + 1)) * f ^ n +
      C ((n + 1) * a) * f ^ (n + 1) + C (2 * (2 * (n : R) + 3)) * f ^ (n + 2) := by
  cases n with
  | zero =>
    simp only [pow_zero, one_mul, hdd, Nat.cast_zero, zero_add, mul_zero, pow_one,
      mul_one]
    norm_num
    ring
  | succ n =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdd, derivative_pow, Nat.add_sub_cancel]
    have hterm : (d⁄dX f) * ((↑(n + 1) : R⟦X⟧) * f ^ n * d⁄dX f) =
        (↑(n + 1) : R⟦X⟧) * f ^ n * (d⁄dX f) ^ 2 := by ring
    rw [hterm, hf]
    simp only [Nat.cast_succ, map_add, map_mul, map_natCast, map_one, map_ofNat, pow_succ']
    ring

end Cubic

section Ultrametric

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem norm_coeff_le_one_of_cubic_aux {p : ℕ} (hp : p.Prime)
    (hpK : ‖(p : K)‖ < 1) {f : K⟦X⟧} {a : K} (ha : ‖a‖ ≤ 1)
    (h₀ : coeff 0 f = 0) (h₁ : coeff 1 f = 0)
    (hdd : d⁄dX (d⁄dX f) = C 6 * f ^ 2 + C a * f + C 2) :
    ∀ j < p, ‖coeff j f‖ ≤ 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rcases j with _ | _ | j
    · simp [h₀]
    · simp [h₁]
    have hunit (i : ℕ) (hi : 0 < i) (hip : i < p) : ‖(i : K)‖ = 1 :=
      IsUltrametricDist.norm_natCast_eq_one_of_coprime hpK
        (hp.coprime_iff_not_dvd.mpr fun h ↦ (Nat.le_of_dvd hi h).not_gt hip)
    have he := congrArg (coeff j) hdd
    simp only [coeff_derivative, map_add, coeff_C_mul] at he
    have he' := congrArg norm he
    rw [norm_mul, norm_mul, ← Nat.cast_succ, ← Nat.cast_succ,
      hunit (j + 2) (by omega) hj, hunit (j + 1) (by omega) (by omega), mul_one, mul_one] at he'
    rw [he']
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · simpa using norm_mul_le_of_le (IsUltrametricDist.norm_natCast_le_one K 6)
          (norm_coeff_pow_le_one_of_le (fun i hi ↦ ih i (by omega) (by omega)) 2)
      · simpa using norm_mul_le_of_le ha (ih j (by omega) (by omega))
    · rw [coeff_C]
      split_ifs
      · exact_mod_cast IsUltrametricDist.norm_natCast_le_one K 2
      · simp

private theorem norm_coeff_prime_succ_pow_le {p : ℕ} {f : K⟦X⟧}
    (hf : ∀ j < p, ‖coeff j f‖ ≤ 1) (htop : ‖coeff (p + 1) f‖ ≤ 1)
    (hX : (X ^ 2 : K⟦X⟧) ∣ f) (n : ℕ) : ‖coeff (p + 1) (f ^ (n + 1))‖ ≤ 1 := by
  cases n with
  | zero => simpa using htop
  | succ n =>
    obtain ⟨g, hg⟩ := hX
    have hfactor : f ^ (n + 1 + 1) = X ^ 4 * (g ^ 2 * f ^ n) := by
      rw [show n + 1 + 1 = 2 + n by omega, pow_add, hg, mul_pow]
      ring
    rw [hfactor, coeff_X_pow_mul']
    split_ifs with h
    · have hshift : ∀ j ≤ p + 1 - 4, ‖coeff j g‖ ≤ 1 := fun j hj ↦ by
        rw [← coeff_X_pow_mul g 2 j, ← hg]
        exact hf _ (by omega)
      exact norm_coeff_mul_le_one_of_le
        (fun j hj ↦ norm_coeff_pow_le_one_of_le (fun k hk ↦ hshift k (hk.trans hj)) 2)
        (fun j hj ↦ norm_coeff_pow_le_one_of_le (fun k hk ↦ hf k (by omega)) n)
    · simp

private theorem norm_cubic_recursion_lt_one {p n : ℕ} (hp₁ : 1 ≤ p)
    (hpK : ‖(p : K)‖ < 1) (hn : ‖((n + 1 : ℕ) : K)‖ = 1)
    {f : K⟦X⟧} {a : K}
    (hODE : (d⁄dX f) ^ 2 = C 4 * f ^ 3 + C a * f ^ 2 + C 4 * f)
    (hdd : d⁄dX (d⁄dX f) = C 6 * f ^ 2 + C a * f + C 2)
    (htop : ‖coeff (p + 1) (f ^ (n + 1))‖ ≤ 1) :
    ‖2 * (2 * (n : K) + 1) * coeff (p - 1) (f ^ n) +
      ((n + 1) * a) * coeff (p - 1) (f ^ (n + 1)) +
      2 * (2 * (n : K) + 3) * coeff (p - 1) (f ^ (n + 2))‖ < 1 := by
  have hD : d⁄dX (f ^ (n + 1)) = C ((n + 1 : ℕ) : K) * (f ^ n * d⁄dX f) := by
    rw [derivative_pow, Nat.add_sub_cancel, map_natCast, mul_assoc]
  have hD' := congrArg (derivative (R := K)) hD
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_C, mul_zero, add_zero,
    derivative_pow_mul_derivative_eq_of_cubic hODE hdd] at hD'
  have he := congrArg (coeff (p - 1)) hD'
  simp only [coeff_C_mul, map_add, coeff_derivative] at he
  have hp' : p - 1 + 1 = p := Nat.sub_add_cancel hp₁
  simp only [hp', ← Nat.cast_succ] at he
  have he' := congrArg norm he
  simp only [norm_mul, hn, one_mul] at he'
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at he'
  have hpcast : ((p - 1 : ℕ) : K) + 1 = (p : K) := by
    rw [← Nat.cast_succ]
    exact congrArg (fun j : ℕ ↦ (j : K)) hp'
  rw [← he', hpcast]
  have hle : ‖coeff (p + 1) (f ^ (n + 1))‖ * ‖((p + 1 : ℕ) : K)‖ ≤ 1 :=
    (mul_le_of_le_one_left (norm_nonneg _) htop).trans
      (IsUltrametricDist.norm_natCast_le_one K (p + 1))
  simpa only [Nat.cast_add, Nat.cast_one] using
    (mul_le_of_le_one_left (norm_nonneg (p : K)) hle).trans_lt hpK

private theorem norm_coeff_next_pow_lt_one_of_cubic {p n : ℕ} (hp : p.Prime)
    (hpK : ‖(p : K)‖ < 1) (hn : 2 * n + 3 < p) {f : K⟦X⟧} {a : K} (ha : ‖a‖ ≤ 1)
    (hprev : ‖coeff (p - 1) (f ^ n)‖ < 1) (hcurr : ‖coeff (p - 1) (f ^ (n + 1))‖ < 1)
    (hrec : ‖2 * (2 * (n : K) + 1) * coeff (p - 1) (f ^ n) +
      ((n + 1) * a) * coeff (p - 1) (f ^ (n + 1)) +
      2 * (2 * (n : K) + 3) * coeff (p - 1) (f ^ (n + 2))‖ < 1) :
    ‖coeff (p - 1) (f ^ (n + 2))‖ < 1 := by
  have hunit (i : ℕ) (hi : 0 < i) (hip : i < p) : ‖(i : K)‖ = 1 :=
    IsUltrametricDist.norm_natCast_eq_one_of_coprime hpK
      (hp.coprime_iff_not_dvd.mpr fun h ↦ (Nat.le_of_dvd hi h).not_gt hip)
  let A := 2 * (2 * (n : K) + 1) * coeff (p - 1) (f ^ n)
  let B := ((n + 1) * a) * coeff (p - 1) (f ^ (n + 1))
  let C' := 2 * (2 * (n : K) + 3)
  have hc : ‖C'‖ = 1 := by
    unfold C'
    rw [norm_mul, ← Nat.cast_two, hunit 2 (by decide) (by omega), one_mul]
    exact_mod_cast hunit (2 * n + 3) (by omega) hn
  have hA : ‖A‖ < 1 := by
    unfold A
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (by exact_mod_cast IsUltrametricDist.norm_natCast_le_one K (2 * (2 * n + 1)))).trans_lt hprev
  have hB : ‖B‖ < 1 := by
    unfold B
    rw [norm_mul]
    have hna : ‖((n : K) + 1) * a‖ ≤ 1 := by
      rw [norm_mul, ← Nat.cast_succ]
      exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K
        (n + 1))).trans ha
    exact (mul_le_of_le_one_left (norm_nonneg _) hna).trans_lt hcurr
  have hAB := (IsUltrametricDist.norm_add_le_max A B).trans_lt (max_lt hA hB)
  have h := (IsUltrametricDist.norm_add_le_max (A + B + C' * coeff (p - 1) (f ^ (n + 2)))
    (-(A + B))).trans_lt (max_lt hrec (by simpa only [norm_neg] using hAB))
  rwa [← sub_eq_add_neg, add_sub_cancel_left, norm_mul, hc, one_mul] at h

/-- For a normalized solution `f = X² + O(X³)` of `(f′)² = 4f³ + af² + 4f` with `a` integral,
the coefficient of degree `p - 1` has norm one at an odd residue prime `p` if the coefficient of
degree `p + 1` is integral. No integrality of the rest of the series is required. -/
theorem norm_coeff_pred_eq_one_of_cubic {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hpK : ‖(p : K)‖ < 1) {f : K⟦X⟧} {a : K} (ha : ‖a‖ ≤ 1)
    (hX : (X ^ 2 : K⟦X⟧) ∣ f) (h₂ : coeff 2 f = 1)
    (hODE : (d⁄dX f) ^ 2 = C 4 * f ^ 3 + C a * f ^ 2 + C 4 * f)
    (htop : ‖coeff (p + 1) f‖ ≤ 1) : ‖coeff (p - 1) f‖ = 1 := by
  have hp₁ : 1 < p := hp.one_lt
  have hp₃ : 2 < p := by omega
  have hunit (i : ℕ) (hi : 0 < i) (hip : i < p) : ‖(i : K)‖ = 1 :=
    IsUltrametricDist.norm_natCast_eq_one_of_coprime hpK
      (hp.coprime_iff_not_dvd.mpr fun h ↦ (Nat.le_of_dvd hi h).not_gt hip)
  have htwo : (2 : K) ≠ 0 := norm_pos_iff.mp (by
    rw [← Nat.cast_two, hunit 2 (by decide) hp₃]
    exact zero_lt_one)
  have hder : d⁄dX f ≠ 0 := by
    intro h
    have he := congrArg (coeff 1) h
    simp only [coeff_derivative, h₂, one_mul, map_zero, Nat.cast_one] at he
    exact htwo (by linear_combination he)
  have hdd := derivative_derivative_eq_of_cubic htwo hder hODE
  have hlow := norm_coeff_le_one_of_cubic_aux hp hpK ha
    (X_pow_dvd_iff.mp hX 0 (by decide)) (X_pow_dvd_iff.mp hX 1 (by decide)) hdd
  let m := (p - 1) / 2
  have hm : 2 * m = p - 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp₂
    dsimp [m]
    omega
  have htopPow : coeff (p - 1) (f ^ m) = 1 := by
    obtain ⟨g, hg⟩ := hX
    have hg₀ : constantCoeff g = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_X_pow_mul g 2 0, ← hg]
      exact h₂
    rw [hg, mul_pow, ← pow_mul, ← hm, coeff_X_pow_mul' _ (2 * m) (2 * m),
      ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_pow, hg₀, one_pow]
  -- A nonunit in degree `p - 1` would propagate to `f ^ m`, whose coefficient there is one.
  by_contra! hne
  have hf₁ : ‖coeff (p - 1) f‖ < 1 := lt_of_le_of_ne (hlow _ (by omega)) hne
  have hprop : ∀ n ≤ m, ‖coeff (p - 1) (f ^ n)‖ < 1 := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp [coeff_one, show p - 1 ≠ 0 by omega]
    | one => intro _; simpa using hf₁
    | more n hn hn' =>
      intro hn₂
      exact norm_coeff_next_pow_lt_one_of_cubic hp hpK (by omega) ha
        (hn (by omega)) (hn' (by omega))
        (norm_cubic_recursion_lt_one hp₁.le hpK (hunit (n + 1) (by omega) (by omega)) hODE hdd
          (norm_coeff_prime_succ_pow_le hlow htop hX n))
  simpa [htopPow] using hprop m le_rfl

end Ultrametric

end PowerSeries
