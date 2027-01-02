/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.RingTheory.PowerSeries.Dwork.Congruence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import TauCeti.Algebra.Algebra.IsUnit
import TauCeti.Algebra.BigOperators.Ring.Parity
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Data.Nat.Factorial.DoubleFactorial
import TauCeti.NumberTheory.Wilson.TwoPow

/-!
# The two Bessel solution series at `p = 2` satisfy Dwork's conditions

For `r ≥ 1` consider the power series

  `F(X) = ∑_j (-2)^{rj} X^j / (j!)^r` and `G(X) = ∑_j 2^{rj} (2j - 1)‼ X^j / (j!)^r`,

with `(-1)‼ = 1`. For odd `r = 2n + 1`, in the coordinates of Xu–Zhu's Appendix A, they are
the solution series at `0` of the rank-`r` Bessel (hyper-Kloosterman) differential operator and of
the odd orthogonal Bessel operator, for the Dwork parameter `π = -2` at `p = 2`. Xu and Zhu
compare the Dwork unit-root F-crystals of these two series to identify the corresponding Bessel
F-isocrystals in characteristic two.

The input to that comparison is that the coefficient sequences satisfy Dwork's conditions over a
local ring `R` in which `2` is not a unit, with values in a field `K` over `R` in which `2 ≠ 0`,
such as the `2`-adic integers and numbers. For `B, B' ∈ {F, G}` (meaning their coefficient
sequences) the ratios `B(a + 2n) / B'(n)`, `a ∈ {0, 1}`, lie in `R`, and

  `B(a + 2n + m 2^{s+1}) / B'(n + m 2^s) ≡ u(s, m) B(a + 2n) / B'(n)` modulo `2^{s+1} R`,

with `u(s, m) = 1` for `s ≠ 1`. The sign `u(1, m)` depends only on `B'`: it is `(-1)^{rm}` when
`B' = F` and `(-1)^{(r+1)m}` when `B' = G`. So for odd `r` the constant datum `F` satisfies the
signed condition with the sign `(-1)^m`, the constant datum `G` satisfies the ordinary one, and
the alternating datum `F, G, F, G, …` satisfies the signed condition with trivial sign at even
levels. Feeding these into `TauCeti.signed_dwork_congruence` and `TauCeti.dwork_congruence` gives
Dwork's congruences for these series. The first truncations are `1 + (-2)^r X` and `1 + 2^r X`,
which reduce to `1` over the residue field of `R` when `r ≥ 1`.

## Main definitions

* `TauCeti.dworkBesselCoeffTwo K r j`: the coefficient `(-2)^{rj} / (j!)^r` of `F`.
* `TauCeti.dworkOrthogonalBesselCoeffTwo K r j`: the coefficient `2^{rj} (2j - 1)‼ / (j!)^r` of `G`.

## Main statements

* `TauCeti.dworkBesselCoeffTwo_succ` and `TauCeti.dworkOrthogonalBesselCoeffTwo_succ`: the
  recurrences relating consecutive coefficients; `TauCeti.dworkBesselCoeffTwo_ne_zero` and
  `TauCeti.dworkOrthogonalBesselCoeffTwo_ne_zero`: the coefficients are nonzero in characteristic
  zero.
* `TauCeti.map_dworkBesselCoeffTwo` and `TauCeti.map_dworkOrthogonalBesselCoeffTwo`: ring
  homomorphisms preserve the coefficients.
* `TauCeti.exists_map_eq_dworkBlock_dworkBesselCoeffTwo_and_map_residue_eq_one` and
  `TauCeti.exists_map_eq_dworkBlock_dworkOrthogonalBesselCoeffTwo_and_map_residue_eq_one`: the first
  truncations of `F` and `G` have coefficients in `R` and reduce to `1` over its residue field.
* `TauCeti.exists_dworkBesselCoeffTwo_div_dworkBesselCoeffTwo_eq` and
  `TauCeti.exists_dworkBesselCoeffTwo_div_dworkBesselCoeffTwo_sub_eq`: the Dwork conditions for `F`,
  and the analogous statements for the ratios `G / G`, `F / G` and `G / F`.
* `TauCeti.dworkBesselCoeffTwo_signed_dwork_congruence`: the signed `2`-adic Dwork congruence for
  `F`.
* `TauCeti.dworkOrthogonalBesselCoeffTwo_dwork_congruence`: Dwork's congruence for `G` when `r` is
  odd.
* `TauCeti.dworkBesselCoeffTwo_dworkOrthogonalBesselCoeffTwo_signed_dwork_congruence`: the signed
  congruence for the alternating datum `F, G, F, G, …`.

## Implementation notes

Both series are instances of `σ^j 2^{rj} ((2j - 1)‼)^e / (j!)^r` with `σ = ±1` and `e ∈ {0, 1}`.
Since `(a + 2n)! = 2^n n! (2(n + a) - 1)‼`, every ratio above is a power of `2`, a sign and a
quotient of odd double factorials. Shifting `n` by `m 2^s` multiplies these double factorials by
products of `m 2^s` (or `2m 2^s`) consecutive odd numbers, which are `(-1)^m` modulo `4` for
`s = 1` and `1` modulo `2^{s+1}` otherwise (`Int.prod_range_two_mul_add_one_modEq`). Odd
numbers are units of `R`.

## References

* D. Xu and X. Zhu, *Bessel F-isocrystals for reductive groups*, Invent. Math. 227 (2022),
  997–1092, Appendix A.12.
* B. Dwork, *p-adic cycles*, Publ. Math. IHÉS 37 (1969), 27–115.
-/

public section

open PowerSeries Finset
open scoped Nat

namespace TauCeti

section Coeff

variable (K : Type*) [DivisionRing K]

/-- The coefficient `(-2)^{rj} / (j!)^r` of `X^j` in the Bessel solution series
`F(X) = ∑_j (-2)^{rj} X^j / (j!)^r` at `p = 2`. -/
noncomputable def dworkBesselCoeffTwo (r j : ℕ) : K :=
  (-2) ^ (r * j) / (j ! : K) ^ r

/-- The coefficient `2^{rj} (2j - 1)‼ / (j!)^r` of `X^j` in the odd orthogonal Bessel solution
series `G(X) = ∑_j 2^{rj} (2j - 1)‼ X^j / (j!)^r` at `p = 2`, with `(-1)‼ = 1`. -/
noncomputable def dworkOrthogonalBesselCoeffTwo (r j : ℕ) : K :=
  2 ^ (r * j) * ((2 * j - 1)‼ : K) / (j ! : K) ^ r

theorem dworkBesselCoeffTwo_def (r j : ℕ) :
    dworkBesselCoeffTwo K r j = (-2) ^ (r * j) / (j ! : K) ^ r := (rfl)

theorem dworkOrthogonalBesselCoeffTwo_def (r j : ℕ) :
    dworkOrthogonalBesselCoeffTwo K r j = 2 ^ (r * j) * ((2 * j - 1)‼ : K) / (j ! : K) ^ r := (rfl)

@[simp]
theorem dworkBesselCoeffTwo_zero (r : ℕ) : dworkBesselCoeffTwo K r 0 = 1 := by
  simp [dworkBesselCoeffTwo_def]

@[simp]
theorem dworkBesselCoeffTwo_one (r : ℕ) : dworkBesselCoeffTwo K r 1 = (-2) ^ r := by
  simp [dworkBesselCoeffTwo_def]

@[simp]
theorem dworkOrthogonalBesselCoeffTwo_zero (r : ℕ) : dworkOrthogonalBesselCoeffTwo K r 0 = 1 := by
  simp [dworkOrthogonalBesselCoeffTwo_def]

@[simp]
theorem dworkOrthogonalBesselCoeffTwo_one (r : ℕ) :
    dworkOrthogonalBesselCoeffTwo K r 1 = 2 ^ r := by
  simp [dworkOrthogonalBesselCoeffTwo_def]

variable {K} in
/-- The coefficients of the Bessel solution series `F` are preserved by ring homomorphisms. -/
@[simp]
theorem map_dworkBesselCoeffTwo {L : Type*} [DivisionRing L] (f : K →+* L) (r j : ℕ) :
    f (dworkBesselCoeffTwo K r j) = dworkBesselCoeffTwo L r j := by
  simp [dworkBesselCoeffTwo_def, map_ofNat f 2]

variable {K} in
/-- The coefficients of the odd orthogonal Bessel solution series `G` are preserved by ring
homomorphisms. -/
@[simp]
theorem map_dworkOrthogonalBesselCoeffTwo {L : Type*} [DivisionRing L] (f : K →+* L) (r j : ℕ) :
    f (dworkOrthogonalBesselCoeffTwo K r j) = dworkOrthogonalBesselCoeffTwo L r j := by
  simp [dworkOrthogonalBesselCoeffTwo_def, map_ofNat f 2]

/-- The first truncation `F₁ = F_{0,1}` of the Bessel solution series is
`1 + (-2)^r X`. -/
theorem dworkBlock_dworkBesselCoeffTwo_zero_one (r : ℕ) :
    dworkBlock 2 (dworkBesselCoeffTwo K r) 0 1 = 1 + C ((-2) ^ r) * X := by
  ext j
  rw [coeff_dworkBlock, map_add, coeff_one, coeff_C_mul, coeff_X]
  rcases j with _ | _ | j <;> simp

/-- The first truncation `G₁ = G_{0,1}` of the odd orthogonal Bessel solution series is
`1 + 2^r X`. -/
theorem dworkBlock_dworkOrthogonalBesselCoeffTwo_zero_one (r : ℕ) :
    dworkBlock 2 (dworkOrthogonalBesselCoeffTwo K r) 0 1 = 1 + C (2 ^ r) * X := by
  ext j
  rw [coeff_dworkBlock, map_add, coeff_one, coeff_C_mul, coeff_X]
  rcases j with _ | _ | j <;> simp

/-- If `2` lies in the maximal ideal of a local ring `R` and `r ≥ 1`, then the first truncation
`F₁` of the Bessel solution series has coefficients in `R` and reduces to `1` over the residue
field. -/
theorem exists_map_eq_dworkBlock_dworkBesselCoeffTwo_and_map_residue_eq_one {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra R K] (h2 : ¬IsUnit (2 : R)) {r : ℕ} (hr : r ≠ 0) :
    ∃ P : R⟦X⟧, PowerSeries.map (algebraMap R K) P = dworkBlock 2 (dworkBesselCoeffTwo K r) 0 1 ∧
      PowerSeries.map (IsLocalRing.residue R) P = 1 := by
  have h : IsLocalRing.residue R 2 = 0 := (IsLocalRing.residue_eq_zero_iff 2).2 h2
  refine ⟨1 + C ((-2) ^ r) * X, ?_, ?_⟩
  · simp [dworkBlock_dworkBesselCoeffTwo_zero_one, map_ofNat (algebraMap R K) 2]
  · rw [map_add, map_mul, map_C, map_pow, map_neg, h, neg_zero, zero_pow hr]
    simp

/-- If `2` lies in the maximal ideal of a local ring `R` and `r ≥ 1`, then the first truncation
`G₁` of the odd orthogonal Bessel solution series has coefficients in `R` and reduces to `1` over
the residue field. -/
theorem exists_map_eq_dworkBlock_dworkOrthogonalBesselCoeffTwo_and_map_residue_eq_one {R : Type*}
    [CommRing R] [IsLocalRing R] [Algebra R K] (h2 : ¬IsUnit (2 : R)) {r : ℕ} (hr : r ≠ 0) :
    ∃ P : R⟦X⟧,
      PowerSeries.map (algebraMap R K) P = dworkBlock 2 (dworkOrthogonalBesselCoeffTwo K r) 0 1 ∧
        PowerSeries.map (IsLocalRing.residue R) P = 1 := by
  have h : IsLocalRing.residue R 2 = 0 := (IsLocalRing.residue_eq_zero_iff 2).2 h2
  refine ⟨1 + C (2 ^ r) * X, ?_, ?_⟩
  · simp [dworkBlock_dworkOrthogonalBesselCoeffTwo_zero_one, map_ofNat (algebraMap R K) 2]
  · rw [map_add, map_mul, map_C, map_pow, h, zero_pow hr]
    simp

variable [CharZero K]

/-- In characteristic zero every coefficient of the Bessel solution series `F` is nonzero. -/
theorem dworkBesselCoeffTwo_ne_zero (r j : ℕ) : dworkBesselCoeffTwo K r j ≠ 0 := by
  rw [dworkBesselCoeffTwo_def]
  exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.2 two_ne_zero))
    (pow_ne_zero _ (Nat.cast_ne_zero.2 j.factorial_ne_zero))

/-- In characteristic zero every coefficient of the odd orthogonal Bessel solution series `G` is
nonzero. -/
theorem dworkOrthogonalBesselCoeffTwo_ne_zero (r j : ℕ) :
    dworkOrthogonalBesselCoeffTwo K r j ≠ 0 := by
  rw [dworkOrthogonalBesselCoeffTwo_def]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
    (Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'))
    (pow_ne_zero _ (Nat.cast_ne_zero.2 j.factorial_ne_zero))

end Coeff

section Recurrence

variable (K : Type*) [Field K]

/-- The recurrence `F(j + 1) = (-2)^r / (j + 1)^r · F(j)` for the coefficients of the Bessel
solution series. -/
theorem dworkBesselCoeffTwo_succ (r j : ℕ) :
    dworkBesselCoeffTwo K r (j + 1) = (-2) ^ r / ((j + 1 : K)) ^ r * dworkBesselCoeffTwo K r j := by
  rw [dworkBesselCoeffTwo_def, dworkBesselCoeffTwo_def, Nat.factorial_succ]
  push_cast [mul_pow]
  ring

/-- The recurrence `G(j + 1) = 2^r (2j + 1) / (j + 1)^r · G(j)` for the coefficients of the odd
orthogonal Bessel solution series. -/
theorem dworkOrthogonalBesselCoeffTwo_succ (r j : ℕ) :
    dworkOrthogonalBesselCoeffTwo K r (j + 1) =
      2 ^ r * (2 * j + 1) / ((j + 1 : K)) ^ r * dworkOrthogonalBesselCoeffTwo K r j := by
  rw [dworkOrthogonalBesselCoeffTwo_def, dworkOrthogonalBesselCoeffTwo_def, Nat.factorial_succ,
    show 2 * (j + 1) - 1 = 2 * j + 1 by omega, Nat.doubleFactorial_add_one]
  push_cast [mul_pow]
  ring

end Recurrence

/-! ### Ratios of the coefficients -/

section Ratio

variable {K : Type*} [Field K]

/-- The coefficients `σ^j 2^{rj} ((2j - 1)‼)^e / (j!)^r`, of which both Bessel series are
instances. -/
private noncomputable def coeffGen (K : Type*) [Field K] (σ : ℤˣ) (e r j : ℕ) : K :=
  ((σ : ℤ) : K) ^ j * 2 ^ (r * j) * ((2 * j - 1)‼ : K) ^ e / (j ! : K) ^ r

private lemma dworkBesselCoeffTwo_eq_coeffGen (r : ℕ) :
    dworkBesselCoeffTwo K r = coeffGen K ((-1) ^ r) 0 r := by
  funext j
  rw [dworkBesselCoeffTwo_def, coeffGen, pow_zero, mul_one, show (-2 : K) = -1 * 2 by ring, mul_pow,
    pow_mul]
  push_cast
  ring

private lemma dworkOrthogonalBesselCoeffTwo_eq_coeffGen (r : ℕ) :
    dworkOrthogonalBesselCoeffTwo K r = coeffGen K 1 1 r := by
  funext j
  simp [dworkOrthogonalBesselCoeffTwo_def, coeffGen]

private lemma factorial_add_two_mul {a : ℕ} (ha : a < 2) (n : ℕ) :
    (a + 2 * n)! = 2 ^ n * n ! * (2 * (n + a) - 1)‼ := by
  interval_cases a
  · simpa using Nat.factorial_two_mul_eq_mul_doubleFactorial n
  · rw [add_comm, Nat.factorial_two_mul_add_one_eq_mul_doubleFactorial,
      show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

/-- The closed form of a ratio `B(a + 2n) / B'(n)`: a sign, a power of `2` and a quotient of odd
double factorials. -/
private lemma coeffGen_div [CharZero K] (σ σ' : ℤˣ) (e e' r : ℕ) {a : ℕ} (ha : a < 2) (n : ℕ) :
    coeffGen K σ e r (a + 2 * n) / coeffGen K σ' e' r n =
      ((((σ : ℤ) * 2 ^ r) ^ a * (σ' : ℤ) ^ n * ((2 * (a + 2 * n) - 1)‼ : ℤ) ^ e : ℤ) : K) /
        (((2 * n - 1)‼ ^ e' * (2 * (n + a) - 1)‼ ^ r : ℕ) : K) := by
  have hK : ∀ n : ℕ, n ≠ 0 → (n : K) ≠ 0 := fun _ ↦ Nat.cast_ne_zero.2
  have hd : ∀ j : ℕ, j‼ ≠ 0 := fun j ↦ (Nat.doubleFactorial_pos j).ne'
  -- The signs `σ^{2n}` and `σ'^{2n}` are `1`.
  have hsq : ∀ τ : ℤˣ, ((τ : ℤ) : K) ^ (2 * n) = 1 := fun τ ↦ by
    rw [pow_mul, ← Int.cast_pow, Int.isUnit_sq τ.isUnit, Int.cast_one, one_pow]
  have hσ'0 : ((σ' : ℤ) : K) ≠ 0 := by rcases Int.units_eq_one_or σ' with h | h <;> simp [h]
  have hB : ((2 ^ n * n ! * (2 * (n + a) - 1)‼ : ℕ) : K) ^ r ≠ 0 :=
    pow_ne_zero _ (hK _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) n.factorial_ne_zero)
      (hd _)))
  have hC : ((σ' : ℤ) : K) ^ n * 2 ^ (r * n) * ((2 * n - 1)‼ : K) ^ e' ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hσ'0) (pow_ne_zero _ two_ne_zero))
      (pow_ne_zero _ (hK _ (hd _)))
  have hE : (((2 * n - 1)‼ ^ e' * (2 * (n + a) - 1)‼ ^ r : ℕ) : K) ≠ 0 :=
    hK _ (mul_ne_zero (pow_ne_zero _ (hd _)) (pow_ne_zero _ (hd _)))
  rw [coeffGen, coeffGen, factorial_add_two_mul ha, div_div_div_eq,
    div_eq_div_iff (mul_ne_zero hB hC) hE]
  push_cast
  linear_combination
    (((σ : ℤ) : K) ^ a * 2 ^ (r * a + 2 * r * n) * ((2 * (a + 2 * n) - 1)‼ : K) ^ e *
      (n ! : K) ^ r * ((2 * n - 1)‼ : K) ^ e' * ((2 * (n + a) - 1)‼ : K) ^ r) *
      (hsq σ - hsq σ')

/-- The product `∏_{k < M} (2(n + k) + 1)` of `M` consecutive odd numbers, cast to `ℤ`, satisfies
the congruence of `Int.prod_range_two_mul_add_one_modEq` when `M = m 2^s`. -/
private lemma natCast_prod_modEq (n m s : ℕ) :
    ((∏ k ∈ range (m * 2 ^ s), (2 * (n + k) + 1) : ℕ) : ℤ) ≡ (if s = 1 then -1 else 1) ^ m
      [ZMOD 2 ^ (s + 1)] := by
  push_cast
  exact Int.prod_range_two_mul_add_one_modEq n m s

/-- The congruence behind the shift `n ↦ n + m 2^s`: the factor by which the numerator of a
ratio changes and the factor by which its denominator changes, times the sign, agree modulo
`2^{s+1}`. -/
private lemma dvd_shift_sub (σ' : ℤˣ) (e e' r n₀ n₁ n₂ m s : ℕ) :
    (2 : ℤ) ^ (s + 1) ∣ (σ' : ℤ) ^ (m * 2 ^ s) *
        ((∏ k ∈ range (2 * m * 2 ^ s), (2 * (n₀ + k) + 1) : ℕ) : ℤ) ^ e -
      (if s = 1 then (-1) ^ ((e' + r) * m) else 1) *
        ((∏ k ∈ range (m * 2 ^ s), (2 * (n₁ + k) + 1) : ℕ) : ℤ) ^ e' *
        ((∏ k ∈ range (m * 2 ^ s), (2 * (n₂ + k) + 1) : ℕ) : ℤ) ^ r := by
  set ε : ℤ := if s = 1 then -1 else 1 with hε
  have hε2 : ε ^ 2 = 1 := by rw [hε]; split_ifs <;> norm_num
  have hsign : (if s = 1 then (-1 : ℤ) ^ ((e' + r) * m) else 1) = ε ^ ((e' + r) * m) := by
    rw [hε]; split_ifs <;> simp
  -- The sign `σ'^{m 2^s}` is `1` modulo `2^{s+1}`.
  have hσ : (σ' : ℤ) ^ (m * 2 ^ s) ≡ 1 [ZMOD 2 ^ (s + 1)] := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rcases Int.units_eq_one_or σ' with h | h <;> rw [h]
      · simp
      · exact (Int.ModEq.pow _ (by decide : (-1 : ℤ) ≡ 1 [ZMOD 2])).trans (by simp)
    · obtain ⟨t, ht⟩ : Even (m * 2 ^ s) := (Nat.even_pow.mpr ⟨even_two, hs.ne'⟩).mul_left m
      rw [ht, ← two_mul, pow_mul, Int.isUnit_sq σ'.isUnit, one_pow]
  have h₀ : ((∏ k ∈ range (2 * m * 2 ^ s), (2 * (n₀ + k) + 1) : ℕ) : ℤ) ^ e ≡ 1
      [ZMOD 2 ^ (s + 1)] := by
    have h := (natCast_prod_modEq n₀ (2 * m) s).pow e
    rwa [← hε, pow_mul, hε2, one_pow, one_pow] at h
  have h₁ := (natCast_prod_modEq n₁ m s).pow e'
  have h₂ := (natCast_prod_modEq n₂ m s).pow r
  rw [← hε] at h₁ h₂
  have h₃ := ((Int.ModEq.refl (ε ^ ((e' + r) * m))).mul h₁).mul h₂
  have hone : ε ^ ((e' + r) * m) * (ε ^ m) ^ e' * (ε ^ m) ^ r = 1 := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, show (e' + r) * m + m * e' + m * r =
      2 * ((e' + r) * m) by ring, pow_mul, hε2, one_pow]
  rw [hone] at h₃
  have h₄ := hσ.mul h₀
  rw [one_mul] at h₄
  rw [hsign]
  exact Int.modEq_iff_dvd.mp (h₃.trans h₄.symm)

variable {R : Type*} [CommRing R] [IsLocalRing R] [Algebra R K]

/-- An integer divided by an odd natural number is the image of an element of `R`. -/
private lemma exists_intCast_div_odd_eq (h2 : ¬IsUnit (2 : R)) (N : ℤ) {D : ℕ} (hD : Odd D) :
    ∃ c : R, (N : K) / D = algebraMap R K c := by
  have hu : IsUnit (D : R) := IsLocalRing.isUnit_natCast_of_coprime_of_not_isUnit (p := 2)
    (by exact_mod_cast h2) (Nat.coprime_two_left.2 hD)
  simpa using hu.exists_algebraMap_div_eq_algebraMap (K := K) (N : R)

private lemma odd_denom (e' r n a : ℕ) : Odd ((2 * n - 1)‼ ^ e' * (2 * (n + a) - 1)‼ ^ r) :=
  ((Nat.odd_doubleFactorial_two_mul_sub_one n).pow).mul
    (Nat.odd_doubleFactorial_two_mul_sub_one _).pow

private lemma exists_coeffGen_div_eq (h2 : ¬IsUnit (2 : R)) (h2K : (2 : K) ≠ 0) (σ σ' : ℤˣ)
    (e e' r : ℕ) {a : ℕ} (ha : a < 2) (n : ℕ) :
    ∃ c : R, coeffGen K σ e r (a + 2 * n) / coeffGen K σ' e' r n = algebraMap R K c := by
  have : CharZero K := IsLocalRing.charZero_of_not_isUnit (R := R) (p := 2)
    (by exact_mod_cast h2) (by exact_mod_cast h2K)
  rw [coeffGen_div σ σ' e e' r ha n]
  exact exists_intCast_div_odd_eq h2 _ (odd_denom e' r n a)

/-- The field identity behind the shift `n ↦ n + M`: if the numerator `c x^e` and the
denominator `y^{e'} z^r` of a ratio acquire the factors `σ p₀^e` and `p₁^{e'} p₂^r`, and
`σ p₀^e - u p₁^{e'} p₂^r = T t`, then the new ratio minus `u` times the old one is `T` times
`c x^e t / (y^{e'} z^r p₁^{e'} p₂^r)`. -/
private lemma div_sub_mul_div_eq {c x y z p₀ p₁ p₂ σ u T t : K} {e e' r : ℕ} (hy : y ≠ 0)
    (hz : z ≠ 0) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (h : σ * p₀ ^ e - u * p₁ ^ e' * p₂ ^ r = T * t) :
    c * σ * (x * p₀) ^ e / ((y * p₁) ^ e' * (z * p₂) ^ r) - u * (c * x ^ e / (y ^ e' * z ^ r)) =
      T * (c * x ^ e * t / (y ^ e' * z ^ r * (p₁ ^ e' * p₂ ^ r))) := by
  field_simp
  linear_combination c * x ^ e * y ^ e' * z ^ r * p₁ ^ e' * p₂ ^ r * h

private lemma exists_coeffGen_div_sub_eq (h2 : ¬IsUnit (2 : R)) (h2K : (2 : K) ≠ 0)
    (σ σ' : ℤˣ) (e e' r : ℕ) {a : ℕ} (ha : a < 2) (n m s : ℕ) :
    ∃ c : R, coeffGen K σ e r (a + 2 * n + m * 2 ^ (s + 1)) / coeffGen K σ' e' r (n + m * 2 ^ s)
        - (if s = 1 then (-1) ^ ((e' + r) * m) else 1) *
          (coeffGen K σ e r (a + 2 * n) / coeffGen K σ' e' r n)
        = 2 ^ (s + 1) * algebraMap R K c := by
  have : CharZero K := IsLocalRing.charZero_of_not_isUnit (R := R) (p := 2)
    (by exact_mod_cast h2) (by exact_mod_cast h2K)
  have hK : ∀ n : ℕ, n ≠ 0 → (n : K) ≠ 0 := fun _ ↦ Nat.cast_ne_zero.2
  set M := m * 2 ^ s with hM
  -- The products of odd numbers by which the double factorials change under `n ↦ n + M`.
  set P₀ := ∏ k ∈ range (2 * M), (2 * (a + 2 * n + k) + 1) with hP₀
  set P₁ := ∏ k ∈ range M, (2 * (n + k) + 1) with hP₁
  set P₂ := ∏ k ∈ range M, (2 * (n + a + k) + 1) with hP₂
  have hP₁odd : Odd P₁ := odd_prod fun _ _ ↦ odd_two_mul_add_one _
  have hP₂odd : Odd P₂ := odd_prod fun _ _ ↦ odd_two_mul_add_one _
  have hnum : (2 * (a + 2 * (n + M)) - 1)‼ = (2 * (a + 2 * n) - 1)‼ * P₀ := by
    rw [← Nat.doubleFactorial_two_mul_add_sub_one]; congr 2; ring
  have hden₁ : (2 * (n + M) - 1)‼ = (2 * n - 1)‼ * P₁ :=
    Nat.doubleFactorial_two_mul_add_sub_one n M
  have hden₂ : (2 * (n + M + a) - 1)‼ = (2 * (n + a) - 1)‼ * P₂ := by
    rw [← Nat.doubleFactorial_two_mul_add_sub_one]; congr 2; ring
  -- The congruence between these products, read in `K`.
  obtain ⟨t, ht⟩ := dvd_shift_sub σ' e e' r (a + 2 * n) n (n + a) m s
  rw [← hM, mul_assoc 2 m, ← hM, ← hP₀, ← hP₁, ← hP₂] at ht
  have hht := congrArg (Int.cast : ℤ → K) ht
  push_cast at hht
  obtain ⟨c, hc⟩ := exists_intCast_div_odd_eq (K := K) h2
    (((σ : ℤ) * 2 ^ r) ^ a * (σ' : ℤ) ^ n * ((2 * (a + 2 * n) - 1)‼ : ℤ) ^ e * t)
    ((odd_denom e' r n a).mul (hP₁odd.pow.mul hP₂odd.pow) :
      Odd ((2 * n - 1)‼ ^ e' * (2 * (n + a) - 1)‼ ^ r * (P₁ ^ e' * P₂ ^ r)))
  refine ⟨c, ?_⟩
  rw [show a + 2 * n + m * 2 ^ (s + 1) = a + 2 * (n + M) by rw [hM, pow_succ]; ring,
    coeffGen_div σ σ' e e' r ha, coeffGen_div σ σ' e e' r ha, ← hc, hnum, hden₁, hden₂]
  have key := div_sub_mul_div_eq (c := (((σ : ℤ) : K) * 2 ^ r) ^ a * ((σ' : ℤ) : K) ^ n)
    (x := ((2 * (a + 2 * n) - 1)‼ : K)) (hK _ (Nat.doubleFactorial_pos (2 * n - 1)).ne')
    (hK _ (Nat.doubleFactorial_pos (2 * (n + a) - 1)).ne')
    (hK P₁ hP₁odd.pos.ne') (hK P₂ hP₂odd.pos.ne') hht
  push_cast
  linear_combination key

end Ratio

/-! ### Dwork's conditions for the Bessel series -/

section Conditions

variable {R K : Type*} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]

/-- **Integrality of the ratios of `F`.** If `2` is not a unit of the local ring `R` and is
nonzero in `K`, then `F(a + 2n) / F(n) ∈ R` for `a ∈ {0, 1}`. -/
theorem exists_dworkBesselCoeffTwo_div_dworkBesselCoeffTwo_eq (h2 : ¬IsUnit (2 : R))
    (h2K : (2 : K) ≠ 0) (r : ℕ) {a : ℕ} (ha : a < 2) (n : ℕ) :
    ∃ c : R, dworkBesselCoeffTwo K r (a + 2 * n) / dworkBesselCoeffTwo K r n =
      algebraMap R K c := by
  rw [dworkBesselCoeffTwo_eq_coeffGen]
  exact exists_coeffGen_div_eq h2 h2K _ _ _ _ r ha n

/-- **The signed Dwork congruences for `F`.** If `2` is not a unit of the local ring `R` and is
nonzero in `K`, then for `a ∈ {0, 1}`,
`F(a + 2n + m 2^{s+1}) / F(n + m 2^s) ≡ u(s, m) F(a + 2n) / F(n)` modulo `2^{s+1} R`, where
`u(1, m) = (-1)^{rm}` and `u(s, m) = 1` for `s ≠ 1`. -/
theorem exists_dworkBesselCoeffTwo_div_dworkBesselCoeffTwo_sub_eq (h2 : ¬IsUnit (2 : R))
    (h2K : (2 : K) ≠ 0) (r : ℕ) {a : ℕ} (ha : a < 2) (n m s : ℕ) :
    ∃ c : R, dworkBesselCoeffTwo K r (a + 2 * n + m * 2 ^ (s + 1)) /
          dworkBesselCoeffTwo K r (n + m * 2 ^ s)
        - (if s = 1 then (-1) ^ (r * m) else 1) *
          (dworkBesselCoeffTwo K r (a + 2 * n) / dworkBesselCoeffTwo K r n)
        = 2 ^ (s + 1) * algebraMap R K c := by
  have h := exists_coeffGen_div_sub_eq h2 h2K ((-1) ^ r) ((-1) ^ r) 0 0 r ha n m s
  rwa [zero_add, ← dworkBesselCoeffTwo_eq_coeffGen] at h

/-- **Integrality of the ratios of `G`.** If `2` is not a unit of the local ring `R` and is
nonzero in `K`, then `G(a + 2n) / G(n) ∈ R` for `a ∈ {0, 1}`. -/
theorem exists_dworkOrthogonalBesselCoeffTwo_div_dworkOrthogonalBesselCoeffTwo_eq
    (h2 : ¬IsUnit (2 : R)) (h2K : (2 : K) ≠ 0) (r : ℕ) {a : ℕ} (ha : a < 2) (n : ℕ) :
    ∃ c : R, dworkOrthogonalBesselCoeffTwo K r (a + 2 * n) / dworkOrthogonalBesselCoeffTwo K r n =
      algebraMap R K c := by
  rw [dworkOrthogonalBesselCoeffTwo_eq_coeffGen]
  exact exists_coeffGen_div_eq h2 h2K _ _ _ _ r ha n

/-- **The Dwork congruences for `G`.** If `2` is not a unit of the local ring `R` and is
nonzero in `K`, then for `a ∈ {0, 1}`,
`G(a + 2n + m 2^{s+1}) / G(n + m 2^s) ≡ u(s, m) G(a + 2n) / G(n)` modulo `2^{s+1} R`, where
`u(1, m) = (-1)^{(r+1)m}` and `u(s, m) = 1` for `s ≠ 1`. For odd `r` all signs are trivial:
these are Dwork's ordinary congruences. -/
theorem exists_dworkOrthogonalBesselCoeffTwo_div_dworkOrthogonalBesselCoeffTwo_sub_eq
    (h2 : ¬IsUnit (2 : R)) (h2K : (2 : K) ≠ 0) (r : ℕ) {a : ℕ} (ha : a < 2) (n m s : ℕ) :
    ∃ c : R, dworkOrthogonalBesselCoeffTwo K r (a + 2 * n + m * 2 ^ (s + 1)) /
          dworkOrthogonalBesselCoeffTwo K r (n + m * 2 ^ s)
        - (if s = 1 then (-1) ^ ((r + 1) * m) else 1) *
          (dworkOrthogonalBesselCoeffTwo K r (a + 2 * n) / dworkOrthogonalBesselCoeffTwo K r n)
        = 2 ^ (s + 1) * algebraMap R K c := by
  have h := exists_coeffGen_div_sub_eq h2 h2K 1 1 1 1 r ha n m s
  rwa [add_comm 1 r, ← dworkOrthogonalBesselCoeffTwo_eq_coeffGen] at h

/-- **Integrality of the ratios `F / G`.** If `2` is not a unit of the local ring `R` and is
nonzero in `K`, then `F(a + 2n) / G(n) ∈ R` for `a ∈ {0, 1}`. -/
theorem exists_dworkBesselCoeffTwo_div_dworkOrthogonalBesselCoeffTwo_eq (h2 : ¬IsUnit (2 : R))
    (h2K : (2 : K) ≠ 0) (r : ℕ) {a : ℕ} (ha : a < 2) (n : ℕ) :
    ∃ c : R, dworkBesselCoeffTwo K r (a + 2 * n) / dworkOrthogonalBesselCoeffTwo K r n =
      algebraMap R K c := by
  rw [dworkBesselCoeffTwo_eq_coeffGen, dworkOrthogonalBesselCoeffTwo_eq_coeffGen]
  exact exists_coeffGen_div_eq h2 h2K _ _ _ _ r ha n

/-- **The Dwork congruences for the ratios `F / G`.** If `2` is not a unit of the local ring `R`
and is nonzero in `K`, then for `a ∈ {0, 1}`,
`F(a + 2n + m 2^{s+1}) / G(n + m 2^s) ≡ u(s, m) F(a + 2n) / G(n)` modulo `2^{s+1} R`, where
`u(1, m) = (-1)^{(r+1)m}` and `u(s, m) = 1` for `s ≠ 1`. -/
theorem exists_dworkBesselCoeffTwo_div_dworkOrthogonalBesselCoeffTwo_sub_eq (h2 : ¬IsUnit (2 : R))
    (h2K : (2 : K) ≠ 0) (r : ℕ) {a : ℕ} (ha : a < 2) (n m s : ℕ) :
    ∃ c : R, dworkBesselCoeffTwo K r (a + 2 * n + m * 2 ^ (s + 1)) /
          dworkOrthogonalBesselCoeffTwo K r (n + m * 2 ^ s)
        - (if s = 1 then (-1) ^ ((r + 1) * m) else 1) *
          (dworkBesselCoeffTwo K r (a + 2 * n) / dworkOrthogonalBesselCoeffTwo K r n)
        = 2 ^ (s + 1) * algebraMap R K c := by
  have h := exists_coeffGen_div_sub_eq h2 h2K ((-1) ^ r) 1 0 1 r ha n m s
  rwa [add_comm 1 r, ← dworkBesselCoeffTwo_eq_coeffGen, ← dworkOrthogonalBesselCoeffTwo_eq_coeffGen]
    at h

/-- **Integrality of the ratios `G / F`.** If `2` is not a unit of the local ring `R` and is
nonzero in `K`, then `G(a + 2n) / F(n) ∈ R` for `a ∈ {0, 1}`. -/
theorem exists_dworkOrthogonalBesselCoeffTwo_div_dworkBesselCoeffTwo_eq (h2 : ¬IsUnit (2 : R))
    (h2K : (2 : K) ≠ 0) (r : ℕ) {a : ℕ} (ha : a < 2) (n : ℕ) :
    ∃ c : R, dworkOrthogonalBesselCoeffTwo K r (a + 2 * n) / dworkBesselCoeffTwo K r n =
      algebraMap R K c := by
  rw [dworkBesselCoeffTwo_eq_coeffGen, dworkOrthogonalBesselCoeffTwo_eq_coeffGen]
  exact exists_coeffGen_div_eq h2 h2K _ _ _ _ r ha n

/-- **The Dwork congruences for the ratios `G / F`.** If `2` is not a unit of the local ring `R`
and is nonzero in `K`, then for `a ∈ {0, 1}`,
`G(a + 2n + m 2^{s+1}) / F(n + m 2^s) ≡ u(s, m) G(a + 2n) / F(n)` modulo `2^{s+1} R`, where
`u(1, m) = (-1)^{rm}` and `u(s, m) = 1` for `s ≠ 1`. -/
theorem exists_dworkOrthogonalBesselCoeffTwo_div_dworkBesselCoeffTwo_sub_eq (h2 : ¬IsUnit (2 : R))
    (h2K : (2 : K) ≠ 0) (r : ℕ) {a : ℕ} (ha : a < 2) (n m s : ℕ) :
    ∃ c : R, dworkOrthogonalBesselCoeffTwo K r (a + 2 * n + m * 2 ^ (s + 1)) /
          dworkBesselCoeffTwo K r (n + m * 2 ^ s)
        - (if s = 1 then (-1) ^ (r * m) else 1) *
          (dworkOrthogonalBesselCoeffTwo K r (a + 2 * n) / dworkBesselCoeffTwo K r n)
        = 2 ^ (s + 1) * algebraMap R K c := by
  have h := exists_coeffGen_div_sub_eq h2 h2K 1 ((-1) ^ r) 1 0 r ha n m s
  rwa [zero_add, ← dworkBesselCoeffTwo_eq_coeffGen, ← dworkOrthogonalBesselCoeffTwo_eq_coeffGen]
    at h

end Conditions

/-! ### Dwork's congruences for the Bessel series -/

section Congruence

variable {R K : Type*} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]

private lemma intCast_units_ite (s k : ℕ) :
    ((((if s = 1 then (-1) ^ k else 1 : ℤˣ) : ℤ)) : K) = if s = 1 then (-1) ^ k else 1 := by
  split_ifs <;> simp

/-- **The signed `2`-adic Dwork congruence for the Bessel series `F`.** Let `R` be a local
domain with fraction field `K` in which `2` is nonzero and not a unit, for instance a discrete
valuation ring of mixed characteristic `(0, 2)`. Then every coefficient of
`F(X) F_{m,s}(X²) - F_{m,s+1}(X) F(X²)` lies in `2^s F(m) R`. -/
theorem dworkBesselCoeffTwo_signed_dwork_congruence (h2R : (2 : R) ≠ 0) (h2 : ¬IsUnit (2 : R))
    (r m s N : ℕ) :
    ∃ c : R, coeff N (mk (dworkBesselCoeffTwo K r) *
          expand 2 two_ne_zero (dworkBlock 2 (dworkBesselCoeffTwo K r) m s)
        - dworkBlock 2 (dworkBesselCoeffTwo K r) m (s + 1) *
          expand 2 two_ne_zero (mk (dworkBesselCoeffTwo K r)))
      = 2 ^ s * dworkBesselCoeffTwo K r m * algebraMap R K c := by
  have h2K : (2 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (IsFractionRing.injective R K).ne h2R
  have : CharZero K := IsLocalRing.charZero_of_not_isUnit (R := R) (p := 2)
    (by exact_mod_cast h2) (by exact_mod_cast h2K)
  refine signed_dwork_congruence (B := fun _ ↦ dworkBesselCoeffTwo K r) h2R h2
    (fun _ ↦ dworkBesselCoeffTwo_ne_zero K r)
    (fun _ s m ↦ if s = 1 then (-1) ^ (r * m) else 1) (fun _ s m hs ↦ by simp [hs])
    (fun _ ↦ ⟨1, by simp⟩) (fun _ _ n ha ↦
      exists_dworkBesselCoeffTwo_div_dworkBesselCoeffTwo_eq h2 h2K r ha n)
    (fun _ a n m s ha ↦ ?_) m s N
  rw [intCast_units_ite]
  exact exists_dworkBesselCoeffTwo_div_dworkBesselCoeffTwo_sub_eq h2 h2K r ha n m s

/-- **Dwork's congruence for the odd orthogonal Bessel series `G`.** Let `R` be a local domain
with fraction field `K` in which `2` is nonzero and not a unit, and let `r` be odd. Then every
coefficient of `G(X) G_{m,s}(X²) - G_{m,s+1}(X) G(X²)` lies in `2^{s+1} G(m) R`. -/
theorem dworkOrthogonalBesselCoeffTwo_dwork_congruence (h2R : (2 : R) ≠ 0) (h2 : ¬IsUnit (2 : R))
    {r : ℕ} (hr : Odd r) (m s N : ℕ) :
    ∃ c : R, coeff N (mk (dworkOrthogonalBesselCoeffTwo K r) *
          expand 2 two_ne_zero (dworkBlock 2 (dworkOrthogonalBesselCoeffTwo K r) m s)
        - dworkBlock 2 (dworkOrthogonalBesselCoeffTwo K r) m (s + 1) *
          expand 2 two_ne_zero (mk (dworkOrthogonalBesselCoeffTwo K r)))
      = 2 ^ (s + 1) * dworkOrthogonalBesselCoeffTwo K r m * algebraMap R K c := by
  have h2K : (2 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (IsFractionRing.injective R K).ne h2R
  have : CharZero K := IsLocalRing.charZero_of_not_isUnit (R := R) (p := 2)
    (by exact_mod_cast h2) (by exact_mod_cast h2K)
  have hsign : ∀ s m : ℕ, (if s = 1 then (-1 : K) ^ ((r + 1) * m) else 1) = 1 := fun s m ↦ by
    split_ifs
    · rw [pow_mul, (Odd.add_one hr).neg_one_pow, one_pow]
    · rfl
  have h := dwork_congruence (B := fun _ ↦ dworkOrthogonalBesselCoeffTwo K r) (p := 2) one_lt_two
    (by exact_mod_cast h2R) (fun _ ↦ dworkOrthogonalBesselCoeffTwo_ne_zero K r)
    (fun _ ↦ ⟨1, by simp⟩)
    (fun _ _ n ha ↦
      exists_dworkOrthogonalBesselCoeffTwo_div_dworkOrthogonalBesselCoeffTwo_eq h2 h2K r ha n)
    (fun _ a n m s ha ↦ by
      have h := exists_dworkOrthogonalBesselCoeffTwo_div_dworkOrthogonalBesselCoeffTwo_sub_eq h2 h2K
        r ha n m s
      rw [hsign, one_mul] at h
      exact_mod_cast h) m s N
  exact_mod_cast h

/-- **The signed `2`-adic Dwork congruence for the alternating datum `F, G, F, G, …`.** Let `R`
be a local domain with fraction field `K` in which `2` is nonzero and not a unit. Then every
coefficient of `F(X) G_{m,s}(X²) - F_{m,s+1}(X) G(X²)` lies in `2^s B⁽ˢ⁺¹⁾(m) R`, where
`B⁽ⁱ⁾` is `F` for even `i` and `G` for odd `i`. -/
theorem dworkBesselCoeffTwo_dworkOrthogonalBesselCoeffTwo_signed_dwork_congruence
    (h2R : (2 : R) ≠ 0) (h2 : ¬IsUnit (2 : R)) (r m s N : ℕ) :
    ∃ c : R, coeff N (mk (dworkBesselCoeffTwo K r) *
          expand 2 two_ne_zero (dworkBlock 2 (dworkOrthogonalBesselCoeffTwo K r) m s)
        - dworkBlock 2 (dworkBesselCoeffTwo K r) m (s + 1) *
          expand 2 two_ne_zero (mk (dworkOrthogonalBesselCoeffTwo K r)))
      = 2 ^ s * (if Even (s + 1) then dworkBesselCoeffTwo K r m else
          dworkOrthogonalBesselCoeffTwo K r m) * algebraMap R K c := by
  have h2K : (2 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (IsFractionRing.injective R K).ne h2R
  have : CharZero K := IsLocalRing.charZero_of_not_isUnit (R := R) (p := 2)
    (by exact_mod_cast h2) (by exact_mod_cast h2K)
  have h := signed_dwork_congruence
    (B := fun i ↦ if Even i then dworkBesselCoeffTwo K r else dworkOrthogonalBesselCoeffTwo K r)
    h2R h2
    (fun i j ↦ by
      split_ifs
      exacts [dworkBesselCoeffTwo_ne_zero K r j, dworkOrthogonalBesselCoeffTwo_ne_zero K r j])
    (fun i s m ↦ if s = 1 then (if Even i then (-1) ^ ((r + 1) * m) else (-1) ^ (r * m)) else 1)
    (fun _ s m hs ↦ by simp [hs]) (fun i ↦ ⟨1, by split_ifs <;> simp⟩)
    (fun i _ n ha ↦ by
      rcases Nat.even_or_odd i with hi | hi
      · simp only [hi, Nat.even_add_one, not_true_eq_false, ↓reduceIte]
        exact exists_dworkBesselCoeffTwo_div_dworkOrthogonalBesselCoeffTwo_eq h2 h2K r ha n
      · simp only [Nat.not_even_iff_odd.mpr hi, Nat.even_add_one, not_false_eq_true, ↓reduceIte]
        exact exists_dworkOrthogonalBesselCoeffTwo_div_dworkBesselCoeffTwo_eq h2 h2K r ha n)
    (fun i a n m s ha ↦ by
      rcases Nat.even_or_odd i with hi | hi
      · simp only [hi, Nat.even_add_one, not_true_eq_false, ↓reduceIte]
        rw [intCast_units_ite]
        exact exists_dworkBesselCoeffTwo_div_dworkOrthogonalBesselCoeffTwo_sub_eq h2 h2K r ha n m s
      · simp only [Nat.not_even_iff_odd.mpr hi, Nat.even_add_one, not_false_eq_true, ↓reduceIte]
        rw [intCast_units_ite]
        exact exists_dworkOrthogonalBesselCoeffTwo_div_dworkBesselCoeffTwo_sub_eq h2 h2K r ha n m s)
    m s N
  simp only [Even.zero, Nat.not_even_one, ↓reduceIte] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by rw [hc, apply_ite (fun B : ℕ → K ↦ B m)]⟩

end Congruence

end TauCeti
