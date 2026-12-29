/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Int.Basic

/-!
# A divisor of the highest possible degree, and primitive polynomial comparisons

A polynomial divisible by a polynomial of at least its degree is the latter times a constant, and
the constant is a unit when the multiple is primitive
(`Polynomial.IsPrimitive.exists_eq_mul_C_unit_of_dvd_of_natDegree_le`). Reversal permutes the
coefficients and hence preserves primitivity. Together these facts compare primitive defining
polynomials after inversion of a root.

A polynomial with a unit leading coefficient is primitive
(`Polynomial.isPrimitive_of_isUnit_leadingCoeff`), and a primitive polynomial that is not a unit
has positive degree (`Polynomial.IsPrimitive.natDegree_pos_of_not_isUnit`).

An integer polynomial with no fixed prime divisor is primitive
(`Polynomial.isPrimitive_of_forall_exists_not_dvd_eval`): it is enough that every prime fails to
divide some value.

A polynomial with two relatively prime coefficients is primitive
(`Polynomial.isPrimitive_of_isRelPrime_coeff`). A primitive polynomial whose leading coefficient
survives a specialization `φ` is relatively prime to any `q` for which the specializations are
coprime (`Polynomial.IsPrimitive.isRelPrime_of_isCoprime_map`): this certifies that two
multivariate polynomials have no common factor by checking a single one-variable specialization.
-/

public section

open Polynomial

namespace Polynomial

/-- Reversal preserves primitivity, including for polynomials with zero constant term. -/
@[simp]
theorem isPrimitive_reverse_iff {R : Type*} [CommSemiring R] (p : R[X]) :
    p.reverse.IsPrimitive ↔ p.IsPrimitive := by
  simp only [Polynomial.IsPrimitive]
  constructor <;> intro h r hr <;> apply h r <;>
    rw [C_dvd_iff_dvd_coeff] at hr ⊢ <;> intro i
  · simpa only [coeff_reverse] using hr (revAt p.natDegree i)
  · simpa only [coeff_reverse, revAt_invol] using hr (revAt p.natDegree i)

/-- **A divisor of the highest possible degree is a constant multiple.** If `q ∣ p` and `p` has
degree at most that of `q`, then `p = q * C c` for the constant term `c` of the quotient, and the
leading coefficient of `p` is that of `q` times `c`. With `p` primitive in addition, `c` is a unit
(`Polynomial.IsPrimitive.exists_eq_mul_C_unit_of_dvd_of_natDegree_le`). -/
theorem exists_eq_mul_C_of_dvd_of_natDegree_le {R : Type*} [CommSemiring R]
    [NoZeroDivisors R] {p q : R[X]} (hdvd : q ∣ p) (hdeg : p.natDegree ≤ q.natDegree) :
    ∃ c : R, p = q * C c ∧ p.leadingCoeff = q.leadingCoeff * c := by
  obtain ⟨r, rfl⟩ := hdvd
  by_cases hq : q = 0
  · exact ⟨r.coeff 0, by simp [hq], by simp [hq]⟩
  by_cases hr : r = 0
  · exact ⟨0, by simp [hr], by simp [hr]⟩
  have hrdeg : r.natDegree = 0 := by
    rw [natDegree_mul hq hr] at hdeg
    omega
  refine ⟨r.coeff 0, by rw [← eq_C_of_natDegree_eq_zero hrdeg], ?_⟩
  conv_lhs => rw [eq_C_of_natDegree_eq_zero hrdeg]
  rw [leadingCoeff_mul, leadingCoeff_C]

/-- A primitive polynomial divisible by a polynomial of at least its degree
is the latter times a constant unit. -/
theorem IsPrimitive.exists_eq_mul_C_unit_of_dvd_of_natDegree_le
    {R : Type*} [CommSemiring R] [NoZeroDivisors R] {p q : R[X]} (hp : p.IsPrimitive)
    (hdvd : q ∣ p) (hdeg : p.natDegree ≤ q.natDegree) :
    ∃ u : Rˣ, p = q * C (u : R) := by
  nontriviality R
  obtain ⟨c, hc, -⟩ := exists_eq_mul_C_of_dvd_of_natDegree_le hdvd hdeg
  obtain ⟨u, hu⟩ := isPrimitive_iff_isUnit_of_C_dvd.mp (hc ▸ hp) c (dvd_mul_left (C c) q)
  exact ⟨u, by rw [hc, hu]⟩

/-- A polynomial with two relatively prime coefficients is primitive. -/
theorem isPrimitive_of_isRelPrime_coeff {R : Type*} [CommSemiring R] {p : R[X]} {i j : ℕ}
    (h : IsRelPrime (p.coeff i) (p.coeff j)) : p.IsPrimitive := fun r hr ↦
  h ((C_dvd_iff_dvd_coeff r p).1 hr i) ((C_dvd_iff_dvd_coeff r p).1 hr j)

/-- A polynomial whose leading coefficient is a unit is primitive. -/
theorem isPrimitive_of_isUnit_leadingCoeff {R : Type*} [CommSemiring R] {p : R[X]}
    (h : IsUnit p.leadingCoeff) : p.IsPrimitive := fun r hr ↦
  isUnit_of_dvd_unit ((C_dvd_iff_dvd_coeff r p).1 hr p.natDegree) h

/-- An integer polynomial with no fixed prime divisor is primitive: a constant `r` dividing it
divides every value, so a prime factor of a nonunit `r` would be a fixed prime divisor. -/
theorem isPrimitive_of_forall_exists_not_dvd_eval {f : ℤ[X]}
    (h : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬(p : ℤ) ∣ f.eval n) : f.IsPrimitive := by
  refine isPrimitive_iff_isUnit_of_C_dvd.2 fun r hr ↦ ?_
  by_contra hu
  obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd fun h ↦ hu (Int.isUnit_iff_natAbs_eq.2 h)
  obtain ⟨n, hn⟩ := h p hp
  exact hn ((Int.natCast_dvd.2 hpr).trans (by simpa only [eval_C] using eval_dvd (x := n) hr))

/-- A primitive polynomial that is not a unit has positive degree: a primitive constant is a
unit. -/
theorem IsPrimitive.natDegree_pos_of_not_isUnit {R : Type*} [CommSemiring R] {p : R[X]}
    (hp : p.IsPrimitive) (hu : ¬IsUnit p) : 0 < p.natDegree := by
  refine Nat.pos_of_ne_zero fun h0 ↦ hu ?_
  rw [eq_C_of_natDegree_eq_zero h0] at hp ⊢
  exact isUnit_C.2 (isPrimitive_iff_isUnit_of_C_dvd.1 hp _ dvd_rfl)

/-- **Relative primality by specialization.** Let `p` be primitive and let `φ : R →+* S` keep its
leading coefficient nonzero. If the images of `p` and `q` under `φ` are coprime, then `p` and `q`
have no common divisor other than units. -/
theorem IsPrimitive.isRelPrime_of_isCoprime_map {R S : Type*} [CommSemiring R]
    [NoZeroDivisors R] [CommSemiring S] [NoZeroDivisors S] {p q : R[X]} (hp : p.IsPrimitive)
    (φ : R →+* S) (hφ : φ p.leadingCoeff ≠ 0) (h : IsCoprime (p.map φ) (q.map φ)) :
    IsRelPrime p q := by
  -- A common divisor `g` maps to a unit, so `g.map φ` is constant; as `φ` keeps the leading
  -- coefficient of `g` nonzero, `g` is constant too, and a unit by primitivity.
  intro g hgp hgq
  have hu : IsUnit (g.map φ) := h.isUnit_of_dvd' (map_dvd φ hgp) (map_dvd φ hgq)
  obtain ⟨r, rfl⟩ := hgp
  have hlc : φ g.leadingCoeff ≠ 0 := fun h0 ↦ hφ (by rw [leadingCoeff_mul, map_mul, h0, zero_mul])
  have hdeg : g.natDegree = 0 := by
    rw [← natDegree_map_of_leadingCoeff_ne_zero φ hlc]
    exact natDegree_eq_zero_of_isUnit hu
  rw [eq_C_of_natDegree_eq_zero hdeg] at hp ⊢
  exact (hp _ (dvd_mul_right _ _)).map C

end Polynomial
