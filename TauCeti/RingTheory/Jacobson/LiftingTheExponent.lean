/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Lifting the exponent in rings via the Jacobson radical

For an element `x` of any ring `R` with `x - 1 ∈ Ring.jacobson R` and a natural number `m` that is
a unit in `R`, the geometric sum `∑ i ∈ Finset.range m, x ^ i` is congruent to `m` modulo the
Jacobson radical and is therefore a unit (`TauCeti.isUnit_geom_sum_of_sub_one_mem_jacobson`).

Combined with `ZMod.exists_one_add_mul_pow_prime_pow_eq`, this yields an exact unit-factorization
form of lifting the exponent: if `p` is prime, `v ∈ Ring.jacobson R` divides `x - 1`,
`p * (x - 1) * v ∣ (x - 1) ^ p`, and `n.divMaxPow p` is a unit in `R`, then
`x ^ n - 1 = p ^ padicValNat p n * (x - 1) * u` for a unit `u : Rˣ`
(`TauCeti.exists_pow_sub_one_eq_mul_unit`), so `x ^ n - 1` and `p ^ padicValNat p n * (x - 1)` are
associated (`TauCeti.associated_pow_sub_one`). We deduce the classical odd-prime (`p ≠ 2`,
`p ∣ x - 1`) and `p = 2` (`4 ∣ x - 1`) forms, the two-variable form `x ^ n - y ^ n` for a unit `y`,
and the pushforward along a surjective ring homomorphism `f : A →+* R` with the unit lifted to
`Aˣ`. In particular, `IsAdicComplete.le_jacobson` supplies `v ∈ Ring.jacobson R` for any element
of the ideal of definition of an adically complete ring.

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean` (`New.Lift.isUnit_geom_sum`,
`New.Lift.lifting_the_exponent`).
-/

public section

namespace TauCeti

/-- If `x - 1` lies in the Jacobson radical of a ring `R` and `(m : R)` is a unit, then the
geometric sum `∑ i ∈ Finset.range m, x ^ i` is a unit. -/
theorem isUnit_geom_sum_of_sub_one_mem_jacobson {R : Type*} [Ring R] {x : R} {m : ℕ}
    (hx : x - 1 ∈ Ring.jacobson R) (hm : IsUnit (m : R)) :
    IsUnit (∑ i ∈ Finset.range m, x ^ i) := by
  have hmem : (∑ i ∈ Finset.range m, x ^ i) - m ∈ Ring.jacobson R := by
    have hsub : (∑ i ∈ Finset.range m, x ^ i) - m = ∑ i ∈ Finset.range m, (x ^ i - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsub]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [← geom_sum_mul]
    exact Ideal.mul_mem_left _ _ hx
  rw [← add_sub_cancel (m : R) (∑ i ∈ Finset.range m, x ^ i)]
  exact (Ring.isUnit_add_iff_of_mem_jacobson hmem).mpr hm

section CommRing

variable {R : Type*} [CommRing R]

/-- **Lifting the exponent along a surjective ring homomorphism (factorization form).** Let `p` be
prime, `f : A →+* R` a surjective ring homomorphism, `v ∈ Ring.jacobson A` dividing `x - 1`, and
`p * f (x - 1) * f v ∣ f (x - 1) ^ p`. If `n.divMaxPow p` is a unit in `A`, then there exists a
unit `u : Aˣ` such that `f (x ^ n - 1) = p ^ padicValNat p n * f (x - 1) * f u`. -/
theorem exists_map_pow_sub_one_eq_mul_unit {A : Type*} [CommRing A] {f : A →+* R}
    (hf : Function.Surjective f) {p n : ℕ} (hp : p.Prime) {x v : A}
    (hv : v ∈ Ring.jacobson A) (hvx : v ∣ x - 1)
    (hdvd : (p : R) * f (x - 1) * f v ∣ f (x - 1) ^ p)
    (hm : IsUnit ((n.divMaxPow p : ℕ) : A)) :
    ∃ u : Aˣ, f (x ^ n - 1) = (p : R) ^ padicValNat p n * f (x - 1) * f u := by
  set s : A := ∑ i ∈ Finset.range (n.divMaxPow p), x ^ i
  obtain ⟨y, hy⟩ := hf.exists.mp
    (ZMod.exists_one_add_mul_pow_prime_pow_eq hp (map_dvd f hvx) hdvd (f s) (padicValNat p n))
  have hx : x - 1 ∈ Ring.jacobson A := by
    obtain ⟨c, hc⟩ := hvx
    exact hc ▸ Ideal.mul_mem_right c _ hv
  have hs : IsUnit s := isUnit_geom_sum_of_sub_one_mem_jacobson hx hm
  have hunit : IsUnit (s + v * y) :=
    (Ring.isUnit_add_iff_of_mem_jacobson (Ideal.mul_mem_right y _ hv)).mpr hs
  refine ⟨hunit.unit, ?_⟩
  have hpow : x ^ n = (1 + (x - 1) * s) ^ p ^ padicValNat p n := by
    rw [mul_geom_sum, add_sub_cancel, ← pow_mul, Nat.divMaxPow_mul_pow_padicValNat]
  calc f (x ^ n - 1)
      = (1 + f (x - 1) * f s) ^ p ^ padicValNat p n - 1 := by
        rw [hpow, map_sub, map_pow, map_add, map_one, map_mul]
    _ = (p : R) ^ padicValNat p n * f (x - 1) * f hunit.unit := by
        rw [hy, add_sub_cancel_left, hunit.unit_spec, map_add, map_mul]

/-- **Lifting the exponent along a surjective ring homomorphism (`Associated` form).** Under the
hypotheses of `exists_map_pow_sub_one_eq_mul_unit`, `f (x ^ n - 1)` is associated to
`p ^ padicValNat p n * f (x - 1)` in `R`. -/
theorem associated_map_pow_sub_one {A : Type*} [CommRing A] {f : A →+* R}
    (hf : Function.Surjective f) {p n : ℕ} (hp : p.Prime) {x v : A}
    (hv : v ∈ Ring.jacobson A) (hvx : v ∣ x - 1)
    (hdvd : (p : R) * f (x - 1) * f v ∣ f (x - 1) ^ p)
    (hm : IsUnit ((n.divMaxPow p : ℕ) : A)) :
    Associated (f (x ^ n - 1)) ((p : R) ^ padicValNat p n * f (x - 1)) := by
  obtain ⟨u, hu⟩ := exists_map_pow_sub_one_eq_mul_unit hf hp hv hvx hdvd hm
  exact hu ▸ (associated_mul_unit_right _ _ (u.isUnit.map f)).symm

/-- **Lifting the exponent (factorization form).** If `p` is prime, `v ∈ Ring.jacobson R` divides
`x - 1`, `p * (x - 1) * v ∣ (x - 1) ^ p`, and `n.divMaxPow p` is a unit in `R`, then
`x ^ n - 1 = p ^ padicValNat p n * (x - 1) * u` for some unit `u : Rˣ`. -/
theorem exists_pow_sub_one_eq_mul_unit {p n : ℕ} (hp : p.Prime) {x v : R}
    (hv : v ∈ Ring.jacobson R) (hvx : v ∣ x - 1)
    (hdvd : (p : R) * (x - 1) * v ∣ (x - 1) ^ p)
    (hm : IsUnit ((n.divMaxPow p : ℕ) : R)) :
    ∃ u : Rˣ, x ^ n - 1 = (p : R) ^ padicValNat p n * (x - 1) * u :=
  exists_map_pow_sub_one_eq_mul_unit (f := RingHom.id R) Function.surjective_id hp hv hvx hdvd hm

/-- **Lifting the exponent (`Associated` form).** Under the hypotheses of
`exists_pow_sub_one_eq_mul_unit`, `x ^ n - 1` is associated to
`p ^ padicValNat p n * (x - 1)`. -/
theorem associated_pow_sub_one {p n : ℕ} (hp : p.Prime) {x v : R}
    (hv : v ∈ Ring.jacobson R) (hvx : v ∣ x - 1)
    (hdvd : (p : R) * (x - 1) * v ∣ (x - 1) ^ p)
    (hm : IsUnit ((n.divMaxPow p : ℕ) : R)) :
    Associated (x ^ n - 1) ((p : R) ^ padicValNat p n * (x - 1)) :=
  associated_map_pow_sub_one (f := RingHom.id R) Function.surjective_id hp hv hvx hdvd hm

/-- **Lifting the exponent for an odd prime.** If `p` is an odd prime, `x - 1 ∈ Ring.jacobson R`,
`(p : R) ∣ x - 1`, and `n.divMaxPow p` is a unit in `R`, then `x ^ n - 1` is associated to
`p ^ padicValNat p n * (x - 1)`. -/
theorem associated_pow_sub_one_of_odd_prime {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x : R}
    (hx : x - 1 ∈ Ring.jacobson R) (hpx : (p : R) ∣ x - 1)
    (hm : IsUnit ((n.divMaxPow p : ℕ) : R)) :
    Associated (x ^ n - 1) ((p : R) ^ padicValNat p n * (x - 1)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hdvd : (p : R) * (x - 1) * (x - 1) ∣ (x - 1) ^ p :=
    calc (p : R) * (x - 1) * (x - 1)
        ∣ (x - 1) * (x - 1) * (x - 1) := mul_dvd_mul_right (mul_dvd_mul_right hpx _) _
      _ = (x - 1) ^ 3 := by ring
      _ ∣ (x - 1) ^ p := pow_dvd_pow (x - 1) hp3
  exact associated_pow_sub_one hp hx dvd_rfl hdvd hm

/-- **Lifting the exponent for `p = 2`.** If `(2 : R) ∈ Ring.jacobson R`, `(4 : R) ∣ x - 1`, and
`n.divMaxPow 2` is a unit in `R`, then `x ^ n - 1` is associated to
`2 ^ padicValNat 2 n * (x - 1)`. -/
theorem associated_pow_sub_one_two {n : ℕ} {x : R} (h2 : (2 : R) ∈ Ring.jacobson R)
    (h4 : (4 : R) ∣ x - 1) (hm : IsUnit ((n.divMaxPow 2 : ℕ) : R)) :
    Associated (x ^ n - 1) ((2 : R) ^ padicValNat 2 n * (x - 1)) := by
  have h2x : (2 : R) ∣ x - 1 := dvd_trans ⟨2, by norm_num⟩ h4
  have hdvd : (2 : R) * (x - 1) * 2 ∣ (x - 1) ^ 2 :=
    calc (2 : R) * (x - 1) * 2 = 4 * (x - 1) := by ring
      _ ∣ (x - 1) * (x - 1) := mul_dvd_mul_right h4 _
      _ = (x - 1) ^ 2 := (sq _).symm
  exact associated_pow_sub_one Nat.prime_two h2 h2x hdvd hm

/-- **Two-variable lifting the exponent.** For a unit `y : R`, if `v ∈ Ring.jacobson R` divides
`x - y`, `p * (x - y) * v ∣ (x - y) ^ p`, and `n.divMaxPow p` is a unit in `R`, then
`x ^ n - y ^ n` is associated to `p ^ padicValNat p n * (x - y)`. -/
theorem associated_pow_sub_pow {p n : ℕ} (hp : p.Prime) {x y v : R} (hy : IsUnit y)
    (hv : v ∈ Ring.jacobson R) (hvx : v ∣ x - y)
    (hdvd : (p : R) * (x - y) * v ∣ (x - y) ^ p)
    (hm : IsUnit ((n.divMaxPow p : ℕ) : R)) :
    Associated (x ^ n - y ^ n) ((p : R) ^ padicValNat p n * (x - y)) := by
  obtain ⟨w, rfl⟩ := hy
  have hsub : x * ↑w⁻¹ - 1 = (x - w) * ↑w⁻¹ := by rw [sub_mul, Units.mul_inv]
  have hdvd' : (p : R) * (x * ↑w⁻¹ - 1) * v ∣ (x * ↑w⁻¹ - 1) ^ p := by
    rw [hsub, mul_pow]
    calc (p : R) * ((x - w) * ↑w⁻¹) * v
        = (p : R) * (x - w) * v * ↑w⁻¹ := by ring
      _ ∣ (x - w) ^ p * ↑w⁻¹ := mul_dvd_mul_right hdvd _
      _ ∣ (x - w) ^ p * (↑w⁻¹) ^ p := mul_dvd_mul_left _ (dvd_pow_self _ hp.ne_zero)
  have hassoc := associated_pow_sub_one hp hv (hsub ▸ dvd_mul_of_dvd_left hvx _) hdvd' hm
  have hpow : x ^ n - (w : R) ^ n = ((x * ↑w⁻¹) ^ n - 1) * ↑(w ^ n) := by
    rw [mul_pow, sub_mul, one_mul, mul_assoc, Units.val_pow_eq_pow_val, ← mul_pow,
      Units.inv_mul, one_pow, mul_one]
  rw [hpow]
  refine (hassoc.mul_right ↑(w ^ n)).trans ?_
  rw [hsub, mul_assoc, mul_assoc (x - ↑w), ← Units.val_mul, ← mul_assoc]
  exact (associated_mul_unit_right _ _ (w⁻¹ * w ^ n).isUnit).symm

end CommRing

end TauCeti
