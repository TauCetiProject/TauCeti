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
associated (`TauCeti.associated_pow_sub_one`), together with the pushforward along a surjective
ring homomorphism `f : A →+* R` with the unit lifted to `Aˣ`
(`TauCeti.exists_map_pow_sub_one_eq_mul_unit`, `TauCeti.associated_map_pow_sub_one`). In
particular, `IsAdicComplete.le_jacobson` supplies `v ∈ Ring.jacobson R` for any element of the
ideal of definition of an adically complete ring.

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
      simp [Finset.sum_sub_distrib]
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
      = (1 + f (x - 1) * f s) ^ p ^ padicValNat p n - 1 := by simp [hpow]
    _ = (p : R) ^ padicValNat p n * f (x - 1) * f hunit.unit := by rw [hy]; simp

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

end CommRing

end TauCeti
