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
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Lifting the exponent in rings via the Jacobson radical

For an element `x` of any ring `R` with `x - 1 ∈ Ring.jacobson R` and a natural number `m` that is
a unit in `R`, the geometric sum `∑ i ∈ Finset.range m, x ^ i` is congruent to `m` modulo the
Jacobson radical and is therefore a unit (`TauCeti.isUnit_geom_sum_of_sub_one_mem_jacobson`).

Combined with the prime-power binomial expansion relative to the Jacobson radical
(`TauCeti.exists_one_add_mul_pow_prime_pow_eq_of_mem_jacobson`), this yields an exact
unit-factorization form of lifting the exponent: if `p` is prime, `v ∈ Ring.jacobson R`,
`p * (x - 1) * v ∣ (x - 1) ^ p`, and `n.divMaxPow p` is a unit in `R`, then
`x ^ n - 1 = p ^ padicValNat p n * (x - 1) * u` for a unit `u : Rˣ`
(`TauCeti.exists_pow_sub_one_eq_mul_unit`), so `x ^ n - 1` and `p ^ padicValNat p n * (x - 1)` are
associated (`TauCeti.associated_pow_sub_one`). Along a surjective ring homomorphism `f : A →+* R`,
the `Associated` form transfers directly (`TauCeti.associated_map_pow_sub_one`), and with the
additional hypothesis `v ∣ x - 1` (using `ZMod.exists_one_add_mul_pow_prime_pow_eq`) the unit lifts
to `Aˣ` (`TauCeti.exists_map_pow_sub_one_eq_mul_unit`). In particular, `IsAdicComplete.le_jacobson`
supplies `v ∈ Ring.jacobson R` for any element of the ideal of definition of an adically complete
ring.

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

/-- Prime-power lifting-the-exponent step relative to the Jacobson radical: if `p` is prime,
`v ∈ Ring.jacobson R`, and `p * u * v ∣ u ^ p`, then for every `s : R` and `k : ℕ` there exists
`j ∈ Ring.jacobson R` such that `(1 + u * s) ^ (p ^ k) = 1 + p ^ k * u * (s + j)`. -/
theorem exists_one_add_mul_pow_prime_pow_eq_of_mem_jacobson {p : ℕ} (hp : p.Prime) {u v : R}
    (hv : v ∈ Ring.jacobson R) (hdvd : (p : R) * u * v ∣ u ^ p) (s : R) (k : ℕ) :
    ∃ j ∈ Ring.jacobson R, (1 + u * s) ^ (p ^ k) = 1 + (p : R) ^ k * u * (s + j) := by
  have step {u v : R} (hv : v ∈ Ring.jacobson R) (hdvd : (p : R) * u * v ∣ u ^ p) (s : R) :
      ∃ j ∈ Ring.jacobson R, (1 + u * s) ^ p = 1 + (p : R) * u * (s + j) := by
    obtain ⟨b, hb⟩ := hdvd
    have hu : u ∈ Ring.jacobson R :=
      Ring.isRadical_jacobson R ⟨p, hb ▸ Ideal.mul_mem_right b _ (Ideal.mul_mem_left _ _ hv)⟩
    refine ⟨(∑ i ∈ Finset.Ioo 1 p, u * s ^ 2 * (u * s) ^ (i - 2) * (p.choose i / p : ℕ)) +
        v * b * s ^ p, ?_, ?_⟩
    · refine add_mem (Submodule.sum_mem _ fun i _ ↦ ?_)
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hv))
      simpa only [mul_assoc] using Ideal.mul_mem_right _ _ hu
    · have hrange : Finset.range p = insert 0 (insert 1 (Finset.Ioo 1 p)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
        have := hp.two_le; omega
      rw [add_comm, add_pow, Finset.sum_range_succ, hrange,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hmid : ∑ i ∈ Finset.Ioo 1 p, (u * s) ^ i * 1 ^ (p - i) * (p.choose i : R) =
          (p : R) * u * ∑ i ∈ Finset.Ioo 1 p, u * s ^ 2 * (u * s) ^ (i - 2) *
            (p.choose i / p : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rcases Finset.mem_Ioo.mp hi with ⟨hi1, hip⟩
        have hch : (p.choose i : R) = (p : R) * (p.choose i / p : ℕ) := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) hip)]
        have hpow : (u * s) ^ i = u ^ 2 * s ^ 2 * (u * s) ^ (i - 2) := by
          rw [← mul_pow, ← pow_add, Nat.add_sub_of_le (by omega)]
        rw [one_pow, mul_one, hpow, hch]; ring
      rw [hmid]
      simp only [pow_zero, pow_one, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_one_right,
        Nat.choose_self, Nat.cast_one, mul_pow, hb]
      ring
  induction k generalizing u v s with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ k ih =>
    rw [pow_succ', pow_mul]
    obtain ⟨j₁, hj₁, h₁⟩ := step hv hdvd s
    have hdvd' : (p : R) * ((p : R) * u) * ((p : R) * v) ∣ ((p : R) * u) ^ p := by
      simpa only [mul_pow, pow_two, mul_assoc, mul_left_comm] using
        mul_dvd_mul (pow_dvd_pow (p : R) hp.two_le) hdvd
    obtain ⟨j₂, hj₂, h₂⟩ := ih (Ideal.mul_mem_left _ _ hv) hdvd' (s + j₁)
    exact ⟨j₁ + j₂, add_mem hj₁ hj₂, by rw [h₁, h₂]; ring⟩

/-- **Lifting the exponent (factorization form).** If `p` is prime, `v ∈ Ring.jacobson R`,
`p * (x - 1) * v ∣ (x - 1) ^ p`, and `n.divMaxPow p` is a unit in `R`, then
`x ^ n - 1 = p ^ padicValNat p n * (x - 1) * u` for some unit `u : Rˣ`. -/
theorem exists_pow_sub_one_eq_mul_unit {p n : ℕ} (hp : p.Prime) {x v : R}
    (hv : v ∈ Ring.jacobson R) (hdvd : (p : R) * (x - 1) * v ∣ (x - 1) ^ p)
    (hm : IsUnit ((n.divMaxPow p : ℕ) : R)) :
    ∃ u : Rˣ, x ^ n - 1 = (p : R) ^ padicValNat p n * (x - 1) * u := by
  set s : R := ∑ i ∈ Finset.range (n.divMaxPow p), x ^ i
  obtain ⟨j, hj, hpow'⟩ := exists_one_add_mul_pow_prime_pow_eq_of_mem_jacobson hp hv hdvd s
    (padicValNat p n)
  have hx : x - 1 ∈ Ring.jacobson R := by
    obtain ⟨b, hb⟩ := hdvd
    exact Ring.isRadical_jacobson R ⟨p, hb ▸ Ideal.mul_mem_right b _ (Ideal.mul_mem_left _ _ hv)⟩
  have hs : IsUnit s := isUnit_geom_sum_of_sub_one_mem_jacobson hx hm
  have hunit : IsUnit (s + j) := (Ring.isUnit_add_iff_of_mem_jacobson hj).mpr hs
  refine ⟨hunit.unit, ?_⟩
  have hpow : x ^ n = (1 + (x - 1) * s) ^ p ^ padicValNat p n := by
    rw [mul_geom_sum, add_sub_cancel, ← pow_mul, Nat.divMaxPow_mul_pow_padicValNat]
  rw [hpow, hpow', add_sub_cancel_left]
  simp only [IsUnit.unit_spec]

/-- **Lifting the exponent (`Associated` form).** Under the hypotheses of
`exists_pow_sub_one_eq_mul_unit`, `x ^ n - 1` is associated to
`p ^ padicValNat p n * (x - 1)`. -/
theorem associated_pow_sub_one {p n : ℕ} (hp : p.Prime) {x v : R}
    (hv : v ∈ Ring.jacobson R) (hdvd : (p : R) * (x - 1) * v ∣ (x - 1) ^ p)
    (hm : IsUnit ((n.divMaxPow p : ℕ) : R)) :
    Associated (x ^ n - 1) ((p : R) ^ padicValNat p n * (x - 1)) := by
  obtain ⟨u, hu⟩ := exists_pow_sub_one_eq_mul_unit hp hv hdvd hm
  exact hu ▸ (associated_mul_unit_right _ _ u.isUnit).symm

/-- **Lifting the exponent along a surjective ring homomorphism (`Associated` form).** Let `p` be
prime, `f : A →+* R` a surjective ring homomorphism, `v ∈ Ring.jacobson A`, and
`p * f (x - 1) * f v ∣ f (x - 1) ^ p`. If `n.divMaxPow p` is a unit in `A`, then
`f (x ^ n - 1)` is associated to `p ^ padicValNat p n * f (x - 1)` in `R`. -/
theorem associated_map_pow_sub_one {A : Type*} [CommRing A] {f : A →+* R}
    (hf : Function.Surjective f) {p n : ℕ} (hp : p.Prime) {x v : A}
    (hv : v ∈ Ring.jacobson A) (hdvd : (p : R) * f (x - 1) * f v ∣ f (x - 1) ^ p)
    (hm : IsUnit ((n.divMaxPow p : ℕ) : A)) :
    Associated (f (x ^ n - 1)) ((p : R) ^ padicValNat p n * f (x - 1)) := by
  have hfv : f v ∈ Ring.jacobson R := by
    rw [← Ideal.jacobson_bot, ← Ideal.mem_comap, Ideal.comap_jacobson_of_surjective hf]
    exact Ideal.ringJacobson_le_jacobson hv
  have hdvd' : (p : R) * (f x - 1) * f v ∣ (f x - 1) ^ p := by simpa using hdvd
  have hm' : IsUnit ((n.divMaxPow p : ℕ) : R) := by simpa using hm.map f
  simpa using associated_pow_sub_one hp hfv hdvd' hm'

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

end CommRing

end TauCeti
