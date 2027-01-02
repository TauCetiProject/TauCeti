/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.KoszulComplex.CompletedWeights

/-!
# Annihilation for nonintegral toric weights

A signed weight with denominator `p^(k+1)` gives the eigenvalue `z^m - 1` for the
difference operator, where `z^(p^k) = ζ` and `ζ^p = 1`. If the weight is not integral,
the eigenvalue divides `ζ - 1`: modulo the eigenvalue the order of `z` drops to a
divisor of `p^k`. This argument needs neither a domain nor a primitive root.

The estimate is uniform across all levels in the completed sum of weight complexes.
-/

public section

open CochainComplex

universe v u

namespace TauCeti

variable {R : Type u} [CommRing R] {p k : ℕ} {ζ z : Rˣ}

/-- A nonintegral signed exponent gives the required cyclotomic divisor. -/
theorem zpow_sub_one_dvd_of_prime_pow (hp : p.Prime) (hζ : ζ ^ p = 1)
    (hz : z ^ (p ^ k) = ζ) {m : ℤ} (hm : ¬ (p : ℤ) ^ (k + 1) ∣ m) :
    (↑(z ^ m) : R) - 1 ∣ (ζ : R) - 1 := by
  let I : Ideal R := Ideal.span {(↑(z ^ m) : R) - 1}
  let q := Units.map (Ideal.Quotient.mk I).toMonoidHom
  have h (a : Rˣ) : q a = 1 ↔ (a : R) - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero, Units.ext_iff]
    rfl
  have he : orderOf (q z) ∣ p ^ (k + 1) := by
    rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, pow_succ, pow_mul, hz, hζ, map_one]
  obtain ⟨r, hr, heq⟩ := (Nat.dvd_prime_pow hp).mp he
  have hr' : r ≤ k := by
    by_contra! hlt
    have he' : (orderOf (q z) : ℤ) ∣ m := by
      rw [orderOf_dvd_iff_zpow_eq_one, ← map_zpow, h]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [heq, show r = k + 1 by omega, Nat.cast_pow] at he'
    exact hm he'
  apply Ideal.mem_span_singleton.mp
  rw [← h, ← hz, map_pow, ← orderOf_dvd_iff_pow_eq_one, heq]
  exact pow_dvd_pow p hr'

variable {J ι M : Type v} [LinearOrder ι] [AddCommGroup M] [Module R M]
  {u : J → ι → Rˣ} {d : J → ι → ℕ} {m : J → ι → ℤ}
  (hp : p.Prime) (hζ : ζ ^ p = 1) (hu : ∀ j i, u j i ^ (p ^ d j i) = ζ)
  (hm : ∀ j, ∃ i, ¬ (p : ℤ) ^ (d j i + 1) ∣ m j i)

include hp hζ hu hm

/-- Uniform annihilation on cohomology, allowing a different denominator in each
coordinate and each weight, and completion along an arbitrary ideal. -/
theorem smul_homology_completedCyclotomicWeights_eq_zero (I : Ideal R) (n : ℤ)
    (x : (completedCoproduct I (fun j ↦ scalarWeightComplex
      (fun j i ↦ (↑(u j i ^ m j i) : R) - 1) j M)).homology n) : ((ζ : R) - 1) • x = 0 := by
  choose idx hidx using hm
  exact smul_homology_completedScalarWeights_eq_zero idx
    (fun j ↦ zpow_sub_one_dvd_of_prime_pow hp hζ (hu j (idx j)) (hidx j)) I n x

/-- All nonintegral weights disappear after décalage of their completed sum. -/
theorem exactAt_principalDecalage_completedCyclotomicWeights
    (hM : IsSMulRegular M ((ζ : R) - 1)) (n : ℤ) :
    ((completedCoproduct (Ideal.span {(ζ : R) - 1}) (fun j ↦ scalarWeightComplex
      (fun j i ↦ (↑(u j i ^ m j i) : R) - 1) j M)).principalDecalage ((ζ : R) - 1)
        (isSMulRegular_completedCoproduct_X
          (fun _ ↦ isSMulRegular_koszulCochainComplex_X _ _ hM))).ExactAt n := by
  choose idx hidx using hm
  exact exactAt_principalDecalage_completedScalarWeights idx
    (fun j ↦ zpow_sub_one_dvd_of_prime_pow hp hζ (hu j (idx j)) (hidx j)) hM n

end TauCeti
