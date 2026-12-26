/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.AdicCompletion.Algebra
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Frobenius
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.Perfect.Basic

/-!
# Adic completions at a principal ideal

Let `t` be an element of a commutative ring `R`, and let `S` be the `(t)`-adic completion of `R`.
Every element of `S` is a sum of an element of `R` and a multiple of `t ^ n`, and a divisor of a
power of `t` divides an element of `R` in `S` if and only if it does so in `R`. It follows that
the completion inherits perfectness from `R`, for every `t` and without finiteness of `R`. That it
also inherits total divisibility is in `TauCeti.RingTheory.AdicCompletion.ValuationRing`.

## Main results

* `AdicCompletion.algebraMap_dvd_algebraMap_iff`: divisibility by a divisor of a power of `t` is
  the same in `R` and in `S`.
* `AdicCompletion.perfectRing_span_singleton`: the completion of a perfect ring of prime
  characteristic is perfect, hence reduced.
-/

public section

open Ideal

namespace AdicCompletion

variable {R : Type*} [CommRing R] {t : R}

/-- Every element of the `(t)`-adic completion is congruent to an element of `R` modulo `t ^ n`. -/
theorem exists_algebraMap_pow_dvd_sub (x : AdicCompletion (span {t}) R) (n : ℕ) :
    ∃ a : R, algebraMap R (AdicCompletion (span {t}) R) t ^ n ∣ x - algebraMap R _ a := by
  simpa only [span_singleton_pow, map_span, Set.image_singleton, map_pow, mem_span_singleton]
    using exists_sub_algebraMap_mem_map_pow (Submodule.fg_span_singleton t) n x

/-- If `a` divides a power of `t`, then it divides an element of `R` in the `(t)`-adic completion if
and only if it does so in `R`. -/
theorem algebraMap_dvd_algebraMap_iff {a b : R} (ha : ∃ n : ℕ, a ∣ t ^ n) :
    algebraMap R (AdicCompletion (span {t}) R) a ∣ algebraMap R _ b ↔ a ∣ b := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, map_dvd _⟩
  obtain ⟨n, hn⟩ := ha
  obtain ⟨c, hc⟩ := exists_algebraMap_pow_dvd_sub s n
  have h : t ^ n ∣ b - a * c := by
    rw [← algebraMap_pow_dvd_algebraMap_iff, map_sub, map_mul, hs, ← mul_sub]
    exact hc.mul_left _
  simpa using dvd_add (hn.trans h) (dvd_mul_right a c)

section PerfectRing

/-- The `(t)`-adic completion of a perfect ring of characteristic `p` is reduced. -/
private theorem isReduced_span_singleton (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing R p] :
    IsReduced (AdicCompletion (span {t}) R) := by
  rcases subsingleton_or_nontrivial (AdicCompletion (span {t}) R) with _ | _
  · infer_instance
  have := TauCeti.charP_of_ringHom_of_prime
    (algebraMap R (AdicCompletion (span {t}) R)) p
  have hp : p.Prime := Fact.out
  rw [isReduced_iff_pow_one_lt p hp.one_lt]
  refine fun x hx ↦ IsHausdorff.eq_zero_of_forall_pow_dvd (algebraMap R _ t) fun n ↦ ?_
  have hn : n ≤ p * n := Nat.le_mul_of_pos_left n hp.pos
  obtain ⟨a, ha⟩ := exists_algebraMap_pow_dvd_sub x (p * n)
  have h : algebraMap R (AdicCompletion (span {t}) R) t ^ (p * n) ∣ algebraMap R _ (a ^ p) := by
    have := ha.trans (dvd_pow_self _ hp.ne_zero)
    rwa [sub_pow_char, hx, zero_sub, dvd_neg, ← map_pow] at this
  rw [algebraMap_pow_dvd_algebraMap_iff, mul_comm, pow_mul, PerfectRing.pow_dvd_pow_iff] at h
  have h₁ := algebraMap_pow_dvd_algebraMap_iff.mpr h
  simpa using dvd_add ((pow_dvd_pow _ hn).trans ha) h₁

/-- The `(t)`-adic completion of a perfect ring of characteristic `p` is perfect. -/
theorem perfectRing_span_singleton (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing R p] :
    PerfectRing (AdicCompletion (span {t}) R) p := by
  rcases subsingleton_or_nontrivial (AdicCompletion (span {t}) R) with _ | _
  · exact ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨y, Subsingleton.elim _ _⟩⟩⟩
  have := TauCeti.charP_of_ringHom_of_prime
    (algebraMap R (AdicCompletion (span {t}) R)) p
  have := isReduced_span_singleton (t := t) p
  refine PerfectRing.ofSurjective _ p fun x ↦ ?_
  -- a root of `x` modulo `t ^ p` can be improved to a root modulo `t * p`, and `p = 0`
  have hroot (x : AdicCompletion (span {t}) R) :
      ∃ y, algebraMap R (AdicCompletion (span {t}) R) t ^ p ∣ x - y ^ p := by
    obtain ⟨a, ha⟩ := exists_algebraMap_pow_dvd_sub x p
    obtain ⟨b, hb⟩ := surjective_frobenius R p a
    rw [frobenius_def] at hb
    exact ⟨algebraMap R _ b, by rwa [← map_pow (algebraMap R _) b, hb]⟩
  obtain ⟨y, hy⟩ := TauCeti.exists_mul_dvd_sub_pow hroot x
  rw [CharP.cast_eq_zero, mul_zero, zero_dvd_iff, sub_eq_zero] at hy
  exact ⟨y, by rw [frobenius_def, hy]⟩

end PerfectRing

end AdicCompletion
