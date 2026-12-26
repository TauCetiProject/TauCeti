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
# Perfectness of adic completions at a principal ideal

Let `t` be an element of a perfect commutative ring `R` of prime characteristic, and let `S` be the
`(t)`-adic completion of `R`. This file shows that `S` is perfect, for every `t` and without
finiteness of `R`.

## Main results

* `AdicCompletion.perfectRing_span_singleton`: the completion of a perfect ring of prime
  characteristic is perfect, hence reduced.
-/

public section

open Ideal

namespace AdicCompletion

variable {R : Type*} [CommRing R] {t : R}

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
