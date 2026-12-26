/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# Adic completions at a principal ideal

Let `t` be an element of a commutative ring `R`, and let `S` be the `(t)`-adic completion of `R`.
Every element of `S` is a sum of an element of `R` and a multiple of `t ^ n`, and a divisor of a
power of `t` divides an element of `R` in `S` if and only if it does so in `R`. It follows that
the completion inherits total divisibility and perfectness from `R`, for every `t` and without
finiteness of `R`.

## Main results

* `AdicCompletion.algebraMap_dvd_algebraMap_iff`: divisibility by a divisor of a power of `t` is
  the same in `R` and in `S`.
* `AdicCompletion.exists_associated_algebraMap`: if divisibility in `R` is total, every nonzero
  element of `S` is associated to an element of `R`.
* `AdicCompletion.preValuationRing_span_singleton`: if divisibility in `R` is total, so it is in
  `S`.
* `AdicCompletion.perfectRing_span_singleton`: the completion of a perfect ring of prime
  characteristic is perfect.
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

section PreValuationRing

variable [PreValuationRing R]

/-- If divisibility in `R` is total, every nonzero element of the `(t)`-adic completion of `R` is
associated to an element of `R`. -/
theorem exists_associated_algebraMap {x : AdicCompletion (span {t}) R} (hx : x ≠ 0) :
    ∃ a : R, Associated (algebraMap R _ a) x := by
  obtain ⟨n, hn⟩ : ∃ n, ¬algebraMap R (AdicCompletion (span {t}) R) t ^ n ∣ x := by
    by_contra! h
    exact hx (IsHausdorff.eq_zero_of_forall_pow_dvd (algebraMap R _ t) h)
  obtain ⟨a, s, hs⟩ := exists_algebraMap_pow_dvd_sub x (n + 1)
  obtain ⟨c, hc | hc⟩ := PreValuationRing.cond a (t ^ n)
  · have hu : IsUnit (algebraMap R (AdicCompletion (span {t}) R) t * (algebraMap R _ c * s) + 1) :=
      Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson _ (mem_span_singleton_self _)) _
    refine ⟨a, hu.unit, ?_⟩
    have hc' := congrArg (algebraMap R (AdicCompletion (span {t}) R)) hc
    rw [map_mul, map_pow] at hc'
    rw [IsUnit.unit_spec]
    linear_combination -hs + algebraMap R (AdicCompletion (span {t}) R) t * s * hc'
  · refine (hn ?_).elim
    have h₁ : algebraMap R (AdicCompletion (span {t}) R) t ^ n ∣ algebraMap R _ a :=
      algebraMap_pow_dvd_algebraMap_iff.mpr ⟨c, hc.symm⟩
    have h₂ : algebraMap R (AdicCompletion (span {t}) R) t ^ n ∣ x - algebraMap R _ a :=
      (pow_dvd_pow _ n.le_succ).trans ⟨s, hs⟩
    simpa using dvd_add h₂ h₁

/-- If divisibility in `R` is total, then it is total in the `(t)`-adic completion of `R`. -/
instance preValuationRing_span_singleton : PreValuationRing (AdicCompletion (span {t}) R) where
  cond' x y := by
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, .inr (mul_zero y)⟩
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, .inl (mul_zero x)⟩
    obtain ⟨a, ha⟩ := exists_associated_algebraMap hx
    obtain ⟨b, hb⟩ := exists_associated_algebraMap hy
    obtain ⟨c, hc | hc⟩ := PreValuationRing.cond a b
    · obtain ⟨d, hd⟩ := (ha.dvd_iff_dvd_left.mp
        ((map_dvd (algebraMap R (AdicCompletion (span {t}) R)) ⟨c, hc.symm⟩))).trans hb.dvd
      exact ⟨d, .inl hd.symm⟩
    · obtain ⟨d, hd⟩ := (hb.dvd_iff_dvd_left.mp
        ((map_dvd (algebraMap R (AdicCompletion (span {t}) R)) ⟨c, hc.symm⟩))).trans ha.dvd
      exact ⟨d, .inr hd.symm⟩

end PreValuationRing

section PerfectRing

private theorem pow_dvd_of_pow_mul_dvd_pow (p : ℕ) [ExpChar R p] [PerfectRing R p] {d : R} {n : ℕ}
    (h : t ^ (p * n) ∣ d ^ p) : t ^ n ∣ d :=
  (map_dvd_iff (frobeniusEquiv R p)).mp (by
    simpa only [frobeniusEquiv_def, ← pow_mul, mul_comm n p] using h)

/-- The `(t)`-adic completion of a perfect ring of characteristic `p` is reduced. -/
theorem isReduced_span_singleton (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing R p] :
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
  have h₁ := algebraMap_pow_dvd_algebraMap_iff.mpr
    (pow_dvd_of_pow_mul_dvd_pow p (algebraMap_pow_dvd_algebraMap_iff.mp h))
  simpa using dvd_add ((pow_dvd_pow _ hn).trans ha) h₁

/-- The `(t)`-adic completion of a perfect ring of characteristic `p` is perfect. -/
theorem perfectRing_span_singleton (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing R p] :
    PerfectRing (AdicCompletion (span {t}) R) p := by
  rcases subsingleton_or_nontrivial (AdicCompletion (span {t}) R) with _ | _
  · exact ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨y, Subsingleton.elim _ _⟩⟩⟩
  have := TauCeti.charP_of_ringHom_of_prime
    (algebraMap R (AdicCompletion (span {t}) R)) p
  have hp : p.Prime := Fact.out
  have := isReduced_span_singleton (t := t) p
  refine PerfectRing.ofSurjective _ p fun x ↦ ?_
  have hle (n : ℕ) : n ≤ p * n := Nat.le_mul_of_pos_left n hp.pos
  -- the roots `b n` of approximations of `x` modulo `t ^ (p * n)` converge to a root of `x`
  choose a ha using fun n ↦ exists_algebraMap_pow_dvd_sub x (p * n)
  choose b hb using fun n ↦ surjective_frobenius R p (a n)
  simp only [frobenius_def] at hb
  obtain ⟨y, hy⟩ := IsPrecomplete.prec
    (I := span {algebraMap R (AdicCompletion (span {t}) R) t}) inferInstance
    (f := fun n ↦ algebraMap R (AdicCompletion (span {t}) R) (b n)) fun {m n} hmn ↦ by
      rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton, ← map_sub,
        algebraMap_pow_dvd_algebraMap_iff]
      refine pow_dvd_of_pow_mul_dvd_pow p ?_
      rw [sub_pow_char, hb, hb, ← algebraMap_pow_dvd_algebraMap_iff, map_sub]
      simpa using dvd_sub ((pow_dvd_pow _ (Nat.mul_le_mul_left p hmn)).trans (ha n)) (ha m)
  refine ⟨y, sub_eq_zero.mp (IsHausdorff.eq_zero_of_forall_pow_dvd (algebraMap R _ t) fun n ↦ ?_)⟩
  have hn := hy n
  rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton] at hn
  have h₁ := hn.trans (dvd_pow_self _ hp.ne_zero)
  rw [sub_pow_char, ← map_pow (algebraMap R _) (b n), hb] at h₁
  rw [frobenius_def]
  have h₂ := dvd_add h₁ ((pow_dvd_pow _ (hle n)).trans (ha n))
  rw [← dvd_neg]
  convert h₂ using 1
  ring

end PerfectRing

end AdicCompletion
