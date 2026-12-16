/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.Algebra.Ring.Semireal
import TauCeti.Algebra.Ring.SumsOfSquares

/-!
# Localizations of formally real rings

A localization of a formally real commutative ring is formally real: a relation
`a ^ 2 + ∑ i, qᵢ ^ 2 = 0` in the localization becomes, after multiplication by the square of a
common denominator, the image of such a relation in the ring, up to one more denominator.
Conversely a ring is formally real if its total ring of fractions is, so a domain is formally real
exactly when its fraction field is.

## Main results

* `IsLocalization.isFormallyReal`: a localization of a formally real ring is formally real.
* `IsFractionRing.isFormallyReal_iff`: a ring is formally real exactly when its total ring of
  fractions is.
-/

public section

/-- A localization of a formally real commutative semiring is formally real. -/
theorem IsLocalization.isFormallyReal {R : Type*} [CommSemiring R] [IsFormallyReal R]
    (M : Submonoid R) (S : Type*) [CommSemiring S] [Algebra R S] [IsLocalization M S] :
    IsFormallyReal S := by
  refine .of_eq_zero_of_mul_self_add fun {s a} hs h ↦ ?_
  obtain ⟨m, q, rfl⟩ := TauCeti.isSumSq_iff_exists_eq_sum_sq.1 hs
  -- Clear a common denominator `d` of `a` and the `q i`.
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite M (Fin.cons a q : _ → S)
  choose r hr using hd
  have hsum : algebraMap R S (∑ i, r i ^ 2) = algebraMap R S 0 := by
    have hcons : ∑ i, (Fin.cons a q : _ → S) i ^ 2 = 0 := by
      rw [Fin.sum_univ_succ, ← h, sq]
      simp only [Fin.cons_zero, Fin.cons_succ]
    simp only [map_sum, map_pow, hr, Algebra.smul_def, mul_pow, ← Finset.mul_sum, hcons, mul_zero,
      map_zero]
  obtain ⟨e, he⟩ := (IsLocalization.eq_iff_exists M S).1 hsum
  -- The relation holds in `R` after multiplication by `e ^ 2`.
  have hR : (e * r 0) * (e * r 0) + ∑ i : Fin m, (e * r i.succ) * (e * r i.succ) = 0 := by
    have := congrArg ((e : R) * ·) he
    simp only [mul_zero, Fin.sum_univ_succ, mul_add, Finset.mul_sum] at this
    rw [← this]
    exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun i _ ↦ by ring)
  have h0 := IsFormallyReal.eq_zero_of_mul_self_eq_zero <|
    IsFormallyReal.eq_zero_of_add_right (.mul_self _) (.sum_mul_self _ _) hR
  have h1 : algebraMap R S (r 0) = 0 := (IsLocalization.map_eq_zero_iff M S _).2 ⟨e, h0⟩
  rw [hr, Fin.cons_zero, Algebra.smul_def] at h1
  exact (IsLocalization.map_units S d).mul_right_eq_zero.1 h1

/-- A commutative semiring is formally real exactly when its total semiring of fractions is; in
particular a domain is formally real exactly when its fraction field is. -/
theorem IsFractionRing.isFormallyReal_iff (R K : Type*) [CommSemiring R] [CommSemiring K]
    [Algebra R K] [IsFractionRing R K] : IsFormallyReal R ↔ IsFormallyReal K := by
  refine ⟨fun _ ↦ IsLocalization.isFormallyReal (nonZeroDivisors R) K, fun _ ↦
    .of_eq_zero_of_mul_self_add fun {s a} hs h ↦ ?_⟩
  have ha : algebraMap R K a = 0 := IsFormallyReal.eq_zero_of_mul_self_eq_zero <|
    IsFormallyReal.eq_zero_of_add_right (.mul_self _) (hs.map (algebraMap R K)) <| by
      rw [← map_mul, ← map_add, h, map_zero]
  obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff (nonZeroDivisors R) K a).1 ha
  exact (mul_left_mem_nonZeroDivisors_eq_zero_iff c.property).1 hc
