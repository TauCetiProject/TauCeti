/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.Algebra.Ring.Semireal
import TauCeti.Algebra.Ring.SumsOfSquares
import TauCeti.RingTheory.Localization.SumsOfSquares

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
  have hcons : algebraMap R S 0 = ∑ i, (Fin.cons a q : _ → S) i ^ 2 := by
    rw [Fin.sum_univ_succ, map_zero, ← h, sq]
    simp only [Fin.cons_zero, Fin.cons_succ]
  -- Clear denominators: `r₀ = d a` and `0 = r₀² + ∑ rᵢ²` in `R`.
  obtain ⟨d, hd, r, hr, hsum⟩ := IsLocalization.exists_mul_sq_eq_sum_sq M hcons
  rw [zero_mul, Fin.sum_univ_succ, sq] at hsum
  have h0 := IsFormallyReal.eq_zero_of_mul_self_add (.sum_sq _ _) hsum.symm
  have h1 := hr 0
  rw [h0, map_zero, Fin.cons_zero] at h1
  exact (IsLocalization.map_units S (⟨d, hd⟩ : M)).mul_right_eq_zero.1 h1.symm

/-- A commutative semiring is formally real exactly when its total semiring of fractions is; in
particular a domain is formally real exactly when its fraction field is. -/
theorem IsFractionRing.isFormallyReal_iff (R K : Type*) [CommSemiring R] [CommSemiring K]
    [Algebra R K] [IsFractionRing R K] : IsFormallyReal R ↔ IsFormallyReal K := by
  refine ⟨fun _ ↦ IsLocalization.isFormallyReal (nonZeroDivisors R) K, fun _ ↦
    .of_eq_zero_of_mul_self_add fun {s a} hs h ↦ ?_⟩
  have ha : algebraMap R K a = 0 :=
    IsFormallyReal.eq_zero_of_mul_self_add (hs.map (algebraMap R K)) <| by
      rw [← map_mul, ← map_add, h, map_zero]
  obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff (nonZeroDivisors R) K a).1 ha
  exact (mul_left_mem_nonZeroDivisors_eq_zero_iff c.property).1 hc
