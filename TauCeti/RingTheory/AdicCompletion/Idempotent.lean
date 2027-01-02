/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Idempotents
import TauCeti.Algebra.Ring.Idempotent.Pair
import TauCeti.RingTheory.AdicCompletion.CompleteFiltration
import TauCeti.RingTheory.FilteredAlgebra.Idempotent

/-!
# Lifting idempotents in adically complete algebras

Let `R` be a commutative ring, `I` an ideal of `R`, and `S` an `R`-algebra, possibly
noncommutative, that is `I`-adically complete as an `R`-module. Every element idempotent modulo
`I • S` is congruent modulo `I • S` to an idempotent of `S`. Consequently, idempotents lift along
any ring homomorphism `f : S →+* T` whose kernel is `I • S`: every idempotent of `T` in the range of
`f` is the image of an idempotent of `S`.

Mathlib lifts idempotents along a ring homomorphism whose kernel is nil
(`exists_isIdempotentElem_eq_of_ker_isNilpotent`), which covers a quotient by a nilpotent ideal.
The kernel `I • S` is not nil in general, for instance `p • ℤ_p[G]` in the group algebra of a
finite group over `ℤ_p`, and completeness replaces nilpotence. For commutative `S` the statement
also follows from Hensel's lemma (`TauCeti.HenselianRing.exists_isIdempotentElem_sub_mem`); the
point here is that `S` may be noncommutative, such as a matrix algebra or the endomorphism ring
of a module.

The proof applies `TauCeti.AlgFiltration.exists_isIdempotentElem_sub_mem_of_mul_eq`, a Newton
iteration in a ring which is complete for a filtration by two-sided ideals, to the filtration of `S`
by the powers of the extended ideal `I S`. For idempotents `c` and `d`, the lift of an element of
the corner `cSd` can be chosen in `cSd`.

## Main results

* `IsHausdorff.eq_zero_of_isIdempotentElem_of_mem`: an idempotent in `I • S` vanishes when `S` is
  `I`-adically Hausdorff.
* `IsHausdorff.eq_of_isIdempotentElem_of_sub_mem_radical`: for commutative `S`, two idempotents
  congruent modulo the radical of `I S` are equal.

* `IsAdicComplete.exists_isIdempotentElem_sub_mem_of_mul_eq`: an element `x₀` idempotent modulo
  `I • S` is congruent to an idempotent `e` of `S` such that `c * e = e` and `e * d = e` for given
  `c` and `d` with `c * x₀ = x₀` and `x₀ * d = x₀`; for idempotent `c = d`, the lift of an element
  of the corner ring `cSc` lies in `cSc`.
* `IsAdicComplete.exists_isIdempotentElem_sub_mem`: an element idempotent modulo `I • S` is
  congruent to an idempotent of `S`.
* `IsAdicComplete.exists_isIdempotentElem_eq`: idempotents lift along a ring homomorphism
  with kernel `I • S` out of an `I`-adically complete `R`-algebra `S`.

## References

* C. W. Curtis, I. Reiner, *Methods of Representation Theory, Vol. I*, §6.
* T. Y. Lam, *A First Course in Noncommutative Rings*, §21.
-/

public section

/-- **An idempotent in `I • S` vanishes** when the algebra `S` is `I`-adically Hausdorff. -/
theorem IsHausdorff.eq_zero_of_isIdempotentElem_of_mem {R S : Type*} [CommRing R] [Ring S]
    [Algebra R S] (I : Ideal R) [IsHausdorff I S] {e : S} (he : IsIdempotentElem e)
    (h : e ∈ I • (⊤ : Submodule R S)) : e = 0 := by
  refine IsHausdorff.haus' (I := I) e fun n ↦ SModEq.zero.mpr ?_
  rcases n with _ | n
  · simp [Ideal.map_top]
  rw [← he.pow_succ_eq n, ← Ideal.mem_map_algebraMap_iff, Ideal.map_algebraMap_pow]
  exact Ideal.pow_mem_pow ((Ideal.mem_map_algebraMap_iff _).mpr h) _

/-- **Idempotents congruent modulo the radical of `I S` are equal** when the commutative algebra
`S` is `I`-adically Hausdorff. Equivalently, idempotents that agree modulo every prime ideal over
`I S` are equal. Compare `IsIdempotentElem.eq_of_commute_of_sub_mem_jacobson`, which asks the
difference to lie in the Jacobson radical instead; here only Hausdorffness is assumed. -/
theorem IsHausdorff.eq_of_isIdempotentElem_of_sub_mem_radical {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (I : Ideal R) [IsHausdorff I S] {e e' : S}
    (he : IsIdempotentElem e) (he' : IsIdempotentElem e')
    (h : e - e' ∈ (I.map (algebraMap R S)).radical) : e = e' := by
  refine (he.map_inj_of_commute (Ideal.Quotient.mk (I.map (algebraMap R S)).radical)
    ?_ he' (.all _ _)).mp (Ideal.Quotient.eq.mpr h)
  intro z hz h0
  obtain ⟨m, hm⟩ := Ideal.Quotient.eq_zero_iff_mem.mp h0
  apply eq_zero_of_isIdempotentElem_of_mem I hz
  rw [← Ideal.mem_map_algebraMap_iff, ← hz.pow_succ_eq m, pow_succ]
  exact Ideal.mul_mem_right _ _ hm

namespace IsAdicComplete

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S] (I : Ideal R)

/-- The first step of the filtration by the powers of the extended ideal `I S` is `I • S`. -/
private theorem mem_algFiltration_ideal_one_iff {x : S} :
    x ∈ (I.map (algebraMap R S)).algFiltration.ideal 1 ↔ x ∈ I • (⊤ : Submodule R S) := by
  rw [Ideal.algFiltration_ideal, Submodule.pow_one, Ideal.mem_map_algebraMap_iff]

/-- An element of an `I`-adically complete, possibly noncommutative `R`-algebra that is
idempotent modulo `I • S` is congruent modulo `I • S` to an idempotent `e`, which for given `c`
and `d` with `c * x₀ = x₀` and `x₀ * d = x₀` satisfies `c * e = e` and `e * d = e`. For an
idempotent `c = d` these equations say that `x₀` and `e` lie in the corner ring `cSc`. -/
theorem exists_isIdempotentElem_sub_mem_of_mul_eq [IsAdicComplete I S] {x₀ c d : S}
    (hx₀ : x₀ * x₀ - x₀ ∈ I • (⊤ : Submodule R S)) (hc : c * x₀ = x₀) (hd : x₀ * d = x₀) :
    ∃ e : S, IsIdempotentElem e ∧ e - x₀ ∈ I • (⊤ : Submodule R S) ∧ c * e = e ∧ e * d = e := by
  simpa only [mem_algFiltration_ideal_one_iff] using
    TauCeti.AlgFiltration.exists_isIdempotentElem_sub_mem_of_mul_eq
      (Ideal.isCompleteFiltration_algFiltration_map (A := S) I)
      ((mem_algFiltration_ideal_one_iff I).2 hx₀) hc hd

/-- An element of an `I`-adically complete, possibly noncommutative `R`-algebra that is
idempotent modulo `I • S` is congruent modulo `I • S` to an idempotent. -/
theorem exists_isIdempotentElem_sub_mem [IsAdicComplete I S] {x₀ : S}
    (hx₀ : x₀ * x₀ - x₀ ∈ I • (⊤ : Submodule R S)) :
    ∃ e : S, IsIdempotentElem e ∧ e - x₀ ∈ I • (⊤ : Submodule R S) :=
  (exists_isIdempotentElem_sub_mem_of_mul_eq I hx₀ (one_mul x₀) (mul_one x₀)).imp
    fun _ h ↦ ⟨h.1, h.2.1⟩

/-- **Idempotents lift modulo `I • S` in an `I`-adically complete algebra.** Let `S` be an
`R`-algebra, possibly noncommutative, which is `I`-adically complete as an `R`-module, and let
`f : S →+* T` be a ring homomorphism whose kernel is `I • S`. Every idempotent of `T` in the range
of `f` is the image of an idempotent of `S`. The target `T` need not be associative.

This is the complete analogue of `exists_isIdempotentElem_eq_of_ker_isNilpotent`, which asks the
kernel to be nil instead. -/
theorem exists_isIdempotentElem_eq [IsAdicComplete I S] {T : Type*} [NonAssocRing T]
    (f : S →+* T) (hf : ∀ x, f x = 0 ↔ x ∈ I • (⊤ : Submodule R S)) {e : T} (he : e ∈ f.range)
    (he' : IsIdempotentElem e) : ∃ e' : S, IsIdempotentElem e' ∧ f e' = e := by
  refine TauCeti.AlgFiltration.exists_isIdempotentElem_eq
    (Ideal.isCompleteFiltration_algFiltration_map (A := S) I) (m := 1) f (fun x ↦ ?_) he he'
  rw [hf, mem_algFiltration_ideal_one_iff]

end IsAdicComplete
