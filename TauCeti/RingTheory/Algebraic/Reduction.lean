/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.Algebraic.Basic
import TauCeti.RingTheory.Ideal.Height

/-!
# Polynomial relations surviving reduction

For an algebraic element in a domain extending the coefficient ring, the prime ideal of
relations cannot be contained in an extended ideal of height at most one. This gives a
relation with nonzero reduction. In a one-dimensional Noetherian local domain the height
bound holds for the extension of the maximal ideal by `Polynomial.height_map_C`.

Adapted under Apache 2.0 from the GromovWitten contributors’ B1 argument in
[`Algebra/TameFactorization.lean`](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/Algebra/TameFactorization.lean#L530-L677).
Here we use the height of the evaluation kernel in place of the source length argument.
-/

public section

open Polynomial

/-- An algebraic element in a domain faithful over `R` has an annihilating polynomial
with a coefficient outside `I` whenever the extension of `I` to `R[X]` has height at most one.
In particular, this applies to fractions over a one-dimensional Noetherian local domain
and reduction modulo its maximal ideal. -/
theorem IsAlgebraic.exists_aeval_eq_zero_and_map_ne_zero_of_height_le_one
    {R S : Type*} [CommRing R] [Ring S] [NoZeroDivisors S] [Algebra R S] [FaithfulSMul R S]
    {x : S} (hx : IsAlgebraic R x) {I : Ideal R} (hI : (I.map C).height ≤ 1) :
    ∃ p : R[X], aeval x p = 0 ∧ p.map (Ideal.Quotient.mk I) ≠ 0 := by
  have hinj : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective R S
  have : Nontrivial R := hx.nontrivial
  have : Nontrivial S := hinj.nontrivial
  have : IsDomain S := NoZeroDivisors.to_isDomain S
  have : IsDomain R := hinj.isDomain _
  let P := RingHom.ker (aeval (R := R) x : R[X] →+* S)
  have : P.IsPrime := RingHom.ker_isPrime _
  have memP (q : R[X]) : q ∈ P ↔ aeval x q = 0 := by
    unfold P
    rw [RingHom.mem_ker, AlgHom.coe_toRingHom]
  have hP : P ≠ ⊥ := fun h ↦ (transcendental_iff_ker_eq_bot (R := R) (x := x)).mpr h hx
  by_contra! h
  have hle : P ≤ I.map C := by
    rw [← Ideal.mk_ker (I := I), ← ker_mapRingHom]
    intro q hq
    rw [RingHom.mem_ker, coe_mapRingHom]
    exact h q ((memP q).mp hq)
  have heq := Ideal.eq_of_le_of_height_le_one
    (by simpa only [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] using hP)
    hle hI
  have hbot : I = ⊥ := by
    refine eq_bot_iff.mpr fun r hr ↦ ?_
    have hr' : C r ∈ P := heq.symm ▸ Ideal.mem_map_of_mem C hr
    rw [memP] at hr'
    apply Ideal.mem_bot.mpr
    exact (map_eq_zero_iff _ hinj).mp (by rwa [aeval_C] at hr')
  exact hP (by rw [heq, hbot, Ideal.map_bot])
