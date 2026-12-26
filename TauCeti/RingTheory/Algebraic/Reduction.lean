/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Ring.Hom.InjSurj
import TauCeti.RingTheory.Ideal.Height

/-!
# Polynomial relations surviving reduction

For an algebraic element in a domain extending the coefficient ring, the prime ideal of
relations cannot be contained in an extended ideal of height at most one. This gives a
relation with nonzero reduction. In a one-dimensional Noetherian local domain the height
bound holds for the extension of the maximal ideal by `Polynomial.height_map_C`.
-/

public section

open Polynomial

/-- An algebraic element in a domain faithful over `R` has an annihilating polynomial
with a coefficient outside `I` whenever the extension of `I` to `R[X]` has height at most one.
In particular, this applies to fractions over a one-dimensional Noetherian local domain
and reduction modulo its maximal ideal. -/
theorem IsAlgebraic.exists_aeval_eq_zero_map_ne_zero_of_height_le_one
    {R S : Type*} [CommRing R] [Ring S] [IsDomain S] [Algebra R S] [FaithfulSMul R S]
    {x : S} (hx : IsAlgebraic R x) {I : Ideal R} (hI : (I.map C).height ≤ 1) :
    ∃ p : R[X], aeval x p = 0 ∧ p.map (Ideal.Quotient.mk I) ≠ 0 := by
  have hinj : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective R S
  have : IsDomain R := hinj.isDomain _
  let P := RingHom.ker (aeval (R := R) x).toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨p, hp, hpx⟩ := hx
  have hP : P ≠ ⊥ := fun h ↦ hp (Ideal.mem_bot.mp (h ▸ (show p ∈ P from hpx)))
  by_contra! h
  have hle : P ≤ I.map C := by
    rw [← Ideal.mk_ker (I := I), ← ker_mapRingHom]
    exact fun q hq ↦ h q hq
  have heq := Ideal.eq_of_le_of_height_le_one
    (by simpa only [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] using hP)
    hle hI
  have hbot : I = ⊥ := by
    refine eq_bot_iff.mpr fun r hr ↦ ?_
    have hr' : C r ∈ P := heq.symm ▸ Ideal.mem_map_of_mem C hr
    change aeval x (C r) = 0 at hr'
    exact (map_eq_zero_iff _ hinj).mp (by rwa [aeval_C] at hr')
  exact hP (by rw [heq, hbot, Ideal.map_bot])
