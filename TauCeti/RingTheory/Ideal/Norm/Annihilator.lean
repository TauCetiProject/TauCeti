/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.Ideal.Norm.FittingIdeal

/-!
# The absolute norm of the annihilator of a finite module

Over an infinite Dedekind domain, the norm of the annihilator of a finite module divides
its cardinality. For a quotient of two nested lattices this bounds the norm of the ideal
that carries the larger lattice into the smaller one by the lattice index.
-/

public section

/-- The absolute norm of the annihilator of a module over an infinite Dedekind domain divides
its cardinality. For infinite modules the cardinality is zero by the convention for `Nat.card`. -/
theorem Module.absNorm_annihilator_dvd_natCard (R : Type*) (M : Type*)
    [CommRing R] [IsDedekindDomain R] [Infinite R] [AddCommGroup M] [Module R M] :
    (Module.annihilator R M).absNorm ∣ Nat.card M := by
  rcases finite_or_infinite M with hM | hM
  · rw [← TauCeti.absNorm_fittingIdeal_zero_eq_natCard (R := R) (M := M)]
    exact Ideal.absNorm_dvd_absNorm_of_le TauCeti.fittingIdeal_zero_le_annihilator
  · rw [Nat.card_eq_zero_of_infinite]
    exact dvd_zero _
