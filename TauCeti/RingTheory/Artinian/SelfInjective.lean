/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.SelfInjective
public import Mathlib.RingTheory.Artinian.Module

/-!
# Noetherian self-injective commutative rings are artinian

Over a self-injective commutative ring, a finitely generated ideal is its double
annihilator. Consequently, when the ring is noetherian, annihilation reverses and reflects
the order on all ideals. The ascending chain condition therefore gives the descending
chain condition.

For a local ring with finite residue field, `TauCeti.IsLocalRing.finite_of_isArtinianRing`
then proves that the ring is finite.
Thus finite coefficient duality applies to noetherian self-injective local rings with
finite residue field, without an additional finiteness assumption on the ring.

The double-annihilator theorem in `TauCeti.Algebra.Module.Injective.SelfInjective` uses the
Ikeda--Nakayama annihilator criterion for self-injective rings.

## References

* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189,
  Springer (1999), §15, especially Theorem 15.1, for the quasi-Frobenius theorem and
  its double-annihilator argument.
-/

public section

namespace TauCeti

/-- A noetherian self-injective commutative ring is artinian. -/
theorem isArtinianRing_of_injective (R : Type*) [CommRing R] [IsNoetherianRing R]
    [Module.Injective R R] : IsArtinianRing R := by
  have hanti : Antitone (fun I : Ideal R ↦ I.annihilator) :=
    fun _ _ h ↦ Submodule.annihilator_mono h
  have hinj : Function.Injective (fun I : Ideal R ↦ I.annihilator) :=
    Function.LeftInverse.injective fun I ↦
      I.annihilator_annihilator_of_fg (IsNoetherian.noetherian _)
  exact (hanti.strictAnti_of_injective hinj).wellFoundedLT

end TauCeti
