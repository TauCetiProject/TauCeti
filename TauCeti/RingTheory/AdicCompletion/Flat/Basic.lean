/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Flat.Tower
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.Algebra.Algebra.RestrictScalars
import TauCeti.RingTheory.Flat.Jacobson

/-!
# Detecting flatness by completing the target

For an algebra `S` over a commutative ring `R`, with `S` Noetherian and local,
flatness over `R` is equivalent to flatness of the maximal-ideal completion of `S`
over `R`. Only the target is completed: `R` need not be local or Noetherian.

This criterion allows one to establish flatness of a local analytic algebra over
its base by identifying its completion with a flat formal algebra. The formal
presentation is a separate input; no analytic-to-formal comparison is assumed here.

More generally, an adic completion of a ring along an ideal in its Jacobson radical
is faithfully flat as soon as it is flat, which Mathlib supplies for Noetherian rings.
The completion has the same quotient by the ideal as the ring, so every maximal ideal
extends to a proper ideal of the completion. The flatness hypothesis is kept separate
because it can hold without Noetherianity of the ring itself: for instance, the
completion of a henselization is flat over it before the henselization is known to be
Noetherian.

## Main results

* `AdicCompletion.faithfullyFlat_of_le_jacobson`: a flat adic completion along an ideal
  in the Jacobson radical is faithfully flat.
* `AdicCompletion.faithfullyFlat_of_isLocalRing`: the maximal-ideal completion of a
  Noetherian local ring is faithfully flat.
* `AdicCompletion.flat_iff_of_isLocalRing`: completing a Noetherian local target detects
  flatness over any base.
* `RingHom.faithfullyFlat_of_completion_equiv`: a map of local rings with flat maximal-ideal
  completions is faithfully flat if it extends to an isomorphism of those completions.

## References

* Stacks Project, Lemma 10.39.10, Tag 039V (flatness in a faithfully flat tower).
* Atiyah and Macdonald, *Introduction to Commutative Algebra*, Chapter 10
  (completion of Noetherian local rings).
* H. Matsumura, *Commutative Ring Theory*, Theorem 8.14
  (faithful flatness of completion along an ideal in the Jacobson radical).
-/

public section

namespace AdicCompletion

/-- An adic completion along an ideal in the Jacobson radical is faithfully flat once it is
flat, for instance over a Noetherian ring. -/
theorem faithfullyFlat_of_le_jacobson {S : Type*} [CommRing S] {J : Ideal S}
    [Module.Flat S (AdicCompletion J S)] (hJ : J ≤ (⊥ : Ideal S).jacobson) :
    Module.FaithfullyFlat S (AdicCompletion J S) :=
  .of_le_jacobson_of_algHom ((Ideal.pow_le_self one_ne_zero).trans hJ) (evalₐ J 1)

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [IsNoetherianRing S] [IsLocalRing S]

/-- The maximal-ideal completion of a Noetherian local ring is faithfully flat over it. -/
instance faithfullyFlat_of_isLocalRing :
    Module.FaithfullyFlat S (AdicCompletion (IsLocalRing.maximalIdeal S) S) :=
  faithfullyFlat_of_le_jacobson (IsLocalRing.maximalIdeal_le_jacobson ⊥)

/-- Completing a Noetherian local target detects flatness over any base ring.
The base is unchanged, and need not be local or Noetherian. -/
theorem flat_iff_of_isLocalRing :
    Module.Flat R (AdicCompletion (IsLocalRing.maximalIdeal S) S) ↔ Module.Flat R S :=
  (Module.Flat.iff_of_faithfullyFlat R S _).symm

end AdicCompletion

open IsLocalRing in
/-- A map of local rings with flat maximal-ideal completions is faithfully flat if an isomorphism
of those completions extends it. Each flat completion is faithfully flat, as in the Noetherian
case of Matsumura, *Commutative Ring Theory*, Theorem 8.14. The commuting square then gives
locality of the map and descends flatness from the completions. -/
theorem RingHom.faithfullyFlat_of_completion_equiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S]
    [Module.Flat R (AdicCompletion (maximalIdeal R) R)]
    [Module.Flat S (AdicCompletion (maximalIdeal S) S)]
    (f : R →+* S) (e : AdicCompletion (maximalIdeal R) R ≃+*
      AdicCompletion (maximalIdeal S) S)
    (he : e.toRingHom.comp (algebraMap R _) = (algebraMap S _).comp f) : f.FaithfullyFlat := by
  let T := AdicCompletion (maximalIdeal S) S
  let : Algebra R S := f.toAlgebra
  let : Algebra R T := Algebra.restrictScalars R S T
  have : IsScalarTower R S T := IsScalarTower.of_compHom R S T
  have hRS : algebraMap R S = f := f.algebraMap_toAlgebra
  have hRT : algebraMap R T = e.toRingHom.comp (algebraMap R _) := by
    rw [IsScalarTower.algebraMap_eq R S T, hRS, he]
  have : Module.Flat R T := by
    rw [← RingHom.flat_algebraMap_iff, hRT]
    exact (RingHom.Flat.comp_iff_of_bijective_left e.bijective).mpr
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Module.FaithfullyFlat S T :=
    AdicCompletion.faithfullyFlat_of_le_jacobson (maximalIdeal_le_jacobson ⊥)
  have : Module.Flat R S := Module.Flat.of_faithfullyFlat_of_flat R S T
  have : Module.FaithfullyFlat R (AdicCompletion (maximalIdeal R) R) :=
    AdicCompletion.faithfullyFlat_of_le_jacobson (maximalIdeal_le_jacobson ⊥)
  have : IsLocalHom ((algebraMap S T).comp f) := by
    rw [← he]
    have : IsLocalHom e.toRingHom := isLocalHom_toRingHom e
    exact RingHom.isLocalHom_comp _ _
  have : IsLocalHom (algebraMap R S) := by
    rw [hRS]
    exact isLocalHom_of_comp f (algebraMap S T)
  rw [← hRS, RingHom.faithfullyFlat_algebraMap_iff]
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom
