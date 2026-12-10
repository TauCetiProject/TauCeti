/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.RingHomProperties
public import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Base-change properties of induced quotient maps

For a ring homomorphism `f : A →+* B`, the induced map `A/I → B/IB` is a base change
of `f` (`TauCeti.quotient_map_isPushout`). Hence it inherits every ring-homomorphism
property stable under base change, also when `IB` is presented as another ideal of `B`
(`RingHom.IsStableUnderBaseChange.quotientMap_of_eq_map`). This applies, in particular, to
faithful flatness and finite presentation.
-/

public section

namespace RingHom.IsStableUnderBaseChange

universe u

/-- A property stable under base change passes from `f : A →+* B` to `A/I → B/IB`. -/
theorem quotientMap
    {P : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop}
    (hP : RingHom.IsStableUnderBaseChange P)
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (I : Ideal A) (hf : P f) :
    P (Ideal.quotientMap (I.map f) f Ideal.le_comap_map) := by
  algebraize [f]
  have : Algebra.IsPushout A B (A ⧸ I) (B ⧸ I.map (algebraMap A B)) :=
    TauCeti.quotient_map_isPushout B I
  -- The quotient algebra structure on `B ⧸ I.map f` is induced by this very quotient map.
  exact hP A B (A ⧸ I) (B ⧸ I.map (algebraMap A B)) hf

/-- A property stable under base change passes from `f : A →+* B` to `A/I → B/J` for any ideal `J`
equal to `IB`, such as `J = (I' B) ^ n` for `I = I' ^ n`. -/
theorem quotientMap_of_eq_map
    {P : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop}
    (hP : RingHom.IsStableUnderBaseChange P)
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) {I : Ideal A} {J : Ideal B}
    (hJ : J = I.map f) (h : I ≤ J.comap f) (hf : P f) : P (Ideal.quotientMap J f h) := by
  subst hJ
  exact hP.quotientMap f I hf

end RingHom.IsStableUnderBaseChange
