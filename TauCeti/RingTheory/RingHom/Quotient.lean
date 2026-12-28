/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHomProperties
public import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Base-change properties of induced quotient maps

For a ring homomorphism `f : A →+* B`, the induced map `A/I → B/IB` is a base change
of `f` (`TauCeti.quotient_map_isPushout`). Hence it inherits every ring-homomorphism
property stable under base change, also when `IB` is presented as another ideal of `B`
(`RingHom.IsStableUnderBaseChange.quotientMap_of_eq_map`). This applies, in particular, to
faithful flatness and finite presentation. If `A → C` is surjective with kernel `I`, then a map
`C → B/IB` whose composite with `A → C` is `A → B → B/IB` inherits the same properties of `A → B`
(`RingHom.IsStableUnderBaseChange.of_comp_eq`). For étale homomorphisms the statement on
`A/I → B/IB` holds also when `A` and `B` live in different universes
(`RingHom.Etale.quotientMap`, `Algebra.Etale.quotient_map`).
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

/-- Let `P` be a property stable under base change. Let `ψ : A →+* B` satisfy `P`, let `φ : A →+* C`
be surjective, and let `K` be the extension to `B` of the kernel of `φ`. Then every map
`θ : C →+* B ⧸ K` whose composite with `φ` is `A → B → B ⧸ K` satisfies `P`. -/
theorem of_comp_eq
    {P : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop}
    (hP : RingHom.IsStableUnderBaseChange P)
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] {ψ : A →+* B} (hψ : P ψ)
    {φ : A →+* C} (hφ : Function.Surjective φ) {K : Ideal B} (hK : K = (ker φ).map ψ)
    {θ : C →+* B ⧸ K} (hθ : θ.comp φ = (Ideal.Quotient.mk K).comp ψ) : P θ := by
  have hiso : RespectsIso P := by
    have := isStableUnderCobaseChange_toMorphismProperty_iff.mpr hP
    exact toMorphismProperty_respectsIso_iff.mpr
      CategoryTheory.MorphismProperty.IsStableUnderCobaseChange.respectsIso
  have hle := Ideal.map_le_iff_le_comap.mp hK.ge
  let e := (quotientKerEquivOfSurjective hφ).symm
  have h : θ = (Ideal.quotientMap K ψ hle).comp e.toRingHom := (cancel_right hφ).mp <| by
    rw [comp_assoc, quotientKerEquivOfSurjective_symm_comp, Ideal.quotientMap_comp_mk, hθ]
  rw [h]
  exact hiso.2 _ e (hP.quotientMap_of_eq_map ψ hK hle hψ)

end RingHom.IsStableUnderBaseChange

/-- If `S` is étale over `R`, then `S ⧸ I S` is étale over `R ⧸ I` for every ideal `I` of `R`. -/
instance Algebra.Etale.quotient_map {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] (I : Ideal R) : Algebra.Etale (R ⧸ I) (S ⧸ I.map (algebraMap R S)) :=
  .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).symm

/-- If `f : R →+* S` is étale, then so is `R ⧸ I → S ⧸ J` for any ideal `J` equal to `I S`. Unlike
in `RingHom.IsStableUnderBaseChange.quotientMap_of_eq_map`, the rings may live in different
universes. -/
theorem RingHom.Etale.quotientMap {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.Etale) {I : Ideal R} {J : Ideal S} (hJ : J = I.map f) {h : I ≤ J.comap f} :
    (Ideal.quotientMap J f h).Etale := by
  subst hJ
  algebraize [f]
  exact RingHom.etale_algebraMap.mpr (Algebra.Etale.quotient_map (S := S) I)
