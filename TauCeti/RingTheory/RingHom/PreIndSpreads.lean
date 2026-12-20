/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.RingTheory.Smooth.NoetherianDescent

/-!
# Ring-map properties that spread out of filtered colimits

Let `Q` be a property of ring homomorphisms that is stable under base change, and suppose that
every `Q`-algebra `B` over a ring `A` is the base change `A ⊗[A₀] B₀` of a `Q`-algebra `B₀` over
an `A₀`-algebra structure `A₀ → A`, with `A₀` of finite type over `ℤ`. Then `Q` spreads out of small filtered colimits of
commutative rings (`MorphismProperty.PreIndSpreads`): a `Q`-map out of the colimit `A = colim Aᵢ`
is the pushout of a `Q`-map out of some stage `Aⱼ`
(`RingHom.IsStableUnderBaseChange.preIndSpreads_of_exists_finiteType`). Indeed, `A₀` is of finite
presentation over `ℤ`, so its map to `A` factors through some `Aⱼ`, and `Aⱼ ⊗[A₀] B₀` works. The
map `A₀ → A` need not be injective, and no finiteness over `ℤ` is required of `B₀`.

By the Noetherian descent of smooth algebras (`Algebra.Smooth.exists_subalgebra_fg`), smooth ring
maps satisfy this criterion (`RingHom.Smooth.preIndSpreads`); so do étale ring maps
(`RingHom.Etale.preIndSpreads`, in `TauCeti.RingTheory.RingHom.Etale`). Geometrically, an affine
scheme smooth over `Spec A` has a smooth affine model over some `Spec Aᵢ`.

## Main results

* `RingHom.IsStableUnderBaseChange.preIndSpreads_of_exists_finiteType`: the criterion above.
* `RingHom.Smooth.preIndSpreads`: smooth ring maps out of a small filtered colimit of commutative
  rings are pushouts of smooth ring maps out of a stage.

## References

* [Stacks Project, Lemma 10.138.14 (00TP)](https://stacks.math.columbia.edu/tag/00TP), for the
  Noetherian models of smooth algebras.
-/

public section

universe u

open CategoryTheory Limits
open scoped TensorProduct

namespace RingHom

/-- A property of ring maps stable under base change spreads out of small filtered colimits
if every algebra with the property is a base change of one with the property over a finite
type ℤ-algebra. The map from this ring of definition to the base need not be injective. -/
theorem IsStableUnderBaseChange.preIndSpreads_of_exists_finiteType
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : IsStableUnderBaseChange P)
    (hmodel : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B],
      P (algebraMap A B) →
        ∃ (A₀ B₀ : Type u) (_ : CommRing A₀) (_ : CommRing B₀)
          (_ : Algebra A₀ A) (_ : Algebra A₀ B₀),
          Algebra.FiniteType ℤ A₀ ∧ P (algebraMap A₀ B₀) ∧ Nonempty (B ≃ₐ[A] A ⊗[A₀] B₀)) :
    MorphismProperty.PreIndSpreads.{u} (toMorphismProperty P) where
  exists_isPushout {J} _ _ {D} {c} hc {T} f hf := by
    -- The proof follows the plan of `Ring.DirectLimit.exists_etale_finite_algEquiv_tensorProduct`
    -- (`TauCeti/RingTheory/Etale/DirectLimit.lean`) for finite étale algebras. We factor the map
    -- from the ring of definition to the colimit through a stage, then use pasting of pushout
    -- squares to recover the original algebra.
    let := f.hom.toAlgebra
    obtain ⟨A₀, B₀, _, _, _, _, hft, hb, ⟨e⟩⟩ := hmodel c.pt T
      (by simpa [toMorphismProperty, algebraMap_toAlgebra] using hf)
    -- The initial ring in the diagram's universe is ULift ℤ. Transport finite presentation
    -- along its equivalence with ℤ to factor A₀ → colim D through a stage.
    obtain ⟨i, a, -, ha⟩ := EssFiniteType.exists_eq_comp_ι_app_of_isColimit _ D
      ((Functor.isInitialConst J CommRingCat.isInitial).to D)
      (CommRingCat.ofHom ((algebraMap ℤ A₀).comp (ULift.ringEquiv (R := ℤ)).toRingHom)) c hc
      ((finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp hft)).comp
        (FinitePresentation.of_bijective ULift.ringEquiv.bijective))
      (CommRingCat.ofHom (algebraMap A₀ c.pt)) fun _ ↦ CommRingCat.isInitial.hom_ext _ _
    -- Push the model out along a and cancel this square from the outer tensor product square.
    let b := CommRingCat.ofHom (algebraMap A₀ B₀)
    let E := e.symm.toRingEquiv.toCommRingCatIso
    have : (toMorphismProperty P).IsStableUnderCobaseChange :=
      isStableUnderCobaseChange_toMorphismProperty_iff.mpr hP
    refine ⟨i, _, pushout.inl a b, _, IsPushout.of_left'
      (h₂₃ := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫ E.hom)
      ?_ (.of_hasPushout a b), (toMorphismProperty P).pushout_inl a b hb⟩
    refine (CommRingCat.isPushout_tensorProduct A₀ c.pt B₀).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) E (by simpa using ha) (by simp [b]) ?_ (by simp)
    -- The algebra equivalence sends the left inclusion to the original map f.
    ext x
    simpa [E, algebraMap_toAlgebra] using e.symm.commutes x

/-- Smooth ring maps spread out of small filtered colimits of commutative rings: a smooth ring map
out of the colimit is the pushout of a smooth ring map out of some stage. -/
instance Smooth.preIndSpreads :
    MorphismProperty.PreIndSpreads.{u}
      (toMorphismProperty Smooth : MorphismProperty CommRingCat.{u}) := by
  refine Smooth.isStableUnderBaseChange.preIndSpreads_of_exists_finiteType ?_
  intro A B _ _ _ hf
  have := smooth_algebraMap.mp hf
  obtain ⟨A₀, B₀, _, _, hfg, hs, e⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ A B
  exact ⟨A₀, B₀, inferInstance, inferInstance, inferInstance, inferInstance,
    (Subalgebra.fg_iff_finiteType A₀).mp hfg, smooth_algebraMap.mpr hs, e⟩

end RingHom
