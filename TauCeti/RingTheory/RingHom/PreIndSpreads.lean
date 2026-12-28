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
every `Q`-algebra `B` over a ring `A` is the base change `A ⊗[A₀] B₀` of a `Q`-algebra `B₀` over a
ring `A₀ → A` of finite type over `ℤ`; the map `A₀ → A` need not be injective. Then `Q` spreads out
of small filtered colimits of commutative rings (`MorphismProperty.PreIndSpreads`): a `Q`-map out
of the colimit `A = colim Aᵢ` is the pushout of a `Q`-map out of some stage `Aⱼ`
(`RingHom.IsStableUnderBaseChange.preIndSpreads_of_exists_finiteType`). Indeed, `A₀` is of
finite presentation over `ℤ`, so its inclusion into `A` factors through some `Aⱼ`, and
`Aⱼ ⊗[A₀] B₀` works.

By the Noetherian descent of smooth algebras (`Algebra.Smooth.exists_subalgebra_fg`), smooth ring
maps satisfy this criterion with `A₀` a finitely generated subring of `A`
(`RingHom.Smooth.preIndSpreads`); so do étale ring maps
(`RingHom.Etale.preIndSpreads`, in `TauCeti.RingTheory.RingHom.Etale`).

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

-- The inclusion `A₀ → A` is of finite presentation over `ℤ`, so it factors through some stage
-- `Aᵢ` (`RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit`), and `Bᵢ = Aᵢ ⊗[A₀] B₀` works
-- by pasting the two pushout squares `A₀ → Aᵢ → A` and `B₀ → Bᵢ → B`. This follows the plan of
-- `Ring.DirectLimit.exists_etale_finite_algEquiv_tensorProduct`
-- (`TauCeti/RingTheory/Etale/DirectLimit.lean`) for finite étale algebras over a directed colimit
-- of rings.
/-- A property `Q` of ring maps spreads out of small filtered colimits of commutative rings if it
is stable under base change and every `Q`-algebra `B` over `A` is, up to `A`-isomorphism, the base
change `A ⊗[A₀] B₀` of a `Q`-algebra `B₀` over a ring `A₀` of finite type over `ℤ` with a map
`A₀ → A`. The map `A₀ → A` need not be injective. -/
theorem IsStableUnderBaseChange.preIndSpreads_of_exists_finiteType
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hQ : IsStableUnderBaseChange Q)
    (H : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra A B], Q (algebraMap A B) →
      ∃ (A₀ B₀ : Type u) (_ : CommRing A₀) (_ : CommRing B₀) (_ : Algebra A₀ A)
        (_ : Algebra A₀ B₀),
        Algebra.FiniteType ℤ A₀ ∧ Q (algebraMap A₀ B₀) ∧ Nonempty (B ≃ₐ[A] A ⊗[A₀] B₀)) :
    MorphismProperty.PreIndSpreads.{u}
      (toMorphismProperty Q : MorphismProperty CommRingCat.{u}) where
  exists_isPushout {J} _ _ {D} {c} hc {T} f hf := by
    let := f.hom.toAlgebra
    obtain ⟨A₀, B₀, _, _, _, _, hA₀, hB₀, ⟨e⟩⟩ := H (A := c.pt) (B := T) hf
    have : Algebra.FinitePresentation ℤ A₀ := Algebra.FinitePresentation.of_finiteType.mp hA₀
    let α : (Functor.const J).obj (CommRingCat.of (ULift.{u} ℤ)) ⟶ D :=
      { app _ := CommRingCat.isInitial.to _
        naturality _ _ _ := CommRingCat.isInitial.hom_ext _ _ }
    -- The map out of the initial object `ULift ℤ` is the cast `ULift ℤ ≃+* ℤ → A₀`.
    have hfp : (CommRingCat.isInitial.to (CommRingCat.of A₀)).hom.FinitePresentation :=
      (finitePresentation_algebraMap.mpr this).comp
        (FinitePresentation.of_bijective ULift.ringEquiv.bijective)
    -- The inclusion `A₀ → A` factors through a stage `Aᵢ`.
    obtain ⟨i, a, -, ha⟩ := EssFiniteType.exists_eq_comp_ι_app_of_isColimit _ D α _ c hc hfp
      (CommRingCat.ofHom (algebraMap A₀ c.pt)) fun _ ↦ CommRingCat.isInitial.hom_ext _ _
    let : Algebra A₀ (D.obj i) := a.hom.toAlgebra
    -- The outer square `A₀ → A → B`, `A₀ → B₀ → B` is a pushout, through `e`.
    have s : IsPushout (CommRingCat.ofHom (algebraMap A₀ (D.obj i)) ≫ c.ι.app i)
        (CommRingCat.ofHom (algebraMap A₀ B₀)) f
        (CommRingCat.ofHom ((e.symm : c.pt ⊗[A₀] B₀ ≃+* T).toRingHom.comp
          Algebra.TensorProduct.includeRight.toRingHom)) := by
      refine (CommRingCat.isPushout_tensorProduct A₀ c.pt B₀).of_iso (Iso.refl _) (Iso.refl _)
        (Iso.refl _) (e.symm : c.pt ⊗[A₀] B₀ ≃+* T).toCommRingCatIso ?_ ?_ ?_ ?_
      · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
        -- `algebraMap A₀ (D.obj i)` is `a` by the choice of the algebra structure.
        exact ha
      · simp
      · -- `algebraMap c.pt T` is `f` by the choice of the algebra structure.
        ext x
        exact e.symm.commutes x
      · simp
    have t := CommRingCat.isPushout_tensorProduct A₀ (D.obj i) B₀
    refine ⟨i, _, _, _, s.of_left' t, ?_⟩
    -- The new leg `Dᵢ → Dᵢ ⊗[A₀] B₀` of the pushout square is the structure map of the
    -- tensor product, up to unfolding `Algebra.TensorProduct.includeLeftRingHom`.
    change Q (algebraMap (D.obj i) (D.obj i ⊗[A₀] B₀))
    exact hQ.tensorProduct _ hB₀

/-- Smooth ring maps spread out of small filtered colimits of commutative rings: a smooth ring map
out of the colimit is the pushout of a smooth ring map out of some stage. -/
instance Smooth.preIndSpreads :
    MorphismProperty.PreIndSpreads.{u}
      (toMorphismProperty Smooth : MorphismProperty CommRingCat.{u}) :=
  Smooth.isStableUnderBaseChange.preIndSpreads_of_exists_finiteType fun {A B} _ _ _ h ↦ by
    have : Algebra.Smooth A B := smooth_algebraMap.mp h
    obtain ⟨A₀, B₀, _, _, hA₀, _, e⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ A B
    exact ⟨A₀, B₀, inferInstance, inferInstance, inferInstance, inferInstance,
      (Subalgebra.fg_iff_finiteType A₀).mp hA₀, smooth_algebraMap.mpr inferInstance, e⟩

end RingHom
