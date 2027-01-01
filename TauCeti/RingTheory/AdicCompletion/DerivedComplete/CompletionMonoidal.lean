/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.MonoidalClosed
public import TauCeti.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Triangulated.ThickTensor.Ideal
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Completion
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.TensorProduct
import TauCeti.CategoryTheory.Localization.Bousfield
import TauCeti.CategoryTheory.Localization.Monoidal.Closed

/-!
# The completed tensor product along an ideal

Let `I` be an ideal of a commutative ring `A`. If `N` is derived `I`-complete, then so is
`RHom_A(L, N)` for every `L` in `D(A)` (`TauCeti.derivedComplete.derivedHom`). Hence the objects
without nonzero maps to derived `I`-complete objects form a thick tensor ideal, and the maps that
induce bijections into all derived `I`-complete objects are stable under derived tensor products.

If `I` is finitely generated, these are the kernel of the derived completion `Λ_I` and the maps
inverted by `Λ_I`. So the symmetric monoidal structure of `D(A)` localizes to the derived
`I`-complete objects. The unit is `Λ_I(A)`, the tensor product is the completed tensor product
`Λ_I(M ⊗^L N)` (`CategoryTheory.Adjunction.tensorIsoOfIsIsoCounit`, applied to
`TauCeti.derivedCompletionAdjunction`), and the internal Hom is `RHom_A(L, -)`.

`TauCeti.RingTheory.AdicCompletion.DerivedComplete.Monoidal` treats completion at a multiplicative
subset `S`, where one tests maps from `S⁻¹A`. Completion along an ideal with several generators
tests maps from `A[1/f]` for each generator `f`.

## Main definitions

* `TauCeti.derivedComplete.monoidalCategory`, `TauCeti.derivedComplete.symmetricCategory`,
  `TauCeti.derivedComplete.monoidalClosed`: the structure on the derived `I`-complete objects.
* `TauCeti.derivedCompletionReflectorBraided`: `Λ_I` is a symmetric monoidal functor.

These depend on the proof that `I` is finitely generated, so they are not instances. The bodies of
the first and the third are exposed, as they are for an instance: the statements about the unit and
about the internal Hom of morphisms need them to have matching types.

## Main results

* `TauCeti.isMonoidal_isLocal_derivedComplete`: the maps inducing bijections into all derived
  `I`-complete objects are stable under derived tensor products.
* `TauCeti.isThickTensorIdeal_leftOrthogonal_derivedComplete`: the objects without nonzero maps to
  derived `I`-complete objects form a thick tensor ideal. For finitely generated `I` they are the
  kernel of `Λ_I` (`TauCeti.isZero_derivedCompletion_obj_iff`).
* `TauCeti.derivedComplete.curry_eq`: currying derived `I`-complete objects is currying in `D(A)`,
  after the adjunction between `Λ_I` and the inclusion.

## References

* B. Bhatt, P. Scholze, *The pro-étale topology for schemes*, Definition 3.4.10 and Lemma 3.4.11.
* B. Day, *A reflection theorem for closed categories*, J. Pure Appl. Algebra 2 (1972), 1–11.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory MonoidalCategory Opposite

universe w u

namespace TauCeti

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)] (I : Ideal A)

/-- The maps inducing bijections into all derived `I`-complete objects are stable under tensor
products in `D(A)`. -/
instance isMonoidal_isLocal_derivedComplete : (derivedComplete.{w} I).isLocal.IsMonoidal :=
  (derivedComplete I).isLocal_isMonoidal_of_ihom fun X M hM ↦ by
    rw [DerivedCategory.ihom_obj_obj]
    exact hM.derivedHom X

/-- The objects of `D(A)` without nonzero maps to derived `I`-complete objects form a **thick tensor
ideal**. For finitely generated `I` they are the kernel of the derived completion along `I`
(`TauCeti.isZero_derivedCompletion_obj_iff`). -/
instance isThickTensorIdeal_leftOrthogonal_derivedComplete :
    (derivedComplete.{w} I).leftOrthogonal.IsThickTensorIdeal :=
  .mk' _ fun X Y hY K f hK ↦ MonoidalClosed.curry_injective <| by
    have hK' : derivedComplete I ((ihom X).obj K) := by
      rw [DerivedCategory.ihom_obj_obj]
      exact hK.derivedHom X
    rw [hY (MonoidalClosed.curry f) hK', hY (MonoidalClosed.curry 0) hK']

variable {I} (hI : I.FG)

/-- The reflection onto the derived `I`-complete objects is a localization at the maps inducing
bijections into all derived `I`-complete objects. -/
instance isLocalization_derivedCompletionReflector :
    (derivedCompletionReflector I hI).IsLocalization (derivedComplete.{w} I).isLocal :=
  (derivedCompletionAdjunction I hI).isLocalization_isLocal_of_ι

namespace derivedComplete

/-- The **monoidal structure on the derived `I`-complete objects**, localized from the derived
tensor product of `D(A)`. Its unit is the derived completion of `A`. -/
-- Exposed: in `derivedCompletionReflector_ε`, the type of `𝟙 _` needs the unit to unfold.
@[expose, instance_reducible]
def monoidalCategory : MonoidalCategory (derivedComplete.{w} I).FullSubcategory :=
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal (derivedCompletionReflector I hI)
    (derivedComplete.{w} I).isLocal (Iso.refl _)))

/-- The monoidal category of derived `I`-complete objects is symmetric. -/
@[instance_reducible]
def symmetricCategory :
    letI := monoidalCategory.{w} hI
    SymmetricCategory (derivedComplete.{w} I).FullSubcategory :=
  inferInstanceAs (SymmetricCategory (LocalizedMonoidal (derivedCompletionReflector I hI)
    (derivedComplete.{w} I).isLocal (Iso.refl _)))

/-- The unit of the derived `I`-complete objects is `Λ_I(A[0])`, the derived completion of the
complex `A[0]` given by `A` in degree `0`. -/
theorem tensorUnit_eq :
    letI := monoidalCategory.{w} hI
    𝟙_ (derivedComplete.{w} I).FullSubcategory =
      (derivedCompletionReflector I hI).obj
        ((singleFunctor (ModuleCat.{u} A) 0).obj (𝟙_ (ModuleCat.{u} A))) :=
  (rfl)

end derivedComplete

/-- **The derived completion along `I` is a symmetric monoidal functor** from `D(A)` to the derived
`I`-complete objects. -/
@[instance_reducible]
def derivedCompletionReflectorBraided :
    letI := derivedComplete.monoidalCategory.{w} hI
    letI := derivedComplete.symmetricCategory.{w} hI
    (derivedCompletionReflector I hI).Braided :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory (derivedCompletionReflector I hI)
    (derivedComplete.{w} I).isLocal (Iso.refl _)).Braided

/-- The unit comparison of the derived completion is the identity of the derived completion of
`A`. -/
theorem derivedCompletionReflector_ε :
    letI := derivedComplete.monoidalCategory.{w} hI
    letI := derivedComplete.symmetricCategory.{w} hI
    letI := derivedCompletionReflectorBraided.{w} hI
    Functor.LaxMonoidal.ε (derivedCompletionReflector I hI) = 𝟙 _ :=
  (rfl)

namespace derivedComplete

/-- **The monoidal category of derived `I`-complete objects is closed.** The internal Hom out of `L`
is `RHom_A(L, -)`, which preserves derived `I`-completeness
(`TauCeti.derivedComplete.derivedHom`). -/
-- Exposed: in `ihom_map_hom`, the two sides have the same type only after `ihom` unfolds.
@[expose, instance_reducible]
def monoidalClosed :
    letI := monoidalCategory.{w} hI
    MonoidalClosed (derivedComplete.{w} I).FullSubcategory :=
  letI := monoidalCategory.{w} hI
  letI := symmetricCategory.{w} hI
  letI := derivedCompletionReflectorBraided.{w} hI
  let adj := derivedCompletionAdjunction I hI
  { closed L :=
      { rightAdj := (derivedComplete I).lift ((derivedComplete I).ι ⋙
          (TauCeti.derivedHom A (ModuleCat.{u} A)).obj (op L.obj))
            fun N ↦ N.property.derivedHom L.obj
        adj := ((ihom.adjunction L.obj).comp adj).restrictFullyFaithful
          (derivedComplete I).fullyFaithfulι (.id _)
          (NatIso.ofComponents (fun N ↦ (adj.tensorIsoOfIsIsoCounit L N).symm) fun f ↦ by
            simpa using adj.tensorIsoOfIsIsoCounit_inv_naturality (𝟙 L) f)
          (Iso.refl _) } }

-- The value lemmas below are not `simp` lemmas: their monoidal and closed structures are given by
-- `hI : I.FG`, which `simp` cannot find from an expression that uses other names for them.
/-- The internal Hom of derived `I`-complete objects is `RHom_A(L, N)`. -/
theorem ihom_obj_obj (L N : (derivedComplete.{w} I).FullSubcategory) :
    letI := monoidalCategory.{w} hI
    letI := monoidalClosed.{w} hI
    ((ihom L).obj N).obj = ((TauCeti.derivedHom A (ModuleCat.{u} A)).obj (op L.obj)).obj N.obj :=
  (rfl)

/-- The internal Hom of derived `I`-complete objects acts on morphisms by `RHom_A(L, f)`. -/
theorem ihom_map_hom (L : (derivedComplete.{w} I).FullSubcategory)
    {M N : (derivedComplete.{w} I).FullSubcategory} (f : M ⟶ N) :
    letI := monoidalCategory.{w} hI
    letI := monoidalClosed.{w} hI
    ((ihom L).map f).hom = ((TauCeti.derivedHom A (ModuleCat.{u} A)).obj (op L.obj)).map f.hom :=
  (rfl)

/-- Currying `L ⊗ M ⟶ N` in the closed category of derived `I`-complete objects is currying in
`D(A)`. The map `f` is first composed with `Λ_I(L ⊗ M) ≅ L ⊗ M`
(`CategoryTheory.Adjunction.tensorIsoOfIsIsoCounit`), and then transposed along the adjunction
between `Λ_I` and the inclusion to a map `L ⊗ M ⟶ N` in `D(A)`. -/
theorem curry_eq (L M N : (derivedComplete.{w} I).FullSubcategory) :
    letI := monoidalCategory.{w} hI
    letI := symmetricCategory.{w} hI
    letI := derivedCompletionReflectorBraided.{w} hI
    letI := monoidalClosed.{w} hI
    let adj := derivedCompletionAdjunction I hI
    ∀ f : L ⊗ M ⟶ N,
      (MonoidalClosed.curry f).hom =
        MonoidalClosed.curry (adj.homEquiv (L.obj ⊗ M.obj) N
          ((adj.tensorIsoOfIsIsoCounit L M).inv ≫ f)) := by
  intro adj f
  let := monoidalCategory.{w} hI
  let := symmetricCategory.{w} hI
  let := derivedCompletionReflectorBraided.{w} hI
  let := monoidalClosed.{w} hI
  rw [← MonoidalClosed.homEquiv_apply_eq, ← MonoidalClosed.homEquiv_apply_eq]
  -- By definition of `monoidalClosed`, its adjunction is the composite of the two adjunctions,
  -- restricted to the derived `I`-complete objects.
  refine (congrArg InducedCategory.Hom.hom (Adjunction.restrictFullyFaithful_homEquiv_apply
    (L := tensorLeft L) (R := ihom L) (X := M) (Y := N) (iC := (derivedComplete.{w} I).ι)
    (iD := 𝟭 _) ((ihom.adjunction L.obj).comp adj) (derivedComplete I).fullyFaithfulι (.id _)
    _ (Iso.refl _) f)).trans ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.comp_unit_app]
  simp only [Functor.map_comp, Category.assoc]
  exact congrArg (CategoryStruct.comp _) (congrArg (CategoryStruct.comp _)
    (congrArg (CategoryStruct.comp _) (Category.comp_id _)))

end derivedComplete

end TauCeti
