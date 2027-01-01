/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Monoidal
public import TauCeti.CategoryTheory.Triangulated.ThickTensor.Ideal
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Completion.Basic
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.TensorProduct
import TauCeti.CategoryTheory.Localization.Bousfield
import TauCeti.CategoryTheory.Localization.Monoidal.Basic
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal

/-!
# The completed tensor product along an ideal

Let `I` be an ideal of a commutative ring `A`. If `N` is derived `I`-complete, then so is
`RHom_A(L, N)` for every `L` in `D(A)` (`TauCeti.derivedComplete.derivedHom`). Hence the objects
without nonzero maps to derived `I`-complete objects form a thick tensor ideal, and the maps that
induce bijections into all derived `I`-complete objects are stable under derived tensor products.

If `I` is finitely generated, these are the kernel of the derived completion `Λ_I` and the maps
inverted by `Λ_I`. So the symmetric monoidal structure of `D(A)` localizes to the derived
`I`-complete objects. The unit is `Λ_I(A)`, and the tensor product is the completed tensor product
`Λ_I(M ⊗^L N)` (`CategoryTheory.Adjunction.tensorIsoOfIsIsoCounit`, applied to
`TauCeti.derivedCompletionAdjunction`).

`TauCeti.RingTheory.AdicCompletion.DerivedComplete.Monoidal` treats completion at a multiplicative
subset `S`, where one tests that `RHom_A(S⁻¹A, M)` vanishes, that is, all maps to `M` from all
shifts of `S⁻¹A`. Completion along an ideal with several generators tests that `RHom_A(A[1/f], M)`
vanishes for each generator `f`.

## Main definitions

* `TauCeti.derivedComplete.monoidalCategory`, `TauCeti.derivedComplete.symmetricCategory`:
  the symmetric monoidal structure on the derived `I`-complete objects.
* `TauCeti.derivedCompletionReflectorBraided`: `Λ_I` is a symmetric monoidal functor.

These need a proof that `I` is finitely generated, so they are not instances. The body of the first
is exposed because the statement about the unit comparison needs it to have matching types.

## Main results

* `TauCeti.isMonoidal_isLocal_derivedComplete`: the maps inducing bijections into all derived
  `I`-complete objects are stable under derived tensor products.
* `TauCeti.isThickTensorIdeal_leftOrthogonal_derivedComplete`: the objects without nonzero maps to
  derived `I`-complete objects form a thick tensor ideal. For finitely generated `I` they are the
  kernel of `Λ_I` (`CategoryTheory.ObjectProperty.isZero_ι_obj_leftAdjoint_obj_iff`).
* `TauCeti.derivedComplete.tensorUnit_eq`, `TauCeti.derivedCompletionReflector_ε`: for finitely
  generated `I`, the unit is `Λ_I(A)`, and the unit comparison of `Λ_I` is the identity.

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

/-- The derived tensor–Hom adjunction for the tensor product of the monoidal category `D(A)`. -/
private def tensorLeftDerivedHomAdj (L : DerivedCategory (ModuleCat.{u} A)) :
    tensorLeft L ⊣ (TauCeti.derivedHom A (ModuleCat.{u} A)).obj (op L) :=
  (derivedTensorHomAdj (derivedTensor (ModuleCat.{u} A)) (derivedTensorCounit _) L).ofNatIsoLeft
    (((flipFunctor _ _ _).mapIso (derivedTensorIsoCurriedTensor (ModuleCat.{u} A))).app L ≪≫
      (BraidedCategory.tensorLeftIsoTensorRight L).symm)

/-- The maps inducing bijections into all derived `I`-complete objects are stable under tensor
products in `D(A)`. -/
instance isMonoidal_isLocal_derivedComplete : (derivedComplete.{w} I).isLocal.IsMonoidal :=
  .of_whiskerLeft fun L _ _ _ hf ↦
    (tensorLeftDerivedHomAdj L).isLocal_map (fun _ hN ↦ hN.derivedHom L) hf

/-- The objects of `D(A)` without nonzero maps to derived `I`-complete objects form a **thick tensor
ideal**. For finitely generated `I` they are the kernel of the derived completion along `I`
(`CategoryTheory.ObjectProperty.isZero_ι_obj_leftAdjoint_obj_iff`). -/
instance isThickTensorIdeal_leftOrthogonal_derivedComplete :
    (derivedComplete.{w} I).leftOrthogonal.IsThickTensorIdeal :=
  .mk' _ fun L ↦
    (tensorLeftDerivedHomAdj L).leftOrthogonal_le_inverseImage fun _ hN ↦ hN.derivedHom L

variable {I} (hI : I.FG)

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
@[simp]
theorem derivedCompletionReflector_ε :
    letI := derivedComplete.monoidalCategory.{w} hI
    letI := derivedComplete.symmetricCategory.{w} hI
    letI := derivedCompletionReflectorBraided.{w} hI
    Functor.LaxMonoidal.ε (derivedCompletionReflector I hI) = 𝟙 _ :=
  (rfl)

end TauCeti
