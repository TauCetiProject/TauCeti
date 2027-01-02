/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.FGModuleCat
public import TauCeti.RepresentationTheory.Species.Tensor

/-!
# Comparing the two tensor functors of an arrow

The tensor functor of a left-finite arrow is naturally isomorphic to the restriction
of the bimodule tensor functor to finitely generated modules. This identifies the
corresponding comma categories and gives the inclusion into arbitrary representations.
-/

public section

open CategoryTheory TauCeti.BalancedTensorProduct

universe u

namespace TauCeti.Species.Arrow

attribute [local instance 100] BalancedTensorProduct.leftModule

variable {A : Arrow.{u}} (h : A.FiniteLeft)

/-- Comparison with tensoring finitely generated modules along the underlying bimodule. -/
@[expose]
noncomputable def fgTensorIso :
    letI := A.finiteLeft_def.mp h
    A.tensorFunctor h ≅ fgBimodLeftFunctor A.left A.right A.carrier := by
  letI := A.finiteLeft_def.mp h
  refine NatIso.ofComponents (fun X ↦ CategoryTheory.Iso.refl ((A.tensorFunctor h).obj X)) ?_
  intro X Y f
  refine FGModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective (addHom_ext fun m x ↦ ?_))
  exact (tensorFunctor_map_tmul A h f m x).trans
    (fgBimodLeftFunctor_map_tmul A.left A.right A.carrier f m x).symm

/-- The two tensor functors agree after forgetting finite generation. -/
@[expose]
noncomputable def tensorFunctorCompιIso :
    (ModuleCat.isFG.{u} A.right).ι ⋙ bimodLeftFunctor A.left A.right A.carrier ≅
      A.tensorFunctor h ⋙ (ModuleCat.isFG.{u} A.left).ι :=
  Functor.isoWhiskerRight (fgTensorIso h).symm (ModuleCat.isFG.{u} A.left).ι

@[simp]
theorem tensorFunctorCompιIso_hom_app_apply (X : FGModuleCat.{u} A.right)
    (z : BalancedTensorProduct ℤ A.right A.carrier X) :
    ((tensorFunctorCompιIso h).hom.app X).hom z = z := (rfl)

@[simp]
theorem tensorFunctorCompιIso_inv_app_apply (X : FGModuleCat.{u} A.right)
    (z : BalancedTensorProduct ℤ A.right A.carrier X) :
    ((tensorFunctorCompιIso h).inv.app X).hom z = z := (rfl)

/-- Regard a representation by finite-dimensional spaces as one by arbitrary spaces. -/
@[expose]
noncomputable def commaInclusion :
    Comma (A.tensorFunctor h) (𝟭 _) ⥤
      Comma (bimodLeftFunctor A.left A.right A.carrier) (𝟭 (ModuleCat.{u} A.left)) :=
  letI := A.finiteLeft_def.mp h
  (Comma.mapLeftIso (𝟭 _) (fgTensorIso h)).functor ⋙ fgCommaInclusion A.left A.right A.carrier

instance : (commaInclusion h).Full := by unfold commaInclusion; infer_instance

instance : (commaInclusion h).Faithful := by unfold commaInclusion; infer_instance

variable {h} in
/-- The structure map of a representation of the arrow as a linear map. -/
abbrev _root_.CategoryTheory.Comma.speciesStructureMap (C : Comma (A.tensorFunctor h) (𝟭 _)) :
    BalancedTensorProduct ℤ A.right A.carrier C.left →ₗ[A.left] C.right := C.hom.hom.hom

end TauCeti.Species.Arrow
