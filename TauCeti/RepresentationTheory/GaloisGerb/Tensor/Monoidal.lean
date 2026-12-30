/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Associator
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Map
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Unitor

/-!
# The monoidal category of gerb representations

The tensor product carries the diagonal action and the sum grading.
We transport naturality, the triangle and the pentagon from vector spaces
along the faithful composite which forgets the weights and then the action.
The tensor comparison identifies the diagonal tensor carrier with the ordinary
tensor product. The carrier universe agrees with that of the field since the
unit has underlying space `K`.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.
* Mathlib's `CategoryTheory.Monoidal.induced`.
-/

public section

noncomputable section

open CategoryTheory TauCeti SemilinearTensor

namespace GroupExtension.GerbRep

universe f k x e

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}

/-- The diagonal tensor, its action on maps, and its graded structural isomorphisms. -/
instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (GerbRep.{f, k, x, e, k} S ρ) where
  tensorObj := tensorProduct
  tensorHom := tensorMap
  whiskerLeft V _ _ g := tensorMap (𝟙 V) g
  whiskerRight f W := tensorMap f (𝟙 W)
  tensorUnit := tensorUnit S ρ
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

/-- The monoidal laws follow from their images in the category of vector spaces. -/
instance instMonoidalCategory :
    MonoidalCategory (GerbRep.{f, k, x, e, k} S ρ) := by
  letI := MulSemiringAction.compHom K S.rightHom
  have compareMap {V V' W W' : GerbRep.{f, k, x, e, k} S ρ}
      (f : V ⟶ V') (g : W ⟶ W') : (tensorMap f g).hom.hom =
        ((equiv K V'.toEquivariant W'.toEquivariant K).symm.toLinearMap.comp
          (TensorProduct.map f.hom.hom g.hom.hom)).comp
            (equiv K V.toEquivariant W.toEquivariant K).toLinearMap := by
    refine SemilinearTensor.ext K (D := V.toEquivariant) (D' := W.toEquivariant) fun v w ↦ ?_
    refine (tensorMap_tmul f g v w).trans ?_
    -- The tensor product in the category has a bundled carrier.
    change _ = (equiv K V'.toEquivariant W'.toEquivariant K).symm
      (TensorProduct.map f.hom.hom g.hom.hom
        (equiv K V.toEquivariant W.toEquivariant K (tmul K v w)))
    rw [equiv_tmul, TensorProduct.map_tmul, equiv_symm_tmul]
  refine Monoidal.induced (forgetToEquivariant S ρ ⋙ EquivariantModuleCat.forget K E) {
      μIso := fun V W ↦ (equiv K V.toEquivariant W.toEquivariant K).symm.toModuleIso
      εIso := Iso.refl _
      whiskerLeft_eq := fun V {_ _} g ↦ ModuleCat.hom_ext (compareMap (𝟙 V) g)
      whiskerRight_eq := fun f W ↦ ModuleCat.hom_ext (compareMap f (𝟙 W))
      tensorHom_eq := fun f g ↦ ModuleCat.hom_ext (compareMap f g)
      associator_eq := ?_, leftUnitor_eq := ?_, rightUnitor_eq := ?_ }
  · refine fun U V W ↦ ModuleCat.hom_ext (SemilinearTensor.ext K fun uv w ↦ ?_)
    induction uv using SemilinearTensor.induction_on K with
    | tmul u v =>
      refine (associator_hom_tmul U V W u v w).trans ?_
      -- Expose both tensor comparisons inside the composite of bundled morphisms.
      change _ = (equiv K U.toEquivariant (SemilinearTensor K V.toEquivariant W.toEquivariant)
        K).symm (((equiv K V.toEquivariant W.toEquivariant K).symm.toLinearMap.lTensor
          U.toEquivariant) (TensorProduct.assoc K U.toEquivariant V.toEquivariant W.toEquivariant
            (((equiv K U.toEquivariant V.toEquivariant K).toLinearMap.rTensor W.toEquivariant)
              (equiv K (SemilinearTensor K U.toEquivariant V.toEquivariant) W.toEquivariant K
                (tmul K (tmul K u v) w)))))
      simp only [equiv_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
        TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, equiv_symm_tmul]
    | add a b ha hb =>
      -- The outer tensor uses the bundled carrier of the inner tensor product.
      erw [add_tmul, map_add, map_add, ha, hb]
  · intro V
    refine ModuleCat.hom_ext (SemilinearTensor.ext K (D := K) (D' := V.toEquivariant) fun a v ↦ ?_)
    refine (leftUnitor_hom_tmul V a v).trans ?_
    -- Expose the tensor comparison under the bundled left unitor.
    change _ = TensorProduct.lid K V.toEquivariant (TensorProduct.map LinearMap.id LinearMap.id
      (equiv K K V.toEquivariant K (tmul K a v)))
    simp only [equiv_tmul, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]
  · intro V
    refine ModuleCat.hom_ext (SemilinearTensor.ext K (D := V.toEquivariant) (D' := K) fun v a ↦ ?_)
    refine (rightUnitor_hom_tmul V a v).trans ?_
    -- Expose the tensor comparison under the bundled right unitor.
    change _ = TensorProduct.rid K V.toEquivariant (TensorProduct.map LinearMap.id LinearMap.id
      (equiv K V.toEquivariant K K (tmul K v a)))
    simp only [equiv_tmul, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul]

end GroupExtension.GerbRep
