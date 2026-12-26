/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions
public import TauCeti.RepresentationTheory.Species.BimoduleDual
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Pi

/-!
# Tensoring along a species arrow

An `(E,D)`-bimodule `M` sends a finite-dimensional left `D`-space `X` to the left
`E`-space `M ⊗[D] X`. A basis of `X` identifies the result with a finite product
of copies of `M`. Thus left finiteness of `M` suffices to define the functor on
finite-dimensional spaces. The balanced tensor product uses the underlying
abelian groups, so the endpoints need no common ground field. A bimodule
isomorphism fixing the endpoints induces a natural isomorphism of tensor functors.
In particular, evaluation identifies this functor with tensoring along the mixed
double dual of the arrow.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), §1, pp. 233–234.
-/

public section

namespace TauCeti.Species.Arrow

open CategoryTheory BalancedTensorProduct

universe u

variable (M : Arrow.{u})

attribute [local instance 100] BalancedTensorProduct.leftModule

private noncomputable def tensorEquivPi (X : FGModuleCat.{u} M.right) :
    BalancedTensorProduct ℤ M.right M.carrier X ≃ₗ[M.left]
      (Fin (Module.finrank M.right X) → M.carrier) := by
  -- Choose coordinates only to prove finiteness and compute dimension.
  let e := (Module.finBasis M.right X).equivFun
  let t := BalancedTensorProduct.congr (A := M.right) (LinearEquiv.refl ℤ M.carrier)
    (e.restrictScalars ℤ) (fun _ _ ↦ rfl) e.map_smul
  have ht (m : M.carrier) (x : X) : t (tmul ℤ M.right m x) = tmul ℤ M.right m (e x) :=
    congr_tmul _ _ _ _ m x
  refine (t ≪≫ₗ piRight ℤ M.right M.carrier _).toAddEquiv.toLinearEquiv ?_
  intro a z
  induction z using induction_on with
  | ht m x =>
    funext i
    simp [ht, smul_comm a]
  | ha z w hz hw => simp only [smul_add, map_add, hz, hw]

variable (h : M.FiniteLeft)

-- Let simplification identify the bundled carrier with the balanced tensor product.
/-- Tensor a finite-dimensional source space with the arrow bimodule, balancing
over the source division ring and acting on the left by the target division ring. -/
@[expose, instance_reducible]
def tensorFunctor : FGModuleCat.{u} M.right ⥤ FGModuleCat.{u} M.left where
  obj X := ⟨ModuleCat.of M.left (BalancedTensorProduct ℤ M.right M.carrier X), by
    have : Module.Finite M.left M.carrier := M.finiteLeft_def.mp h
    exact Module.Finite.equiv (M.tensorEquivPi X).symm⟩
  map f := ConcreteCategory.ofHom
    { (lTensor ℤ M.carrier f.hom.hom).toAddHom with
      map_smul' := by
        have he : lTensor ℤ M.carrier f.hom.hom =
            BalancedTensorProduct.map LinearMap.id (f.hom.hom.restrictScalars ℤ)
              (fun _ _ ↦ rfl) f.hom.hom.map_smul :=
          BalancedTensorProduct.hom_ext fun m x ↦ by
            rw [lTensor_tmul]
            symm
            apply map_tmul
        rw [he]
        exact map_smul_left M.left _ _ _ _ (fun _ _ ↦ rfl) }
  map_id _ := by
    refine FGModuleCat.hom_ext (LinearMap.restrictScalars_injective ℤ ?_)
    exact lTensor_id
  map_comp f g := by
    refine FGModuleCat.hom_ext (LinearMap.restrictScalars_injective ℤ ?_)
    exact lTensor_comp f.hom.hom g.hom.hom

/-- The tensor functor acts by tensoring the underlying linear map on the left. -/
@[simp]
theorem tensorFunctor_map_hom_apply {X Y : FGModuleCat.{u} M.right} (f : X ⟶ Y)
    (t : (M.tensorFunctor h).obj X) :
    ((M.tensorFunctor h).map f).hom.hom t = lTensor ℤ M.carrier f.hom.hom t :=
  rfl

/-- The tensor functor acts on the source-space factor of a pure tensor. -/
@[simp↓]
theorem tensorFunctor_map_tmul {X Y : FGModuleCat.{u} M.right} (f : X ⟶ Y)
    (m : M.carrier) (x : X) :
    ((M.tensorFunctor h).map f).hom.hom (tmul ℤ M.right m x) =
      tmul ℤ M.right m (f.hom.hom x) := by
  rw [tensorFunctor_map_hom_apply, lTensor_tmul]

/-- Tensoring along the arrow is additive on maps of source spaces. -/
instance : (M.tensorFunctor h).Additive where
  map_add {X Y f g} := by
    refine FGModuleCat.hom_ext (LinearMap.restrictScalars_injective ℤ ?_)
    -- After restricting scalars the bundled maps are precisely the two left tensor maps.
    change lTensor ℤ M.carrier (f.hom.hom + g.hom.hom) =
      lTensor ℤ M.carrier f.hom.hom + lTensor ℤ M.carrier g.hom.hom
    exact BalancedTensorProduct.hom_ext fun m x ↦ by simp [tmul_add]

/-- The target dimension is the left dimension of the arrow bimodule times
the source dimension. -/
@[simp]
theorem finrank_tensorFunctor_obj (X : FGModuleCat.{u} M.right) :
    Module.finrank M.left ((M.tensorFunctor h).obj X) =
      Module.finrank M.left M.carrier * Module.finrank M.right X := by
  have : Module.Finite M.left M.carrier := M.finiteLeft_def.mp h
  refine (M.tensorEquivPi X).finrank_eq.trans ?_
  simp [Module.finrank_pi_fintype, Nat.mul_comm]

section Congr

open MulOpposite

variable {E D V W : Type u} [DivisionRing E] [DivisionRing D]
  [AddCommGroup V] [Module E V] [Module Dᵐᵒᵖ V] [SMulCommClass E Dᵐᵒᵖ V]
  [AddCommGroup W] [Module E W] [Module Dᵐᵒᵖ W] [SMulCommClass E Dᵐᵒᵖ W]
  (hV : (Arrow.mk E D V).FiniteLeft) (hW : (Arrow.mk E D W).FiniteLeft)
  (e : V ≃ₗ[E] W) (he : ∀ (b : D) m, e (op b • m) = op b • e m)

private noncomputable def tensorCongrEquiv (X : FGModuleCat.{u} D) :
    ((Arrow.mk E D V).tensorFunctor hV).obj X ≃ₗ[E]
      ((Arrow.mk E D W).tensorFunctor hW).obj X :=
  (BalancedTensorProduct.congr (A := D) (e.restrictScalars ℤ)
    (LinearEquiv.refl ℤ X) he (fun _ _ ↦ rfl)).toAddEquiv.toLinearEquiv
      (congr_smul_left E _ _ _ _ e.map_smul)

private theorem tensorCongrEquiv_tmul (X : FGModuleCat.{u} D) (m : V) (x : X) :
    tensorCongrEquiv hV hW e he X (tmul ℤ D m x) = tmul ℤ D (e m) x :=
  congr_tmul (e.restrictScalars ℤ) (LinearEquiv.refl ℤ X) he (fun _ _ ↦ rfl) m x

/-- A bimodule isomorphism fixing the two division rings induces a natural
isomorphism between the associated tensor functors. -/
noncomputable def tensorFunctorCongr :
    (Arrow.mk E D V).tensorFunctor hV ≅ (Arrow.mk E D W).tensorFunctor hW :=
  NatIso.ofComponents (fun X ↦ (tensorCongrEquiv hV hW e he X).toFGModuleCatIso) (by
    intro X Y f
    refine FGModuleCat.hom_ext (LinearMap.restrictScalars_injective ℤ ?_)
    refine BalancedTensorProduct.hom_ext fun m x ↦ ?_
    -- On abelian groups, the components apply the linear equivalence and
    -- tensorFunctor.map applies lTensor to the other factor.
    change tensorCongrEquiv hV hW e he Y (lTensor ℤ V f.hom.hom (tmul ℤ D m x)) =
      lTensor ℤ W f.hom.hom (tensorCongrEquiv hV hW e he X (tmul ℤ D m x))
    rw [lTensor_tmul, tensorCongrEquiv_tmul hV hW e he Y m _,
      tensorCongrEquiv_tmul hV hW e he X m x, lTensor_tmul])

/-- Transport along a bimodule isomorphism acts on the arrow factor. -/
@[simp↓]
theorem tensorFunctorCongr_hom_tmul (X : FGModuleCat.{u} D) (m : V) (x : X) :
    ((tensorFunctorCongr hV hW e he).hom.app X).hom.hom (tmul ℤ D m x) =
      tmul ℤ D (e m) x :=
  tensorCongrEquiv_tmul hV hW e he X m x

/-- Inverse transport applies the inverse isomorphism to the arrow factor. -/
@[simp↓]
theorem tensorFunctorCongr_inv_tmul (X : FGModuleCat.{u} D) (m : W) (x : X) :
    ((tensorFunctorCongr hV hW e he).inv.app X).hom.hom (tmul ℤ D m x) =
      tmul ℤ D (e.symm m) x := by
  -- The inverse component acts by the inverse linear equivalence.
  change (tensorCongrEquiv hV hW e he X).symm (tmul ℤ D m x) = _
  rw [LinearEquiv.symm_apply_eq, tensorCongrEquiv_tmul, LinearEquiv.apply_symm_apply]

end Congr

variable {M}

local notation "N" => M.leftDual.rightDual
local notation "hd" => M.leftDual.finiteLeft_rightDual_iff.mpr (M.finiteRight_leftDual_iff.mpr h)

private noncomputable def leftRightLinearEquiv : M.carrier ≃ₗ[M.left] (N).carrier :=
  (M.leftRightIso h).map.toLinearEquiv (fun a m ↦ by simpa using (M.leftRightIso h).map_left a m)

private theorem leftRightLinearEquiv_op_smul (b : M.right) (m : M.carrier) :
    letI : Module M.rightᵐᵒᵖ (N).carrier := (N).rightModule
    leftRightLinearEquiv h (MulOpposite.op b • m) =
      MulOpposite.op b • leftRightLinearEquiv h m := by
  simpa [leftRightLinearEquiv] using (M.leftRightIso h).map_right b m

/-- Evaluation induces a natural isomorphism on tensor functors. -/
noncomputable def leftRightTensorIso :
    M.tensorFunctor h ≅ (N).tensorFunctor hd := by
  letI : Module M.rightᵐᵒᵖ (N).carrier := (N).rightModule
  letI : SMulCommClass M.left M.rightᵐᵒᵖ (N).carrier := (N).commute
  exact tensorFunctorCongr h hd (leftRightLinearEquiv h) (leftRightLinearEquiv_op_smul h)

/-- On a pure tensor the isomorphism evaluates the arrow component. -/
@[simp↓]
theorem leftRightTensorIso_hom_tmul (X : FGModuleCat.{u} M.right) (m : M.carrier) (x : X) :
    letI : Module M.rightᵐᵒᵖ (N).carrier := (N).rightModule
    ((leftRightTensorIso h).hom.app X).hom.hom (tmul ℤ M.right m x) =
      tmul ℤ M.right ((M.leftRightIso h).map m) x := by
  let : Module M.rightᵐᵒᵖ (N).carrier := (N).rightModule
  let : SMulCommClass M.left M.rightᵐᵒᵖ (N).carrier := (N).commute
  exact tensorFunctorCongr_hom_tmul h hd (leftRightLinearEquiv h)
    (leftRightLinearEquiv_op_smul h) X m x

/-- Inverting the tensor isomorphism applies inverse evaluation to the arrow. -/
@[simp↓]
theorem leftRightTensorIso_inv_tmul (X : FGModuleCat.{u} M.right) (m : (N).carrier) (x : X) :
    letI : Module M.rightᵐᵒᵖ (N).carrier := (N).rightModule
    ((leftRightTensorIso h).inv.app X).hom.hom (tmul ℤ M.right m x) =
      tmul ℤ M.right ((M.leftRightIso h).map.symm m) x := by
  let : Module M.rightᵐᵒᵖ (N).carrier := (N).rightModule
  let : SMulCommClass M.left M.rightᵐᵒᵖ (N).carrier := (N).commute
  exact tensorFunctorCongr_inv_tmul h hd (leftRightLinearEquiv h)
    (leftRightLinearEquiv_op_smul h) X m x

end TauCeti.Species.Arrow
