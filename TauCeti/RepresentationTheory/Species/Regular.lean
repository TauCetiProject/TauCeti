/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.End
public import TauCeti.RepresentationTheory.Species.Tensor
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton

/-!
# Recovering an arrow from its tensor functor

Evaluate a morphism out of the regular module at one and use the tensor unit.
Right multiplication on each regular module recovers the corresponding scalar action.
-/

public section

open CategoryTheory FGModuleCat MulOpposite TauCeti.BalancedTensorProduct

universe u

namespace TauCeti.Species.Arrow

variable {M : Arrow.{u}} (h : M.FiniteLeft)

attribute [local instance 100] BalancedTensorProduct.leftModule

/-- Maps from the regular target module to the tensor of the regular source module. -/
noncomputable def tensorRegularHomEquiv :
    M.carrier ≃+ (of M.left M.left ⟶ (M.tensorFunctor h).obj (of M.right M.right)) :=
  let X := (M.tensorFunctor h).obj (of M.right M.right)
  let e := (InducedCategory.homAddEquiv (X := of M.left M.left) (Y := X)).trans
    (ModuleCat.homSelfLinearEquiv ℕ X.obj).toAddEquiv
  (rid ℤ M.right M.carrier).symm.toAddEquiv.trans e.symm

@[simp]
theorem tensorRegularHomEquiv_symm_apply
    (f : of M.left M.left ⟶ (M.tensorFunctor h).obj (of M.right M.right)) :
    (tensorRegularHomEquiv h).symm f = rid ℤ M.right M.carrier (f.hom.hom 1) := by
  let X := (M.tensorFunctor h).obj (of M.right M.right)
  -- The induced-category equivalence sends f to the underlying module map f.hom.
  change rid ℤ M.right M.carrier (ModuleCat.homSelfLinearEquiv ℕ X.obj f.hom) = _
  rw [ModuleCat.homSelfLinearEquiv_apply]

@[simp]
theorem tensorRegularHomEquiv_apply (m : M.carrier) (x : M.left) :
    (tensorRegularHomEquiv h m).hom.hom x = tmul ℤ M.right (x • m) (1 : M.right) := by
  let X := (M.tensorFunctor h).obj (of M.right M.right)
  -- Forget the induced-category wrapper to evaluate the inverse at x.
  change ((ModuleCat.homSelfLinearEquiv ℕ X.obj).symm
    ((rid ℤ M.right M.carrier).symm m)).hom x = _
  rw [ModuleCat.homSelfLinearEquiv_symm_apply, rid_symm_apply]
  exact smul_tmul_left M.left x m (1 : M.right)

/-- Target scalars act by precomposition. -/
theorem tensorRegularHomEquiv_smul (a : M.left) (m : M.carrier) :
    tensorRegularHomEquiv h (a • m) =
      (regularEnd M.left (op a)).asHom ≫ tensorRegularHomEquiv h m := by
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  simp only [FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [regularEnd_apply, one_mul, tensorRegularHomEquiv_apply, tensorRegularHomEquiv_apply]
  simp only [one_smul]

/-- Source scalars act by postcomposition with the tensor of right multiplication. -/
theorem tensorRegularHomEquiv_op_smul (b : M.right) (m : M.carrier) :
    tensorRegularHomEquiv h (op b • m) =
      tensorRegularHomEquiv h m ≫ (M.tensorFunctor h).map (regularEnd M.right (op b)).asHom := by
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  simp only [FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [tensorRegularHomEquiv_apply, tensorRegularHomEquiv_apply, tensorFunctor_map_tmul]
  rw [regularEnd_apply]
  simp only [one_smul, one_mul, balance, smul_eq_mul, mul_one]

end TauCeti.Species.Arrow
