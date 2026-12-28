/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic

/-!
# Additive homomorphisms with the topology of pointwise convergence as a topological module

For an additive group `M` and a topological additive group `N`, the additive homomorphisms
`M →+ N` with the topology of pointwise convergence (`TauCeti.PointwiseTopology.addTopology`) form
a topological additive group, and a topological module over every ring `R` acting continuously on
`N`. A basis `b` of `M` as a `ℤ`-module identifies `M →+ N` with the product `ι → N` by evaluation
at the basis vectors, and this identification is both `R`-linear and a homeomorphism
(`Module.Basis.addMonoidHomEquivFunL`). For `M` free of finite rank, `M →+ N` is therefore a finite
product of copies of `N`: it is locally compact when `N` is.

The main example is the space `Λ →+ ℂ` of central charges on a lattice `Λ ≅ ℤʳ`, which evaluation
at a basis identifies, `ℂ`-linearly and homeomorphically, with `ℂʳ`. Its real-linear extension
`W ↦ W_ℝ : ℝ ⊗[ℤ] Λ →ₗ[ℝ] ℂ` is continuous for the topology of pointwise convergence on the target
(`TauCeti.continuous_coe_toIntLinearMap_liftBaseChange`).

## Main definitions

* `Module.Basis.addMonoidHomEquivFunL`: evaluation at a `ℤ`-basis of `M` as an `R`-linear
  homeomorphism `(M →+ N) ≃L[R] (ι → N)`.

## Main results

* `TauCeti.PointwiseTopology.instIsTopologicalAddGroupAddMonoidHom` and
  `TauCeti.PointwiseTopology.instContinuousSMulAddMonoidHom`: `M →+ N` is a topological module.
* `TauCeti.PointwiseTopology.instLocallyCompactSpaceAddMonoidHom`: for `M` free of finite rank
  and `N` locally compact, `M →+ N` is locally compact.
* `TauCeti.continuous_coe_toIntLinearMap_liftBaseChange`: the extension of scalars
  `W ↦ W.toIntLinearMap.liftBaseChange A` is continuous for pointwise convergence.
-/

public section

open Topology
open scoped TauCeti.PointwiseTopology TensorProduct

namespace TauCeti.PointwiseTopology

variable {M N R : Type*}

instance instContinuousAddAddMonoidHom [AddZeroClass M] [AddCommMonoid N] [TopologicalSpace N]
    [ContinuousAdd N] : ContinuousAdd (M →+ N) :=
  isEmbedding_coeFn_addMonoidHom.isInducing.continuousAdd (FunLike.coeAddMonoidHom (M →+ N))

instance instIsTopologicalAddGroupAddMonoidHom [AddZeroClass M] [AddCommGroup N]
    [TopologicalSpace N] [IsTopologicalAddGroup N] : IsTopologicalAddGroup (M →+ N) :=
  isEmbedding_coeFn_addMonoidHom.isInducing.isTopologicalAddGroup (FunLike.coeAddMonoidHom (M →+ N))

instance instContinuousConstSMulAddMonoidHom [AddZeroClass M] [AddCommMonoid N]
    [TopologicalSpace N] [Monoid R] [DistribMulAction R N] [ContinuousConstSMul R N] :
    ContinuousConstSMul R (M →+ N) where
  continuous_const_smul c :=
    continuous_iff_addMonoidHom.2 fun x ↦ (continuous_eval_addMonoidHom x).const_smul c

instance instContinuousSMulAddMonoidHom [AddZeroClass M] [AddCommMonoid N] [TopologicalSpace N]
    [Monoid R] [TopologicalSpace R] [DistribMulAction R N] [ContinuousSMul R N] :
    ContinuousSMul R (M →+ N) where
  continuous_smul :=
    continuous_iff_addMonoidHom.2 fun x ↦
      continuous_fst.smul ((continuous_eval_addMonoidHom x).comp continuous_snd)

end TauCeti.PointwiseTopology

namespace Module.Basis

variable {ι M N : Type*} (R : Type*) [AddCommGroup M] [AddCommGroup N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [Semiring R] [Module R N]

/-- **Evaluation at a basis.** A basis `b` of the `ℤ`-module `M` identifies the additive
homomorphisms `M →+ N` with the families `ι → N`, by `W ↦ (i ↦ W (b i))`. This identification is
`R`-linear for every ring `R` acting on `N`, and a homeomorphism for the topology of pointwise
convergence on `M →+ N` and the product topology on `ι → N`. -/
noncomputable def addMonoidHomEquivFunL (b : Basis ι ℤ M) : (M →+ N) ≃L[R] (ι → N) where
  toLinearEquiv := (addMonoidHomLequivInt R).trans (b.constr R).symm
  continuous_toFun :=
    continuous_pi fun i ↦ TauCeti.PointwiseTopology.continuous_eval_addMonoidHom (b i)
  continuous_invFun := TauCeti.PointwiseTopology.continuous_iff_addMonoidHom.2 fun x ↦ by
    simp only [LinearEquiv.invFun_eq_symm, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
      addMonoidHomLequivInt_symm_apply, LinearMap.toAddMonoidHom_coe, b.constr_apply,
      Finsupp.sum]
    exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).zsmul _

@[simp]
theorem addMonoidHomEquivFunL_apply (b : Basis ι ℤ M) (W : M →+ N) (i : ι) :
    b.addMonoidHomEquivFunL R W i = W (b i) :=
  (rfl)

@[simp]
theorem addMonoidHomEquivFunL_symm_apply_self (b : Basis ι ℤ M) (f : ι → N) (i : ι) :
    (b.addMonoidHomEquivFunL R).symm f (b i) = f i :=
  b.constr_basis R f i

end Module.Basis

namespace TauCeti.PointwiseTopology

variable {M N : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] [AddCommGroup N]
  [TopologicalSpace N] [IsTopologicalAddGroup N]

/-- For `M` free of finite rank, `M →+ N` is homeomorphic to a finite power of `N`, so it is
locally compact when `N` is. -/
instance instLocallyCompactSpaceAddMonoidHom [LocallyCompactSpace N] :
    LocallyCompactSpace (M →+ N) :=
  ((Module.Free.chooseBasis ℤ M).addMonoidHomEquivFunL ℤ).toHomeomorph.isClosedEmbedding
    |>.locallyCompactSpace

end TauCeti.PointwiseTopology

namespace TauCeti

variable {M N : Type*} (A : Type*) [AddCommGroup M] [AddCommGroup N] [TopologicalSpace N]
  [ContinuousAdd N] [CommRing A] [Module A N] [ContinuousConstSMul A N]

/-- The extension of scalars `W ↦ W_A`, from `M →+ N` to `A`-linear maps `A ⊗[ℤ] M →ₗ[A] N`, is
continuous at each point of `A ⊗[ℤ] M`. -/
@[fun_prop]
theorem continuous_toIntLinearMap_liftBaseChange_apply (x : A ⊗[ℤ] M) :
    Continuous fun W : M →+ N ↦ W.toIntLinearMap.liftBaseChange A x := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    simp only [LinearMap.liftBaseChange_tmul, AddMonoidHom.coe_toIntLinearMap]
    exact (TauCeti.PointwiseTopology.continuous_eval_addMonoidHom m).const_smul a
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy

/-- The extension of scalars `W ↦ W_A`, from `M →+ N` to `A`-linear maps `A ⊗[ℤ] M →ₗ[A] N`, is
continuous for the topology of pointwise convergence on `A ⊗[ℤ] M →ₗ[A] N`, the topology induced
from the product topology on `A ⊗[ℤ] M → N`. -/
theorem continuous_coe_toIntLinearMap_liftBaseChange :
    Continuous fun W : M →+ N ↦ ⇑(W.toIntLinearMap.liftBaseChange A) :=
  continuous_pi (continuous_toIntLinearMap_liftBaseChange_apply A)

end TauCeti
