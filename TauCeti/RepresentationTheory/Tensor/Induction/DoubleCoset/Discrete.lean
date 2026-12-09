/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Mackey.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Restriction
public import TauCeti.RepresentationTheory.Tensor.Induction.DoubleCoset.Basic
public import TauCeti.RepresentationTheory.Tensor.Induction.Smooth
public import TauCeti.RepresentationTheory.Tensor.Pi.Discrete
public import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The Mackey formula for discrete tensor induction

Let `U` be an open subgroup of finite index of a topological group `G`, and let `V` be any
subgroup. This file lifts the Mackey formula for tensor induction,
`Subgroup.tensorInducedMackey`, to discrete continuous representations and to smooth discrete
representations: as discrete `V`-modules,

```text
Res_V (⨂Ind_U^G A)  ≅  ⨂_{VsU ∈ V\G/U} ⨂Ind_{V ∩ sUs⁻¹}^V (Res_{y ↦ s⁻¹ y s} A).
```

Each Mackey subgroup `V ⊓ sUs⁻¹` is open in `V` and of finite index there
(`Subgroup.isOpen_mackeySubgroup_subgroupOf`, `TauCeti.instIsFiniteRelIndexMackeySubgroup`), and
the conjugation `y ↦ s⁻¹ y s` into `U` is continuous (`Subgroup.continuous_mackeyToH`), so every
factor on the right is a discrete tensor induction of a discrete restriction, and the outer tensor
product is `TauCeti.DiscreteRep.piTensorProduct` over the finitely many double cosets. The
comparisons are natural in the coefficient representation.

The double-coset representatives `r` and the transversals `t D` of the Mackey subgroups are
data of the comparison, as in the algebraic statement; the transversal `s` of `U` is arbitrary.

## Main definitions

* `TauCeti.DiscreteRep.tensorInducedMackeyIso`: the Mackey comparison for discrete continuous
  representations.
* `TauCeti.DiscreteRep.tensorInducedMackeyIso_inv_apply_tprod` and
  `Subgroup.smoothTensorInducedMackeyIso_inv_apply_tprod`: inverse Mackey regrouping of pure
  tensors, using `Subgroup.tensorInducedMackey_symm_tprod`. The invariant diagonal computation is
  `Subgroup.smoothTensorInducedMackeyIso_inv_apply_tprod_const`.
* `Subgroup.ρ_smoothTensorInducedMackeyIso_inv_eq_self`: inverse Mackey regrouping preserves
  fixedness by a restricting subgroup element, by equivariance and the restriction action.
* `Subgroup.smoothTensorInducedMackeyModule`: the smooth orbitwise tensor representation.
  Its coefficient map `Subgroup.smoothTensorInducedMackeyModuleMap` applies the coefficient
  morphism in each slot, using the discrete restriction and tensor-induction functors.
  Its action tensors the discrete factor actions
  (`Subgroup.smoothTensorInducedMackeyModule_ρ_apply`), and the tensor of invariant diagonals is
  fixed (`Subgroup.smoothTensorInducedMackeyModule_ρ_tprod_diagonal`), using
  `DiscreteRep.piTensorProduct_ρ_apply` and `Representation.tensorInducedDiagonal`.
* `TauCeti.smoothTensorInducedMackeyIso`: the Mackey comparison for smooth discrete
  representations.

## References

* L. Evens, *A generalization of the transfer map in the cohomology of groups*,
  *Transactions of the American Mathematical Society* 108 (1963), §6.2.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace TauCeti

namespace DiscreteRep

variable {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {G : Type v} [Group G] [TopologicalSpace G] [ContinuousMul G]
  (U V : Subgroup G) (hU : IsOpen (U : Set G)) [U.FiniteIndex]
  (r : DoubleCoset.Quotient (V : Set G) (U : Set G) → G)
  (hr : ∀ D, DoubleCoset.mk V U (r D) = D)
  (t : ∀ D, ((mackeySubgroup (r D) U V).subgroupOf V).LeftTransversal)
  (s : U.LeftTransversal)

include hr in
/-- **The Mackey formula for discrete tensor induction.** Restricted to `V`, discrete tensor
induction from `U` to `G` is the tensor product, over the double cosets `V \ G / U`, of the
discrete tensor inductions from the Mackey subgroups `V ⊓ (r D) U (r D)⁻¹` to `V` of the
restrictions of `A` along `y ↦ (r D)⁻¹ y (r D)`. -/
noncomputable def tensorInducedMackeyIso (A : DiscreteRep.{u, v, w} R U) :
    piTensorProduct (fun D ↦
        tensorInduced _ (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D)
          (res (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D)) A)) ≅
      res V.subtype continuous_subtypeVal (tensorInduced U hU s A) where
  hom := (Subgroup.tensorInducedMackey U V r hr t A.ρ s).toIntertwiningMap
  inv := (Subgroup.tensorInducedMackey U V r hr t A.ρ s).symm.toIntertwiningMap
  hom_inv_id := Representation.IntertwiningMap.ext <| LinearMap.ext <|
    (Subgroup.tensorInducedMackey U V r hr t A.ρ s).symm_apply_apply
  inv_hom_id := Representation.IntertwiningMap.ext <| LinearMap.ext <|
    (Subgroup.tensorInducedMackey U V r hr t A.ρ s).apply_symm_apply

/-- The forward map of the discrete Mackey comparison is the algebraic Mackey comparison. -/
theorem tensorInducedMackeyIso_hom_toLinearMap (A : DiscreteRep.{u, v, w} R U) :
    (tensorInducedMackeyIso U V hU r hr t s A).hom.toLinearMap =
      (Subgroup.tensorInducedMackey U V r hr t A.ρ s).toLinearEquiv.toLinearMap := (rfl)

/-- The inverse map of the discrete Mackey comparison is the inverse algebraic Mackey
comparison. -/
theorem tensorInducedMackeyIso_inv_toLinearMap (A : DiscreteRep.{u, v, w} R U) :
    (tensorInducedMackeyIso U V hU r hr t s A).inv.toLinearMap =
      (Subgroup.tensorInducedMackey U V r hr t A.ρ s).symm.toLinearEquiv.toLinearMap := (rfl)

/-- On orbitwise pure tensors, the discrete Mackey comparison reads the Mackey coordinates of each
coset and corrects the factor by the difference between `s` and the Mackey-adapted transversal. -/
@[simp] theorem tensorInducedMackeyIso_hom_apply_tprod (A : DiscreteRep.{u, v, w} R U)
    (m : ∀ D : DoubleCoset.Quotient (V : Set G) (U : Set G),
      V ⧸ (mackeySubgroup (r D) U V).subgroupOf V → A.V) :
    (tensorInducedMackeyIso U V hU r hr t s A).hom.toLinearMap
        (PiTensorProduct.tprod R fun D ↦ PiTensorProduct.tprod R (m D)) =
      PiTensorProduct.tprod R fun q : G ⧸ U ↦
        A.ρ ((U.monomialChangeTransversal s (U.mackeyLeftTransversal V r hr t)).left q)
          (m ((mackeyQuotientEquiv U V r hr).symm q).1 ((mackeyQuotientEquiv U V r hr).symm q).2) :=
  Subgroup.tensorInducedMackey_tprod U V r hr t A.ρ s m

/-- The inverse discrete Mackey comparison undoes the transversal correction on each slot
of a pure tensor and regroups the slots over the double cosets. -/
@[simp] theorem tensorInducedMackeyIso_inv_apply_tprod (A : DiscreteRep.{u, v, w} R U)
    (m : G ⧸ U → A.V) :
    (tensorInducedMackeyIso U V hU r hr t s A).inv.toLinearMap
        (PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod R fun D ↦ PiTensorProduct.tprod R fun q ↦
        A.ρ (((U.monomialChangeTransversal s (U.mackeyLeftTransversal V r hr t)).left
          (mackeyQuotientEquiv U V r hr ⟨D, q⟩))⁻¹) (m (mackeyQuotientEquiv U V r hr ⟨D, q⟩)) := by
  rw [tensorInducedMackeyIso_inv_toLinearMap]
  exact U.tensorInducedMackey_symm_tprod V r hr t A.ρ s m

/-- The discrete Mackey comparison is natural in the coefficient representation. -/
@[reassoc]
theorem tensorInducedMackeyIso_hom_naturality {A B : DiscreteRep.{u, v, w} R U} (f : A ⟶ B) :
    (piTensorProductFunctor R V _).map (fun D ↦
        (tensorInductionFunctor _ (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D)).map
          ((resFunctor (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))).map f)) ≫
        (tensorInducedMackeyIso U V hU r hr t s B).hom =
      (tensorInducedMackeyIso U V hU r hr t s A).hom ≫
        (resFunctor V.subtype continuous_subtypeVal).map
          ((tensorInductionFunctor U hU s).map f) := by
  have e : ((piTensorProductFunctor R V _).map fun D ↦
      (tensorInductionFunctor _ (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D)).map
        ((resFunctor (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))).map f)).toLinearMap =
      PiTensorProduct.map fun _ ↦ PiTensorProduct.map fun _ ↦ f.toLinearMap :=
    (piTensorProductFunctor_map_toLinearMap _).trans (by
      simp only [tensorInductionFunctor_map,
        Representation.IntertwiningMap.tensorInduced_toLinearMap, resFunctor_map_toLinearMap]
      -- The two sides now differ only in how the factor modules are written: as the carriers of
      -- the tensor-induced restricted objects, or as `⨂[R] _, A.V`. These agree by definition
      -- (`tensorInduced_V`, `res_V`), which `simp` cannot rewrite inside the types.
      rfl)
  refine Representation.IntertwiningMap.ext <| LinearMap.ext fun z ↦ ?_
  -- Both composites unfold to the algebraic Mackey comparisons and factorwise maps; `e` rewrites
  -- the factorwise maps of the source into the form of the algebraic naturality theorem.
  exact (congrArg (fun z' ↦ Subgroup.tensorInducedMackey U V r hr t B.ρ s z')
    (LinearMap.congr_fun e z)).trans (Subgroup.tensorInducedMackey_naturality U V r hr t A.ρ f s z)

end DiscreteRep

variable {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U V : Subgroup G) (hU : IsOpen (U : Set G)) [U.FiniteIndex]
  (r : DoubleCoset.Quotient (V : Set G) (U : Set G) → G)
  (hr : ∀ D, DoubleCoset.mk V U (r D) = D)
  (t : ∀ D, ((mackeySubgroup (r D) U V).subgroupOf V).LeftTransversal)
  (s : U.LeftTransversal)

/-- The smooth representation on the tensor product over double cosets of the tensor-induced
restrictions of the coefficient representation `B`. -/
noncomputable abbrev _root_.Subgroup.smoothTensorInducedMackeyModule
    (B : SmoothDiscreteTopRep.{u, v, w} R U) :=
  (toSmoothDiscrete R V).obj (DiscreteRep.piTensorProduct fun D ↦
    DiscreteRep.tensorInduced _ (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D)
      (DiscreteRep.res (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))
        ((ofSmoothDiscrete R U).obj B)))

/-- Apply a morphism of smooth discrete coefficients in each slot of the orbitwise tensor. -/
noncomputable def _root_.Subgroup.smoothTensorInducedMackeyModuleMap
    {A B : SmoothDiscreteTopRep.{u, v, w} R U} (f : A ⟶ B) :
    U.smoothTensorInducedMackeyModule V hU r t A ⟶
      U.smoothTensorInducedMackeyModule V hU r t B :=
  (toSmoothDiscrete R V).map ((DiscreteRep.piTensorProductFunctor R V _).map fun D ↦
    (DiscreteRep.tensorInductionFunctor _ (U.isOpen_mackeySubgroup_subgroupOf V hU (r D))
      (t D)).map ((DiscreteRep.resFunctor (mackeyToH (r D) U V)
        (U.continuous_mackeyToH V (r D))).map ((ofSmoothDiscrete R U).map f)))

/-- On arbitrary orbitwise tensors the coefficient map tensors the underlying linear map in
each slot of each double coset factor. -/
@[simp]
theorem _root_.Subgroup.smoothTensorInducedMackeyModuleMap_apply
    {A B : SmoothDiscreteTopRep.{u, v, w} R U} (f : A ⟶ B)
    (z : (U.smoothTensorInducedMackeyModule V hU r t A).obj.V) :
    (U.smoothTensorInducedMackeyModuleMap V hU r t f).hom.hom z =
      PiTensorProduct.map (fun _ ↦ PiTensorProduct.map (fun _ ↦ f.hom.hom.toLinearMap)) z := by
  refine (toSmoothDiscrete_map_hom_hom_apply R V _ z).trans ?_
  refine (LinearMap.congr_fun (DiscreteRep.piTensorProductFunctor_map_toLinearMap _) z).trans ?_
  refine congrArg (fun maps ↦ PiTensorProduct.map maps z) (funext fun D ↦ ?_)
  let fD := (DiscreteRep.resFunctor (mackeyToH (r D) U V)
    (U.continuous_mackeyToH V (r D))).map ((ofSmoothDiscrete R U).map f)
  refine (Representation.IntertwiningMap.tensorInduced_toLinearMap fD (t D)).trans ?_
  exact congrArg (fun f' ↦ PiTensorProduct.map fun _ ↦ f')
    ((DiscreteRep.resFunctor_map_toLinearMap _ _ _).trans (ofSmoothDiscrete_map_toLinearMap R U f))

/-- The orbitwise smooth action tensors the discrete tensor-induced actions on each double
coset factor. -/
theorem _root_.Subgroup.smoothTensorInducedMackeyModule_ρ_apply
    (B : SmoothDiscreteTopRep.{u, v, w} R U) (g : V)
    (z : (U.smoothTensorInducedMackeyModule V hU r t B).obj.V) :
    (U.smoothTensorInducedMackeyModule V hU r t B).obj.ρ g z =
      PiTensorProduct.map (fun D ↦
        (DiscreteRep.tensorInduced _ (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D)
          (DiscreteRep.res (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))
            ((ofSmoothDiscrete R U).obj B))).ρ g) z := by
  refine (toSmoothDiscrete_obj_obj_ρ_apply _ g z).trans ?_
  exact DiscreteRep.piTensorProduct_ρ_apply _ g z

/-- The tensor of orbitwise diagonals of a `U`-invariant vector is fixed by each `g : V`. -/
theorem _root_.Subgroup.smoothTensorInducedMackeyModule_ρ_tprod_diagonal
    (B : SmoothDiscreteTopRep.{u, v, w} R U) {z : B.obj.V} (hinv : ∀ u, B.obj.ρ u z = z)
    (g : V) :
    (U.smoothTensorInducedMackeyModule V hU r t B).obj.ρ g
        (PiTensorProduct.tprod R (fun D ↦ PiTensorProduct.tprod R
          (fun _ : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V ↦ z))) =
      PiTensorProduct.tprod R (fun D ↦ PiTensorProduct.tprod R
        (fun _ : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V ↦ z)) := by
  let B' := (ofSmoothDiscrete R U).obj B
  have hB (u : U) : B'.ρ u z = z :=
    (ofSmoothDiscrete_obj_ρ_apply R U B u z).trans (hinv u)
  refine (U.smoothTensorInducedMackeyModule_ρ_apply V hU r t B g _).trans ?_
  refine (PiTensorProduct.map_tprod _ _).trans ?_
  congr 1
  funext D
  let C := DiscreteRep.res (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D)) B'
  have hC : z ∈ C.ρ.invariants := fun u ↦
    (DiscreteRep.res_ρ_apply _ _ B' u z).trans (hB _)
  refine (DiscreteRep.tensorInduced_ρ_apply _ _ (t D) C g _).trans ?_
  have h := (C.ρ.tensorInducedDiagonal (t D) ⟨z, hC⟩).property g
  simp only [Representation.coe_tensorInducedDiagonal] at h
  exact h

include hr in
/-- **The Mackey formula for smooth tensor induction.** Restricted to `V`, smooth tensor induction
from `U` to `G` is the tensor product, over the double cosets `V \ G / U`, of the smooth tensor
inductions from the Mackey subgroups `V ⊓ (r D) U (r D)⁻¹` to `V` of the restrictions of `A`
along `y ↦ (r D)⁻¹ y (r D)`. The tensor product is taken in discrete representations.

The source is built directly from the discrete orbit factors. The target uses the object forms
of `smoothTensorInductionFunctor_obj` and `smoothResFunctor_obj`. -/
noncomputable def smoothTensorInducedMackeyIso (A : SmoothDiscreteTopRep.{u, v, w} R U) :
    U.smoothTensorInducedMackeyModule V hU r t A ≅
      (toSmoothDiscrete R V).obj
        (DiscreteRep.res V.subtype continuous_subtypeVal
          ((ofSmoothDiscrete R G).obj
            ((toSmoothDiscrete R G).obj
              (DiscreteRep.tensorInduced U hU s ((ofSmoothDiscrete R U).obj A))))) :=
  (toSmoothDiscrete R V).mapIso
    (DiscreteRep.tensorInducedMackeyIso U V hU r hr t s ((ofSmoothDiscrete R U).obj A))

/-- The smooth Mackey comparison acts on arbitrary tensors by the algebraic Mackey comparison. -/
theorem smoothTensorInducedMackeyIso_hom_apply
    (A : SmoothDiscreteTopRep.{u, v, w} R U)
    (z : ⨂[R] D : DoubleCoset.Quotient (V : Set G) (U : Set G),
      ⨂[R] _ : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V, A.obj.V) :
    (smoothTensorInducedMackeyIso U V hU r hr t s A).hom.hom.hom z =
      Subgroup.tensorInducedMackey U V r hr t ((ofSmoothDiscrete R U).obj A).ρ s z := by
  unfold smoothTensorInducedMackeyIso
  exact (toSmoothDiscrete_map_hom_hom_apply R V
    (DiscreteRep.tensorInducedMackeyIso U V hU r hr t s ((ofSmoothDiscrete R U).obj A)).hom z).trans
    (LinearMap.congr_fun (DiscreteRep.tensorInducedMackeyIso_hom_toLinearMap
      U V hU r hr t s ((ofSmoothDiscrete R U).obj A)) z)

/-- The inverse smooth Mackey comparison acts on arbitrary tensors by the inverse algebraic
Mackey comparison. -/
theorem smoothTensorInducedMackeyIso_inv_apply
    (A : SmoothDiscreteTopRep.{u, v, w} R U) (z : ⨂[R] _ : G ⧸ U, A.obj.V) :
    (smoothTensorInducedMackeyIso U V hU r hr t s A).inv.hom.hom z =
      (Subgroup.tensorInducedMackey U V r hr t ((ofSmoothDiscrete R U).obj A).ρ s).symm z := by
  unfold smoothTensorInducedMackeyIso
  exact (toSmoothDiscrete_map_hom_hom_apply R V
    (DiscreteRep.tensorInducedMackeyIso U V hU r hr t s ((ofSmoothDiscrete R U).obj A)).inv z).trans
    (LinearMap.congr_fun (DiscreteRep.tensorInducedMackeyIso_inv_toLinearMap
      U V hU r hr t s ((ofSmoothDiscrete R U).obj A)) z)

/-- Inverse Mackey regrouping sends a vector in the smooth tensor induction fixed by
`g.val` to an orbitwise tensor fixed by `g : V`. -/
theorem _root_.Subgroup.ρ_smoothTensorInducedMackeyIso_inv_eq_self
    (B : SmoothDiscreteTopRep.{u, v, w} R U)
    {z : ((smoothTensorInductionFunctor R G U hU s).obj B).obj.V} (g : V)
    (hz : ((smoothTensorInductionFunctor R G U hU s).obj B).obj.ρ g.val z = z) :
    (U.smoothTensorInducedMackeyModule V hU r t B).obj.ρ g
        ((smoothTensorInducedMackeyIso U V hU r hr t s B).inv.hom.hom z) =
      (smoothTensorInducedMackeyIso U V hU r hr t s B).inv.hom.hom z := by
  let e := smoothTensorInducedMackeyIso U V hU r hr t s B
  simp only [smoothTensorInductionFunctor_obj] at hz
  -- Restriction keeps the underlying action and evaluates it at `g.val`.
  exact (TopRep.hom_comm_apply e.inv.hom g z).symm.trans (congrArg e.inv.hom.hom hz)

/-- The inverse smooth Mackey comparison applies the inverse transversal correction at each
coset and then regroups the factors over the double cosets. -/
@[simp]
theorem _root_.Subgroup.smoothTensorInducedMackeyIso_inv_apply_tprod
    (A : SmoothDiscreteTopRep.{u, v, w} R U) (m : G ⧸ U → A.obj.V) :
    (smoothTensorInducedMackeyIso U V hU r hr t s A).inv.hom.hom
        (PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod R fun D ↦ PiTensorProduct.tprod R fun q ↦
        A.obj.ρ (((U.monomialChangeTransversal s (U.mackeyLeftTransversal V r hr t)).left
          (mackeyQuotientEquiv U V r hr ⟨D, q⟩))⁻¹) (m (mackeyQuotientEquiv U V r hr ⟨D, q⟩)) := by
  refine (toSmoothDiscrete_map_hom_hom_apply R V
    (DiscreteRep.tensorInducedMackeyIso U V hU r hr t s ((ofSmoothDiscrete R U).obj A)).inv
    (PiTensorProduct.tprod R m)).trans ?_
  refine (DiscreteRep.tensorInducedMackeyIso_inv_apply_tprod U V hU r hr t s
    ((ofSmoothDiscrete R U).obj A) m).trans ?_
  exact congrArg (PiTensorProduct.tprod R) (funext fun D ↦
    congrArg (PiTensorProduct.tprod R) (funext fun q ↦ ofSmoothDiscrete_obj_ρ_apply R U A _ _))

/-- Inverse Mackey regrouping sends a diagonal tensor of a `U`-invariant vector to the tensor
of its diagonal tensors over the individual double cosets. -/
theorem _root_.Subgroup.smoothTensorInducedMackeyIso_inv_apply_tprod_const
    (A : SmoothDiscreteTopRep.{u, v, w} R U) {z : A.obj.V}
    (hz : ∀ g, A.obj.ρ g z = z) :
    (smoothTensorInducedMackeyIso U V hU r hr t s A).inv.hom.hom
        (PiTensorProduct.tprod R (fun _ : G ⧸ U ↦ z)) =
      PiTensorProduct.tprod R (fun D ↦
        PiTensorProduct.tprod R (fun _ : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V ↦ z)) := by
  refine (smoothTensorInducedMackeyIso_inv_apply U V hU r hr t s A _).trans ?_
  let ρ := ((ofSmoothDiscrete R U).obj A).ρ
  have hρ (g : U) : ρ g z = z := (ofSmoothDiscrete_obj_ρ_apply R U A g z).trans (hz g)
  apply (LinearEquiv.symm_apply_eq (U.tensorInducedMackey V r hr t ρ s).toLinearEquiv).2
  have h := U.tensorInducedMackey_tensorInducedDiagonal V r hr t ρ s ⟨z, hρ⟩
  simp only [Representation.coe_tensorInducedDiagonal] at h
  exact h.symm.trans (Representation.Equiv.toLinearEquiv_apply _ _).symm

/-- On arbitrary tensors, applying a coefficient map in every factor commutes with the smooth
Mackey comparison. -/
theorem smoothTensorInducedMackeyIso_hom_naturality_apply
    {A B : SmoothDiscreteTopRep.{u, v, w} R U} (f : A ⟶ B)
    (z : ⨂[R] D : DoubleCoset.Quotient (V : Set G) (U : Set G),
      ⨂[R] _ : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V, A.obj.V) :
    (smoothTensorInducedMackeyIso U V hU r hr t s B).hom.hom.hom
        (PiTensorProduct.map (fun _ ↦ PiTensorProduct.map (fun _ ↦ f.hom.hom.toLinearMap)) z) =
      PiTensorProduct.map (fun _ ↦ f.hom.hom.toLinearMap)
        ((smoothTensorInducedMackeyIso U V hU r hr t s A).hom.hom.hom z) := by
  rw [smoothTensorInducedMackeyIso_hom_apply, smoothTensorInducedMackeyIso_hom_apply,
    ← ofSmoothDiscrete_map_toLinearMap R U f]
  have h := Subgroup.tensorInducedMackey_naturality U V r hr t
    ((ofSmoothDiscrete R U).obj A).ρ ((ofSmoothDiscrete R U).map f) s z
  rw [← Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.tensorInduced_toLinearMap] at h
  exact h

/-- On orbitwise pure tensors, the smooth Mackey comparison reads the Mackey coordinates of each
coset and corrects the factor by the difference between `s` and the Mackey-adapted transversal. -/
@[simp] theorem smoothTensorInducedMackeyIso_hom_apply_tprod
    (A : SmoothDiscreteTopRep.{u, v, w} R U)
    (m : ∀ D : DoubleCoset.Quotient (V : Set G) (U : Set G),
      V ⧸ (mackeySubgroup (r D) U V).subgroupOf V → A.obj.V) :
    (smoothTensorInducedMackeyIso U V hU r hr t s A).hom.hom.hom
        (PiTensorProduct.tprod R fun D ↦ PiTensorProduct.tprod R (m D)) =
      PiTensorProduct.tprod R fun q : G ⧸ U ↦
        A.obj.ρ ((U.monomialChangeTransversal s (U.mackeyLeftTransversal V r hr t)).left q)
          (m ((mackeyQuotientEquiv U V r hr).symm q).1 ((mackeyQuotientEquiv U V r hr).symm q).2) :=
  -- The smooth comparison is `toSmoothDiscrete` applied to the discrete one, which keeps the
  -- underlying modules and maps by definition.
  DiscreteRep.tensorInducedMackeyIso_hom_apply_tprod U V hU r hr t s
    ((ofSmoothDiscrete R U).obj A) m

/-- The smooth Mackey comparison is natural in the coefficient representation. -/
@[reassoc]
theorem smoothTensorInducedMackeyIso_hom_naturality
    {A B : SmoothDiscreteTopRep.{u, v, w} R U} (f : A ⟶ B) :
    U.smoothTensorInducedMackeyModuleMap V hU r t f ≫
        (smoothTensorInducedMackeyIso U V hU r hr t s B).hom =
      (smoothTensorInducedMackeyIso U V hU r hr t s A).hom ≫
        (smoothResFunctor R V.subtype continuous_subtypeVal).map
          ((smoothTensorInductionFunctor R G U hU s).map f) := by
  simp only [smoothTensorInductionFunctor_map]
  apply ObjectProperty.hom_ext
  apply TopRep.hom_ext
  apply ContIntertwiningMap.toIntertwiningMap_injective
  -- After the rewrites every functor is a discrete one sandwiched between `ofSmoothDiscrete` and
  -- `toSmoothDiscrete`, whose round trips on maps are the identity by definition. So the
  -- underlying intertwining maps are those of the discrete naturality square.
  exact DiscreteRep.tensorInducedMackeyIso_hom_naturality U V hU r hr t s
    ((ofSmoothDiscrete R U).map f)

end TauCeti
