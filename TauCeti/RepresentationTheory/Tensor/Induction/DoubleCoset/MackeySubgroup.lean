/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Tensor.Induction.DoubleCoset.Contraction
public import TauCeti.RepresentationTheory.Tensor.Induction.PiResolution

/-!
# The restricted norm through the resolutions of the Mackey subgroups

Let `U` be a compact open subgroup of finite index in `G`, let `V ≤ G` be a subgroup and let
`A` be a smooth discrete `U`-representation killed by `2`. Restricted to `V`, the tensor-induced
resolution of `A` is the Mackey-decomposed complex: a tensor product over the double cosets
`D = V (r D) U` of the tensor inductions from the Mackey subgroups `W_D = V ⊓ (r D) U (r D)⁻¹`
to `V` of the restrictions of the resolution of `A` along `ψ_D : y ↦ (r D)⁻¹ y (r D)`. Pulling
cochains back along `ψ_D` in every slot (`TauCeti.smoothGradedResolutionResMap`) maps it to the
tensor product over the double cosets of the tensor-induced resolutions `Ind⊗_{W_D}^V P(ψ_D^* A)`
of the restricted coefficients (`TauCeti.smoothTensorInducedMackeyResolutionResMap`). This map
has degree zero, commutes with the differentials, lies over the Mackey comparison of the
coefficients, and carries the tensor of the orbitwise diagonals of a cocycle `z` to the tensor of
the diagonals of the pullbacks `ψ_D^* z`.

The double cosets form a type in the universe of `G`, while the classes of a tensor product of
contracted resolutions live in continuous cohomology formed at a universe parameter that records
the universe of the index type. So the double cosets are enumerated by a type `I : Type`, and the
tensor factors are reindexed along the enumeration
(`TauCeti.smoothTensorInducedMackeySubgroupResolutionMap`); the classes of the reindexed tensor
product then live in the same cohomology objects as the norm classes of their factors.

Consequently (`TauCeti.coeffMap_res_smoothTensorInducedDiagonalClass`), the restriction to `V`
of the norm class of `z`, read through the Mackey comparison of the coefficients, is the class of
`⨂_i (ψ_i^* z ⊗ ⋯ ⊗ ψ_i^* z)` in the contraction
`TauCeti.smoothTensorInducedPiResolutionContraction` of the tensor product of the Mackey
subgroups' tensor-induced resolutions. The cocycle `ψ_i^* z ⊗ ⋯ ⊗ ψ_i^* z` of the factor `i`
represents the norm from the Mackey subgroup to `V` of the pullback of `z`, so this is the form of
the double-coset formula for Evens' norm before the tensor product is split into a cup product.

## Main definitions

* `TauCeti.smoothTensorInducedMackeyResolutionResMap`: the comparison of the orbitwise complex
  with the tensor product of the Mackey subgroups' tensor-induced resolutions.
* `TauCeti.smoothTensorInducedMackeySubgroupResolutionMap`: the same comparison, with the double
  cosets enumerated by a type in the lowest universe.

## Main results

* `TauCeti.smoothTensorInducedMackeyResolutionResMap_hom_apply`: the comparison pulls back
  cochains in every slot of every orbit.
* `TauCeti.smoothTensorInducedMackeyResolutionDifferential_comp_resMap` and
  `TauCeti.smoothTensorInducedMackeyResolutionResMap_hom_augmentation`: it commutes with the
  differentials and with the augmentations.
* `TauCeti.coeffMap_res_smoothTensorInducedDiagonalClass`: the restriction of the norm class of a
  cocycle is the class of the tensor of the diagonals of its pullbacks to the Mackey subgroups.

## References

* L. Evens, *A generalization of the transfer map in the cohomology of groups*, Trans. Amer.
  Math. Soc. **108** (1963), §6, Proposition 2.
-/
public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u v w

variable {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U V : Subgroup G) (hU : IsOpen (U : Set G)) [U.FiniteIndex] [CompactSpace U]
  (r : DoubleCoset.Quotient (V : Set G) (U : Set G) → G)
  (hr : ∀ D, DoubleCoset.mk V U (r D) = D)
  (t : ∀ D, ((mackeySubgroup (r D) U V).subgroupOf V).LeftTransversal)
  (s : U.LeftTransversal) (A : SmoothDiscreteTopRep.{u, v, max v w} R U)
  [∀ D, CompactSpace ((mackeySubgroup (r D) U V).subgroupOf V)]

/-- **The comparison with the resolutions of the Mackey subgroups.** From the orbitwise tensor
product of the restricted total resolution of `A` to the tensor product, over the double cosets
`D`, of the tensor inductions from the Mackey subgroups of the total resolutions of the
restrictions `ψ_D^* A` of `A` along `ψ_D : y ↦ (r D)⁻¹ y (r D)`: in every slot of every orbit it
pulls cochains back along `ψ_D` (`TauCeti.smoothGradedResolutionResMap`). -/
noncomputable def smoothTensorInducedMackeyResolutionResMap :
    smoothTensorInducedMackeyResolutionModule U V hU r t A ⟶
      (toSmoothDiscrete R V).obj (DiscreteRep.piTensorProduct fun D ↦ (ofSmoothDiscrete R V).obj
        ((smoothTensorInducedGradedResolutionFunctor _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D)).obj
          ((smoothResFunctor R (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))).obj A))) :=
  (toSmoothDiscrete R V).map ((DiscreteRep.piTensorProductFunctor R V _).map fun D ↦
    (DiscreteRep.tensorInductionFunctor _ (U.isOpen_mackeySubgroup_subgroupOf V hU (r D))
      (t D)).map ((ofSmoothDiscrete R _).map (smoothGradedResolutionResMap
        (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D)) A)))

/-- The comparison with the resolutions of the Mackey subgroups pulls cochains back along
`ψ_D : y ↦ (r D)⁻¹ y (r D)` in every slot of every orbit. -/
theorem smoothTensorInducedMackeyResolutionResMap_hom_apply
    (z : (smoothTensorInducedMackeyResolutionModule U V hU r t A).obj.V) :
    (smoothTensorInducedMackeyResolutionResMap U V hU r t A).hom.hom z =
      PiTensorProduct.map (fun D ↦ PiTensorProduct.map fun _ ↦
        (smoothGradedResolutionResMap (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))
          A).hom.hom.toLinearMap) z := by
  refine (toSmoothDiscrete_map_hom_hom_apply R V _ z).trans ?_
  refine (LinearMap.congr_fun (DiscreteRep.piTensorProductFunctor_map_toLinearMap _) z).trans ?_
  refine congrArg (fun maps ↦ PiTensorProduct.map maps z) (funext fun D ↦ ?_)
  exact (Representation.IntertwiningMap.tensorInduced_toLinearMap _ (t D)).trans
    (congrArg (fun f ↦ PiTensorProduct.map fun _ ↦ f) (ofSmoothDiscrete_map_toLinearMap R _ _))

/-- The comparison with the resolutions of the Mackey subgroups carries the tensor of the
orbitwise diagonals of `z` to the tensor of the diagonals of its pullbacks to the Mackey
subgroups. -/
theorem smoothTensorInducedMackeyResolutionResMap_hom_tprod_diagonal
    (z : A.obj.gradedResolutionModule) :
    (smoothTensorInducedMackeyResolutionResMap U V hU r t A).hom.hom
        (PiTensorProduct.tprod R fun D ↦ PiTensorProduct.tprod R
          fun _ : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V ↦ z) =
      (PiTensorProduct.tprod R fun D ↦ PiTensorProduct.tprod R
        fun _ : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V ↦
          (smoothGradedResolutionResMap (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))
            A).hom.hom z :
        ((toSmoothDiscrete R V).obj (DiscreteRep.piTensorProduct fun D ↦ (ofSmoothDiscrete R V).obj
        ((smoothTensorInducedGradedResolutionFunctor _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D)).obj
          ((smoothResFunctor R (mackeyToH (r D) U V) (U.continuous_mackeyToH V
              (r D))).obj A)))).obj.V) :=
  (smoothTensorInducedMackeyResolutionResMap_hom_apply U V hU r t A _).trans <|
    (PiTensorProduct.map_tprod _ _).trans <|
      congrArg (PiTensorProduct.tprod R) (funext fun _ ↦ PiTensorProduct.map_tprod _ _)

/-- The comparison with the resolutions of the Mackey subgroups carries the orbitwise
augmentation of `A` to the augmentations of the tensor-induced resolutions of its restrictions to
the Mackey subgroups. -/
theorem smoothTensorInducedMackeyResolutionResMap_hom_augmentation
    (y : ⨂[R] D : DoubleCoset.Quotient (V : Set G) (U : Set G),
      ⨂[R] _ : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V, A.obj.V) :
    (smoothTensorInducedMackeyResolutionResMap U V hU r t A).hom.hom
        (PiTensorProduct.map (fun _ ↦ PiTensorProduct.map
          (fun _ ↦ A.obj.gradedResolutionAugmentation)) y) =
      PiTensorProduct.map (fun D ↦ ((ofSmoothDiscrete R V).map
        (smoothTensorInducedGradedResolutionAugmentationApp _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D) ((smoothResFunctor R (mackeyToH
              (r D) U V) (U.continuous_mackeyToH V (r D))).obj A))).toLinearMap) y := by
  have hc := PiTensorProduct.map_comp
    (fun D ↦ PiTensorProduct.map fun _ : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V ↦
      (smoothGradedResolutionResMap (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))
        A).hom.hom.toLinearMap)
    (fun D ↦ PiTensorProduct.map fun _ : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V ↦
      (smoothGradedResolutionAugmentationApp A).hom.hom.toLinearMap)
  have hD D : PiTensorProduct.map (fun _ : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V ↦
        (smoothGradedResolutionResMap (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))
          A).hom.hom.toLinearMap) ∘ₗ
      PiTensorProduct.map (fun _ : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V ↦
        (smoothGradedResolutionAugmentationApp A).hom.hom.toLinearMap) =
      ((ofSmoothDiscrete R V).map (smoothTensorInducedGradedResolutionAugmentationApp _
        (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D) ((smoothResFunctor R (mackeyToH
            (r D) U V) (U.continuous_mackeyToH V (r D))).obj A))).toLinearMap := by
    -- Pulling back an augmented coefficient augments the restricted coefficient.
    have hR : (smoothGradedResolutionResMap (mackeyToH (r D) U V)
        (U.continuous_mackeyToH V (r D)) A).hom.hom.toLinearMap ∘ₗ
          (smoothGradedResolutionAugmentationApp A).hom.hom.toLinearMap =
        (smoothGradedResolutionAugmentationApp ((smoothResFunctor R (mackeyToH (r D) U V)
            (U.continuous_mackeyToH V (r D))).obj A)).hom.hom.toLinearMap :=
      LinearMap.ext fun x ↦ (congrArg (smoothGradedResolutionResMap (mackeyToH (r D) U V)
        (U.continuous_mackeyToH V (r D)) A).hom.hom
          (smoothGradedResolutionAugmentationApp_hom_apply A x)).trans
        ((smoothGradedResolutionResMap_augmentation _ _ A x).trans
          (smoothGradedResolutionAugmentationApp_hom_apply ((smoothResFunctor R (mackeyToH
              (r D) U V) (U.continuous_mackeyToH V (r D))).obj A) x).symm)
    have hT : ((ofSmoothDiscrete R V).map (smoothTensorInducedGradedResolutionAugmentationApp _
        (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D) ((smoothResFunctor R (mackeyToH
            (r D) U V) (U.continuous_mackeyToH V (r D))).obj A))).toLinearMap =
          PiTensorProduct.map fun _ ↦ (smoothGradedResolutionAugmentationApp ((smoothResFunctor R
              (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))).obj A)).hom.hom.toLinearMap :=
      LinearMap.ext fun x ↦ (smoothTensorInducedGradedResolutionAugmentationApp_hom_apply _
        (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D) ((smoothResFunctor R (mackeyToH
            (r D) U V) (U.continuous_mackeyToH V (r D))).obj A) x).trans
          (congrArg (fun f ↦ PiTensorProduct.map (fun _ ↦ f) x)
            (LinearMap.ext (smoothGradedResolutionAugmentationApp_hom_apply ((smoothResFunctor R
                (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))).obj A))).symm)
    rw [hT, ← hR]
    exact (PiTensorProduct.map_comp _ _).symm
  have hA : A.obj.gradedResolutionAugmentation =
      (smoothGradedResolutionAugmentationApp A).hom.hom.toLinearMap :=
    (LinearMap.ext (smoothGradedResolutionAugmentationApp_hom_apply A)).symm
  rw [hA]
  exact (smoothTensorInducedMackeyResolutionResMap_hom_apply U V hU r t A _).trans
    ((LinearMap.congr_fun hc y).symm.trans
      (congrArg (fun maps ↦ PiTensorProduct.map maps y) (funext hD)))

section Grading

variable [Fintype (DoubleCoset.Quotient (V : Set G) (U : Set G))]
  [∀ D, Fintype (V ⧸ (mackeySubgroup (r D) U V).subgroupOf V)]

/-- The comparison with the resolutions of the Mackey subgroups preserves the total degree. -/
theorem isHomogeneous_smoothTensorInducedMackeyResolutionResMap :
    LinearMap.IsHomogeneous
      (smoothTensorInducedMackeyResolutionResMap U V hU r t A).hom.hom.toLinearMap
      (smoothTensorInducedMackeyResolutionPiece U V hU r t A)
      (PiTensorProduct.totalDegreePiece _ fun D ↦ smoothTensorInducedGradedResolutionPiece _
        (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D)
        ((smoothResFunctor R (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))).obj A))
      0 := by
  have h := PiTensorProduct.isHomogeneous_map fun D ↦ PiTensorProduct.isHomogeneous_map
    fun _ : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V ↦
      isHomogeneous_smoothGradedResolutionResMap (mackeyToH (r D) U V)
        (U.continuous_mackeyToH V (r D)) A
  simp only [Finset.sum_const_zero] at h
  exact LinearMap.isHomogeneous_def.2 fun p x hx ↦
    (congrArg (· ∈ _) (smoothTensorInducedMackeyResolutionResMap_hom_apply U V hU r t A x)).mpr
        (h.map_mem hx)

/-- The comparison with the resolutions of the Mackey subgroups commutes with the differentials:
both are iterated slot sums of total differentials, which commute with pulling back cochains. -/
theorem smoothTensorInducedMackeyResolutionDifferential_comp_resMap [Fintype (G ⧸ U)] :
    (smoothTensorInducedMackeyResolutionDifferential U V hU r hr t s A).hom ≫
        (smoothTensorInducedMackeyResolutionResMap U V hU r t A).hom =
      (smoothTensorInducedMackeyResolutionResMap U V hU r t A).hom ≫
        (smoothPiTensorProductDifferential.{u, v, max u w, v}
          (fun D ↦ (ofSmoothDiscrete R V).obj ((smoothTensorInducedGradedResolutionFunctor _
            (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D)).obj
            ((smoothResFunctor R (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))).obj A)))
          (fun D ↦ (ofSmoothDiscrete R V).map (smoothTensorInducedGradedResolutionDifferential _
            (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D)
            ((smoothResFunctor R (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))).obj
              A)))).hom := by
  have : DecidableEq (DoubleCoset.Quotient (V : Set G) (U : Set G)) := Classical.decEq _
  have : ∀ D, DecidableEq (V ⧸ (mackeySubgroup (r D) U V).subgroupOf V) :=
    fun _ ↦ Classical.decEq _
  have hg D : ((ofSmoothDiscrete R V).map (smoothTensorInducedGradedResolutionDifferential _
        (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D)
        ((smoothResFunctor R (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))).obj
          A))).toLinearMap ∘ₗ
      PiTensorProduct.map (fun _ : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V ↦
        (smoothGradedResolutionResMap (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))
          A).hom.hom.toLinearMap) =
      PiTensorProduct.map (fun _ : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V ↦
        (smoothGradedResolutionResMap (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))
          A).hom.hom.toLinearMap) ∘ₗ
        PiTensorProduct.slotSum (V ⧸ (mackeySubgroup (r D) U V).subgroupOf V)
          fun _ ↦ A.obj.gradedResolutionDifferential := by
    rw [ofSmoothDiscrete_map_smoothTensorInducedGradedResolutionDifferential_toLinearMap]
    exact PiTensorProduct.slotSum_comp_map _ fun _ ↦ LinearMap.ext fun x ↦
      (smoothGradedResolutionResMap_differential _ _ A x).symm
  ext z
  -- Composition in `TopRep` evaluates to composition of the underlying maps.
  change (smoothTensorInducedMackeyResolutionResMap U V hU r t A).hom.hom
      ((smoothTensorInducedMackeyResolutionDifferential U V hU r hr t s A).hom.hom z) =
    (smoothPiTensorProductDifferential _ _).hom.hom
      ((smoothTensorInducedMackeyResolutionResMap U V hU r t A).hom.hom z)
  refine (congrArg (smoothTensorInducedMackeyResolutionResMap U V hU r t A).hom.hom
    (smoothTensorInducedMackeyResolutionDifferential_apply U V hU r hr t s A z)).trans <|
      (smoothTensorInducedMackeyResolutionResMap_hom_apply U V hU r t A _).trans ?_
  refine Eq.trans ?_ (congrArg (smoothPiTensorProductDifferential _ _).hom.hom
    (smoothTensorInducedMackeyResolutionResMap_hom_apply U V hU r t A z)).symm
  refine Eq.trans ?_ (smoothPiTensorProductDifferential_apply _ _ _).symm
  exact (LinearMap.congr_fun (PiTensorProduct.slotSum_comp_map _ hg) z).symm

end Grading

section Enumeration

variable {I : Type} (e : DoubleCoset.Quotient (V : Set G) (U : Set G) ≃ I)

/-- **The comparison with the resolutions of the Mackey subgroups, enumerated.** The comparison
`TauCeti.smoothTensorInducedMackeyResolutionResMap` followed by reindexing the tensor factors along
an enumeration `e` of the double cosets by a type `I : Type`. Indexing by a type of the lowest
universe keeps the classes of the tensor product in the continuous cohomology objects in which
the norm classes of its factors live. -/
noncomputable def smoothTensorInducedMackeySubgroupResolutionMap [Finite I] :
    smoothTensorInducedMackeyResolutionModule U V hU r t A ⟶
      (toSmoothDiscrete R V).obj (DiscreteRep.piTensorProduct (fun i ↦ (ofSmoothDiscrete R V).obj
          ((smoothTensorInducedGradedResolutionFunctor _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))).obj
          ((smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
            (U.continuous_mackeyToH V (r (e.symm i)))).obj A)))) :=
  smoothTensorInducedMackeyResolutionResMap U V hU r t A ≫
    (toSmoothDiscrete R V).map (DiscreteRep.piTensorProductReindex (fun D ↦
        (ofSmoothDiscrete R V).obj ((smoothTensorInducedGradedResolutionFunctor _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D)).obj
          ((smoothResFunctor R (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))).obj A))) e :
      DiscreteRep.piTensorProduct (fun D ↦ (ofSmoothDiscrete R V).obj
          ((smoothTensorInducedGradedResolutionFunctor _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D)).obj
          ((smoothResFunctor R (mackeyToH (r D) U V) (U.continuous_mackeyToH V
              (r D))).obj A))) ⟶ DiscreteRep.piTensorProduct (fun i ↦ (ofSmoothDiscrete R V).obj
                  ((smoothTensorInducedGradedResolutionFunctor _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))).obj
          ((smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
            (U.continuous_mackeyToH V (r (e.symm i)))).obj A))))

/-- The enumerated comparison pulls cochains back to the Mackey subgroups in every slot and then
reindexes the double-coset factors along `e`. -/
theorem smoothTensorInducedMackeySubgroupResolutionMap_hom_apply [Finite I]
    (y : (smoothTensorInducedMackeyResolutionModule U V hU r t A).obj.V) :
    (smoothTensorInducedMackeySubgroupResolutionMap U V hU r t A e).hom.hom y =
      PiTensorProduct.reindex R _ e
        ((smoothTensorInducedMackeyResolutionResMap U V hU r t A).hom.hom y) :=
  (toSmoothDiscrete_map_hom_hom_apply R V _ _).trans
    (LinearMap.congr_fun (DiscreteRep.piTensorProductReindex_toLinearMap _ e) _)

/-- The enumerated comparison carries the tensor of the orbitwise diagonals of `z` to the tensor,
over the enumeration, of the diagonals of its pullbacks to the Mackey subgroups. -/
theorem smoothTensorInducedMackeySubgroupResolutionMap_hom_tprod_diagonal [Finite I]
    (z : A.obj.gradedResolutionModule) :
    (smoothTensorInducedMackeySubgroupResolutionMap U V hU r t A e).hom.hom
        (PiTensorProduct.tprod R fun D ↦ PiTensorProduct.tprod R
          fun _ : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V ↦ z) =
              (PiTensorProduct.tprod R fun i ↦ PiTensorProduct.tprod R
          fun _ : V ⧸ (mackeySubgroup (r (e.symm i)) U V).subgroupOf V ↦
            (smoothGradedResolutionResMap (mackeyToH (r (e.symm i)) U V)
              (U.continuous_mackeyToH V (r (e.symm i))) A).hom.hom z :
          ((toSmoothDiscrete R V).obj (DiscreteRep.piTensorProduct (fun i ↦
              (ofSmoothDiscrete R V).obj ((smoothTensorInducedGradedResolutionFunctor _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))).obj
          ((smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
            (U.continuous_mackeyToH V (r (e.symm i)))).obj A))))).obj.V) := by
  refine (smoothTensorInducedMackeySubgroupResolutionMap_hom_apply U V hU r t A e _).trans ?_
  refine (congrArg (PiTensorProduct.reindex R _ e)
    (smoothTensorInducedMackeyResolutionResMap_hom_tprod_diagonal U V hU r t A z)).trans ?_
  exact PiTensorProduct.reindex_tprod _ _

variable {n : ℕ} {z : A.obj.gradedResolutionModule}

include hr in
/-- The tensor, over the enumeration of the double cosets, of the diagonals of the pullbacks of a
cocycle of degree `n` has total degree `[G : U] * n`. -/
theorem tprod_smoothGradedResolutionResMap_mem_totalDegreePiece [Fintype I]
    [∀ D, Fintype (V ⧸ (mackeySubgroup (r D) U V).subgroupOf V)] [Fintype (G ⧸ U)]
    (hz : z ∈ A.obj.gradedResolutionPiece n) :
    (PiTensorProduct.tprod R fun i ↦ PiTensorProduct.tprod R
          fun _ : V ⧸ (mackeySubgroup (r (e.symm i)) U V).subgroupOf V ↦
            (smoothGradedResolutionResMap (mackeyToH (r (e.symm i)) U V)
              (U.continuous_mackeyToH V (r (e.symm i))) A).hom.hom z :
          ((toSmoothDiscrete R V).obj (DiscreteRep.piTensorProduct (fun i ↦
              (ofSmoothDiscrete R V).obj ((smoothTensorInducedGradedResolutionFunctor _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))).obj
          ((smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
            (U.continuous_mackeyToH V (r
                (e.symm i)))).obj A))))).obj.V) ∈ PiTensorProduct.totalDegreePiece I
                    (fun i ↦ smoothTensorInducedGradedResolutionPiece _
        (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))
        ((smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
          (U.continuous_mackeyToH V (r (e.symm i)))).obj A))
        (Fintype.card (G ⧸ U) * n : ℕ) := by
  have : Fintype (DoubleCoset.Quotient (V : Set G) (U : Set G)) := Fintype.ofEquiv I e.symm
  have h := (isHomogeneous_smoothTensorInducedMackeyResolutionResMap U V hU r t A).map_mem
    (U.tprod_diagonal_mem_smoothTensorInducedMackeyResolutionPiece V hU r hr t A hz)
  rw [add_zero] at h
  have h' := (PiTensorProduct.isHomogeneous_reindex e).map_mem h
  rw [add_zero] at h'
  rw [← smoothTensorInducedMackeySubgroupResolutionMap_hom_tprod_diagonal U V hU r t A e z]
  exact (congrArg (· ∈ _)
    (smoothTensorInducedMackeySubgroupResolutionMap_hom_apply U V hU r t A e _)).mpr h'

/-- The tensor, over the enumeration of the double cosets, of the diagonals of the pullbacks of a
`U`-invariant vector is `V`-invariant. -/
theorem piTensorProduct_ρ_tprod_smoothGradedResolutionResMap [Finite I]
    (hinv : ∀ u, A.obj.gradedResolutionTopRep.ρ u z = z) (g : V) :
    ((toSmoothDiscrete R V).obj (DiscreteRep.piTensorProduct (fun i ↦ (ofSmoothDiscrete R V).obj
        ((smoothTensorInducedGradedResolutionFunctor _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))).obj
          ((smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
            (U.continuous_mackeyToH V (r (e.symm i)))).obj A))))).obj.ρ g
                (PiTensorProduct.tprod R fun i ↦ PiTensorProduct.tprod R
          fun _ : V ⧸ (mackeySubgroup (r (e.symm i)) U V).subgroupOf V ↦
            (smoothGradedResolutionResMap (mackeyToH (r (e.symm i)) U V)
              (U.continuous_mackeyToH V (r (e.symm i))) A).hom.hom z :
          ((toSmoothDiscrete R V).obj (DiscreteRep.piTensorProduct (fun i ↦
              (ofSmoothDiscrete R V).obj ((smoothTensorInducedGradedResolutionFunctor _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))).obj
          ((smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
            (U.continuous_mackeyToH V (r (e.symm i)))).obj A))))).obj.V) =
                (PiTensorProduct.tprod R fun i ↦ PiTensorProduct.tprod R
          fun _ : V ⧸ (mackeySubgroup (r (e.symm i)) U V).subgroupOf V ↦
            (smoothGradedResolutionResMap (mackeyToH (r (e.symm i)) U V)
              (U.continuous_mackeyToH V (r (e.symm i))) A).hom.hom z :
          ((toSmoothDiscrete R V).obj (DiscreteRep.piTensorProduct (fun i ↦
              (ofSmoothDiscrete R V).obj ((smoothTensorInducedGradedResolutionFunctor _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))).obj
          ((smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
            (U.continuous_mackeyToH V (r (e.symm i)))).obj A))))).obj.V) := by
  have h := U.smoothTensorInducedMackeyModule_ρ_tprod_diagonal V hU r t
    (smoothGradedResolutionFunctor.obj A)
    (fun u ↦ (smoothGradedResolutionFunctor_obj_obj_ρ_apply A u z).trans (hinv u)) g
  rw [← smoothTensorInducedMackeySubgroupResolutionMap_hom_tprod_diagonal U V hU r t A e z]
  exact (TopRep.hom_comm_apply (smoothTensorInducedMackeySubgroupResolutionMap U V hU r t A e).hom
    g _).symm.trans (congrArg _ h)

/-- The tensor, over the enumeration of the double cosets, of the diagonals of the pullbacks of a
cocycle is a cocycle: pulling back commutes with the differential. -/
theorem smoothPiTensorProductDifferential_tprod_smoothGradedResolutionResMap [Fintype I]
    [∀ D, Fintype (V ⧸ (mackeySubgroup (r D) U V).subgroupOf V)]
    (hdz : A.obj.gradedResolutionDifferential z = 0) :
    (smoothPiTensorProductDifferential.{u, v, max u w, 0} (fun i ↦ (ofSmoothDiscrete R V).obj
        ((smoothTensorInducedGradedResolutionFunctor _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))).obj
          ((smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
            (U.continuous_mackeyToH V (r (e.symm i)))).obj A))) (fun i ↦ (ofSmoothDiscrete R V).map
                (smoothTensorInducedGradedResolutionDifferential _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))
          ((smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
            (U.continuous_mackeyToH V (r (e.symm i)))).obj A)))).hom.hom
                (PiTensorProduct.tprod R fun i ↦ PiTensorProduct.tprod R
          fun _ : V ⧸ (mackeySubgroup (r (e.symm i)) U V).subgroupOf V ↦
            (smoothGradedResolutionResMap (mackeyToH (r (e.symm i)) U V)
              (U.continuous_mackeyToH V (r (e.symm i))) A).hom.hom z :
          ((toSmoothDiscrete R V).obj (DiscreteRep.piTensorProduct (fun i ↦
              (ofSmoothDiscrete R V).obj ((smoothTensorInducedGradedResolutionFunctor _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))).obj
          ((smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
            (U.continuous_mackeyToH V (r (e.symm i)))).obj A))))).obj.V) = 0 := by
  have : DecidableEq I := Classical.decEq _
  refine (smoothPiTensorProductDifferential_apply _ _ _).trans
    (PiTensorProduct.slotSum_tprod_eq_zero _ _ fun i ↦ ?_)
  exact smoothTensorInducedGradedResolutionDifferential_tprod_const_eq_zero _
    (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i)) _
    ((smoothGradedResolutionResMap_differential _ _ A z).symm.trans
      (by rw [hdz]; exact map_zero _))

/-- The enumerated comparison with the resolutions of the Mackey subgroups preserves the total
degree. -/
theorem isHomogeneous_smoothTensorInducedMackeySubgroupResolutionMap [Fintype I]
    [Fintype (DoubleCoset.Quotient (V : Set G) (U : Set G))]
    [∀ D, Fintype (V ⧸ (mackeySubgroup (r D) U V).subgroupOf V)] :
    LinearMap.IsHomogeneous
    (smoothTensorInducedMackeySubgroupResolutionMap U V hU r t A e).hom.hom.toLinearMap
    (smoothTensorInducedMackeyResolutionPiece U V hU r t A)
    (PiTensorProduct.totalDegreePiece I fun i ↦ smoothTensorInducedGradedResolutionPiece _
      (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))
      ((smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
        (U.continuous_mackeyToH V (r (e.symm i)))).obj A)) 0 := by
  have h := (PiTensorProduct.isHomogeneous_reindex e).comp
    (isHomogeneous_smoothTensorInducedMackeyResolutionResMap U V hU r t A)
  rw [add_zero] at h
  exact LinearMap.isHomogeneous_def.2 fun p x hx ↦ (congrArg (· ∈ _)
    (smoothTensorInducedMackeySubgroupResolutionMap_hom_apply U V hU r t A e x)).mpr
      (h.map_mem hx)

/-- The enumerated comparison with the resolutions of the Mackey subgroups commutes with the
differentials. -/
theorem smoothTensorInducedMackeyResolutionDifferential_comp_subgroupResolutionMap [Fintype I]
    [∀ D, Fintype (V ⧸ (mackeySubgroup (r D) U V).subgroupOf V)] [Fintype (G ⧸ U)] :
    (smoothTensorInducedMackeyResolutionDifferential U V hU r hr t s A).hom ≫
      (smoothTensorInducedMackeySubgroupResolutionMap U V hU r t A e).hom =
    (smoothTensorInducedMackeySubgroupResolutionMap U V hU r t A e).hom ≫
      (smoothPiTensorProductDifferential.{u, v, max u w, 0} (fun i ↦ (ofSmoothDiscrete R V).obj
          ((smoothTensorInducedGradedResolutionFunctor _
        (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))).obj
        ((smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
          (U.continuous_mackeyToH V (r (e.symm i)))).obj A)))
        (fun i ↦ (ofSmoothDiscrete R V).map (smoothTensorInducedGradedResolutionDifferential _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))
          ((smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
            (U.continuous_mackeyToH V (r (e.symm i)))).obj A)))).hom := by
  have : Fintype (DoubleCoset.Quotient (V : Set G) (U : Set G)) := Fintype.ofEquiv I e.symm
  have : DecidableEq I := Classical.decEq _
  have : DecidableEq (DoubleCoset.Quotient (V : Set G) (U : Set G)) := Classical.decEq _
  ext y
  -- Composition in `TopRep` evaluates to composition of the underlying maps.
  change (smoothTensorInducedMackeySubgroupResolutionMap U V hU r t A e).hom.hom
      ((smoothTensorInducedMackeyResolutionDifferential U V hU r hr t s A).hom.hom y) =
    (smoothPiTensorProductDifferential _ _).hom.hom
      ((smoothTensorInducedMackeySubgroupResolutionMap U V hU r t A e).hom.hom y)
  have h := congrArg (fun f ↦ f.hom y)
    (smoothTensorInducedMackeyResolutionDifferential_comp_resMap U V hU r hr t s A)
  refine (smoothTensorInducedMackeySubgroupResolutionMap_hom_apply U V hU r t A e _).trans ?_
  refine (congrArg (PiTensorProduct.reindex R _ e) h).trans ?_
  refine (congrArg (PiTensorProduct.reindex R _ e)
    (smoothPiTensorProductDifferential_apply _ _ _)).trans ?_
  refine Eq.trans ?_ (congrArg (smoothPiTensorProductDifferential _ _).hom.hom
    (smoothTensorInducedMackeySubgroupResolutionMap_hom_apply U V hU r t A e y)).symm
  refine Eq.trans ?_ (smoothPiTensorProductDifferential_apply _ _ _).symm
  exact (LinearMap.congr_fun (PiTensorProduct.slotSum_comp_reindex _ e) _).symm
/-- The enumerated comparison with the resolutions of the Mackey subgroups lies over the enumerated
Mackey comparison of the coefficients: it carries the augmentation of the orbitwise contraction
to that of the contraction of the Mackey subgroups' resolutions. -/
theorem smoothTensorInducedMackeySubgroupResolutionMap_hom_ι [Fintype I] [LinearOrder I]
    [Fintype (DoubleCoset.Quotient (V : Set G) (U : Set G))]
    [∀ D, Fintype (V ⧸ (mackeySubgroup (r D) U V).subgroupOf V)] [Fintype (G ⧸ U)]
    [∀ D, LinearOrder (V ⧸ (mackeySubgroup (r D) U V).subgroupOf V)] [LinearOrder (G ⧸ U)]
    (hA : ∀ a : A.obj.V, a + a = 0) (x) :
        (smoothTensorInducedMackeySubgroupResolutionMap U V hU r t A e).hom.hom
    ((smoothTensorInducedMackeyResolutionContraction U V hU r hr t s A hA).ι.hom x).val =
      ((smoothTensorInducedPiResolutionContraction
      (fun i ↦ (mackeySubgroup (r (e.symm i)) U V).subgroupOf V)
      (fun i ↦ U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (fun i ↦ t (e.symm i))
      (fun i ↦ (smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
        (U.continuous_mackeyToH V (r (e.symm i)))).obj A)
      (fun _ ↦ hA)).ι.hom (((smoothTensorInducedMackeyIso U V hU r hr t s A).inv.hom ≫
      ((toSmoothDiscrete R V).map (DiscreteRep.piTensorProductReindex
          (fun D ↦ DiscreteRep.tensorInduced _
        (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D) ((ofSmoothDiscrete R _).obj
          ((smoothResFunctor R (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))).obj A))) e :
        DiscreteRep.piTensorProduct (fun D ↦ DiscreteRep.tensorInduced _
        (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D) ((ofSmoothDiscrete R _).obj
          ((smoothResFunctor R (mackeyToH (r D) U V) (U.continuous_mackeyToH V
              (r D))).obj A))) ⟶ DiscreteRep.piTensorProduct (fun i ↦ DiscreteRep.tensorInduced _
        (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))
          ((ofSmoothDiscrete R _).obj ((smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
            (U.continuous_mackeyToH V (r (e.symm i)))).obj A))))).hom).hom x)).val := by
  refine (smoothTensorInducedMackeySubgroupResolutionMap_hom_apply U V hU r t A e _).trans ?_
  refine (congrArg (PiTensorProduct.reindex R _ e) ((congrArg
    (smoothTensorInducedMackeyResolutionResMap U V hU r t A).hom.hom
      (smoothTensorInducedMackeyResolutionContraction_ι_apply U V hU r hr t s A hA x)).trans
        (smoothTensorInducedMackeyResolutionResMap_hom_augmentation U V hU r t A _))).trans ?_
  refine Eq.trans ?_ (smoothTensorInducedPiResolutionContraction_ι_apply _ _ _ _ _ _).symm
  refine Eq.trans ?_ (congrArg (PiTensorProduct.map _)
    ((toSmoothDiscrete_map_hom_hom_apply R V _ _).trans
      (LinearMap.congr_fun (DiscreteRep.piTensorProductReindex_toLinearMap _ e) _))).symm
  exact (PiTensorProduct.map_reindex _ e _).symm

/-- **The restriction of the norm through the Mackey subgroups.** Let `z` be a `U`-invariant
cocycle of degree `n` of the total resolution of coefficients `A` killed by `2`, and enumerate the
double cosets `V \ G / U` by `e`. The restriction to `V` of the norm class of `z`, read through the
Mackey comparison of the coefficients, is the class of `⨂_i (ψ_i^* z ⊗ ⋯ ⊗ ψ_i^* z)` in the
tensor product of the tensor-induced resolutions of the Mackey subgroups
`V ⊓ (r D) U (r D)⁻¹`, `D = e.symm i`, where `ψ_i^* z` is the pullback of `z` along
`y ↦ (r D)⁻¹ y (r D)`. Each factor `ψ_i^* z ⊗ ⋯ ⊗ ψ_i^* z` is the cocycle whose class is the norm
from the Mackey subgroup to `V` of the pullback of `z`. -/
theorem coeffMap_res_smoothTensorInducedDiagonalClass [Fintype I] [LinearOrder I]
    [∀ D, Fintype (V ⧸ (mackeySubgroup (r D) U V).subgroupOf V)] [Fintype (G ⧸ U)]
    [∀ D, LinearOrder (V ⧸ (mackeySubgroup (r D) U V).subgroupOf V)]
    (hA : ∀ a : A.obj.V, a + a = 0) (hdz : A.obj.gradedResolutionDifferential z = 0)
    (hinv : ∀ u, A.obj.gradedResolutionTopRep.ρ u z = z)
    (hz : z ∈ A.obj.gradedResolutionPiece n) :
    ContinuousCohomology.coeffMap ((smoothTensorInducedMackeyIso U V hU r hr t s A).inv.hom ≫
        ((toSmoothDiscrete R V).map (DiscreteRep.piTensorProductReindex
            (fun D ↦ DiscreteRep.tensorInduced _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D) ((ofSmoothDiscrete R _).obj
            ((smoothResFunctor R (mackeyToH (r D) U V) (U.continuous_mackeyToH V
                (r D))).obj A))) e :
          DiscreteRep.piTensorProduct (fun D ↦ DiscreteRep.tensorInduced _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D) ((ofSmoothDiscrete R _).obj
            ((smoothResFunctor R (mackeyToH (r D) U V) (U.continuous_mackeyToH V
                (r D))).obj A))) ⟶ DiscreteRep.piTensorProduct (fun i ↦ DiscreteRep.tensorInduced _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))
            ((ofSmoothDiscrete R _).obj ((smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
              (U.continuous_mackeyToH V (r (e.symm i)))).obj A))))).hom)
        (Fintype.card (G ⧸ U) * n) (ContinuousCohomology.res V _ (Fintype.card (G ⧸ U) * n)
          (smoothTensorInducedDiagonalClass U hU s A hA z hz hinv hdz)) =
      (smoothTensorInducedPiResolutionContraction
        (fun i ↦ (mackeySubgroup (r (e.symm i)) U V).subgroupOf V)
        (fun i ↦ U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (fun i ↦ t (e.symm i))
        (fun i ↦ (smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
          (U.continuous_mackeyToH V (r (e.symm i)))).obj A)
        (fun _ ↦ hA)).gradedCohomologyClass
        (PiTensorProduct.tprod R fun i ↦ PiTensorProduct.tprod R
          fun _ : V ⧸ (mackeySubgroup (r (e.symm i)) U V).subgroupOf V ↦
            (smoothGradedResolutionResMap (mackeyToH (r (e.symm i)) U V)
              (U.continuous_mackeyToH V (r (e.symm i))) A).hom.hom z)
        (tprod_smoothGradedResolutionResMap_mem_totalDegreePiece U V hU r hr t A e hz)
        (piTensorProduct_ρ_tprod_smoothGradedResolutionResMap U V hU r t A e hinv)
        (smoothPiTensorProductDifferential_tprod_smoothGradedResolutionResMap U V hU r t A e
            hdz) := by
  -- The norm is computed for any order on the cosets of `U`, and the class of the Mackey
  -- contraction needs `V` to be locally compact, which an open compact subgroup provides.
  have : Fintype (DoubleCoset.Quotient (V : Set G) (U : Set G)) := Fintype.ofEquiv I e.symm
  let : LinearOrder (G ⧸ U) := LinearOrder.lift' _ (Fintype.equivFin (G ⧸ U)).injective
  have : LocallyCompactSpace V :=
    (isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace
      ((mackeySubgroup (r
          (DoubleCoset.mk V U 1)) U V).subgroupOf V)))).locallyCompactSpace_of_mem_nhds_of_group
      ((U.isOpen_mackeySubgroup_subgroupOf V hU (r (DoubleCoset.mk V U 1))).mem_nhds (one_mem _))
  rw [U.res_smoothTensorInducedDiagonalClass V hU r hr t s A hA hdz hinv hz]
  -- The enumerated comparison has degree zero, commutes with the differentials and lies over the
  -- enumerated Mackey comparison of the coefficients.
  have key := TopRep.ResolutionContraction.coeffMap_gradedCohomologyClass
    (smoothTensorInducedMackeyResolutionContraction U V hU r hr t s A hA)
        (smoothTensorInducedPiResolutionContraction
        (fun i ↦ (mackeySubgroup (r (e.symm i)) U V).subgroupOf V)
        (fun i ↦ U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (fun i ↦ t (e.symm i))
        (fun i ↦ (smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
          (U.continuous_mackeyToH V (r (e.symm i)))).obj A)
        (fun _ ↦ hA))
    ((smoothTensorInducedMackeyIso U V hU r hr t s A).inv.hom ≫
        ((toSmoothDiscrete R V).map (DiscreteRep.piTensorProductReindex
            (fun D ↦ DiscreteRep.tensorInduced _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D) ((ofSmoothDiscrete R _).obj
            ((smoothResFunctor R (mackeyToH (r D) U V) (U.continuous_mackeyToH V
                (r D))).obj A))) e :
          DiscreteRep.piTensorProduct (fun D ↦ DiscreteRep.tensorInduced _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D) ((ofSmoothDiscrete R _).obj
            ((smoothResFunctor R (mackeyToH (r D) U V) (U.continuous_mackeyToH V
                (r D))).obj A))) ⟶ DiscreteRep.piTensorProduct (fun i ↦ DiscreteRep.tensorInduced _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))
            ((ofSmoothDiscrete R _).obj ((smoothResFunctor R (mackeyToH (r (e.symm i)) U V)
              (U.continuous_mackeyToH V (r (e.symm i)))).obj A))))).hom)
    (smoothTensorInducedMackeySubgroupResolutionMap U V hU r t A e).hom
    (isHomogeneous_smoothTensorInducedMackeySubgroupResolutionMap U V hU r t A e)
    (smoothTensorInducedMackeyResolutionDifferential_comp_subgroupResolutionMap U V hU r hr t s A e)
    (smoothTensorInducedMackeySubgroupResolutionMap_hom_ι U V hU r hr t s A e hA)
    (U.tprod_diagonal_mem_smoothTensorInducedMackeyResolutionPiece V hU r hr t A hz)
    (U.smoothTensorInducedMackeyModule_ρ_tprod_diagonal V hU r t
      (smoothGradedResolutionFunctor.obj A)
      (fun u ↦ (smoothGradedResolutionFunctor_obj_obj_ρ_apply A u z).trans (hinv u)))
    (U.smoothTensorInducedMackeyResolutionDifferential_tprod_diagonal_eq_zero V hU r hr t s A hdz)
  refine key.trans ?_
  congr 1
  exact smoothTensorInducedMackeySubgroupResolutionMap_hom_tprod_diagonal U V hU r t A e z

end Enumeration

end TauCeti
