/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Graded.Comparison
public import TauCeti.RepresentationTheory.Tensor.Induction.Diagonal
public import TauCeti.RepresentationTheory.Tensor.Induction.Smooth
public import TauCeti.LinearAlgebra.PiTensorProduct.Decomposition
import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.CoboundaryShift

/-!
# Tensor induction of the total coinduced resolution

Let `U` be a compact open finite-index subgroup of a topological group `G`, and let `A` be a
smooth discrete `U`-representation.  The shifted coinduced resolution of `A` has a smooth
discrete total object, so it can itself be tensor-induced from `U` to `G`.  This file names that
object and its augmentation from the tensor induction of `A`.

On a pure tensor, the augmentation applies the ordinary coinduced-resolution augmentation in
every coset coordinate, and the construction is natural in `A`.  Compatibility with changing the
transversal is the naturality of `TauCeti.smoothTensorInducedChangeTransversalIso`, applied to
the components of the augmentation.

When every element of `A` is its own additive inverse, the tensor-induced total resolution is a
contracted complex, on which Evens' multiplicative transfer is computed.  It is graded by total
degree, and its differential is the slot sum of the total differential, which applies it in one
coset factor at a time; it commutes with the action of `G` because the slot sum needs no signs
and so commutes with permuting the factors.  The tensor power of the contraction of the total
resolution by evaluation at `1`, with the slot homotopy for an order on the cosets, contracts it
onto the tensor induction of `A` (`TauCeti.smoothTensorInducedGradedResolutionContraction`).

For a `U`-invariant cocycle `z` of degree `n` of the total resolution of `A`, the diagonal tensor
`z ⊗ ⋯ ⊗ z`, with one factor for each of the `l` cosets, is a `G`-invariant cocycle of degree
`l * n`. Its class `TauCeti.smoothTensorInducedDiagonalClass` in `H^{l n}(G, Ind⊗ A)` is the norm
of `z` in the sense of Evens; it does not depend on the order on the cosets used to contract the
resolution.  It is invariant under chain endomorphisms of the total resolution over the identity
of `A`, since their tensor inductions are chain maps over the identity of `Ind⊗ A`. The norm is not
additive, but over a coefficient ring in which `2` generates a maximal ideal, such as `ℤ` for
trivial `𝔽₂` coefficients, such an endomorphism moves a nonzero cocycle `z` to `z + d w` for any
invariant `w`, so cohomologous cocycles have the same norm.

The tensor-induced resolution and the total resolution of `Ind⊗ A` are both contracted onto
`Ind⊗ A`, so the comparison theorem gives a morphism of degree zero between them over the identity
(`TauCeti.smoothTensorInducedGradedResolutionComparison`). It carries the diagonal tensor of `z` to
a cocycle of the total resolution whose class is the norm of `z`, which is the form in which a norm
is the input of a further norm.

## Main definitions

* `TauCeti.smoothTensorInducedGradedResolutionFunctor`: tensor induction of the total shifted
  coinduced resolution, functorially in the coefficients.
* `TauCeti.smoothTensorInducedGradedResolutionAugmentationApp`: the tensor-induced augmentation
  of a single coefficient object.
* `TauCeti.smoothTensorInducedGradedResolutionAugmentation`: the natural tensor-induced
  augmentation.
* `TauCeti.smoothTensorInducedGradedResolutionPiece` and
  `TauCeti.smoothTensorInducedGradedResolutionDifferential`: the total-degree grading and the
  slot-sum differential of the tensor-induced total resolution.
* `TauCeti.smoothTensorInducedGradedResolutionContraction`: its contraction onto the tensor
  induction of the coefficients, in characteristic two.
* `TauCeti.smoothTensorInducedDiagonalClass`: the class in `H^{l n}(G, Ind⊗ A)` of the diagonal
  tensor of a `U`-invariant cocycle of degree `n`.
* `TauCeti.smoothTensorInducedGradedResolutionComparison`: the comparison of the tensor-induced
  resolution with the total resolution of the tensor-induced coefficients.

## Main results

* `TauCeti.smoothTensorInducedGradedResolutionDifferential_sq`: in characteristic two the
  differential squares to zero.
* `TauCeti.slotSum_smoothTensorInducedGradedResolutionHomotopy_add`: the contraction identity.
* `TauCeti.smoothTensorInducedDiagonalClass_eq`: the class of the diagonal tensor does not depend
  on the order on the cosets: it equals the class computed through the contraction for any order.
* `TauCeti.gradedCohomologyClass_smoothTensorInducedGradedResolutionComparison`: the comparison
  carries the diagonal tensor of a cocycle to a cocycle of the total resolution representing its
  norm.
* `TauCeti.smoothTensorInducedDiagonalClass_eq_of_hom_apply_eq`: the norm is invariant under
  chain endomorphisms of the total resolution over the identity of the coefficients.
* `TauCeti.smoothTensorInducedDiagonalClass_eq_of_sub_eq_d`: cohomologous cocycles have the same
  norm, when `2` generates a maximal ideal of the coefficient ring.
* `Subgroup.smoothTensorInducedDiagonalClass_eq_degreeZeroClass`: in degree zero the norm of a
  cocycle with value `a` is the degree-zero class of the invariant tensor `a ⊗ ⋯ ⊗ a`.

## References

* L. Evens, *A generalization of the transfer map in the cohomology of groups*,
  Transactions of the American Mathematical Society 108 (1963), Sections 2--5.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v w

section SmoothFunctor

variable {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : Subgroup G) (hU : IsOpen (U : Set G)) (s : U.LeftTransversal) [U.FiniteIndex]
  [CompactSpace U]

namespace TauCeti

/-- Tensor induction from `U` to `G` of the total shifted coinduced resolution, functorially in
the smooth discrete coefficient object. -/
@[expose] noncomputable def smoothTensorInducedGradedResolutionFunctor :
    SmoothDiscreteTopRep.{u, v, max v w} R U ⥤
      SmoothDiscreteTopRep.{u, v, max u v w} R G :=
  smoothGradedResolutionFunctor ⋙ smoothTensorInductionFunctor R G U hU s

/-- The object map of the tensor-induced total resolution tensor-induces the total resolution of
the coefficient object.

This is not a simp lemma: rewriting the objects would take the pure-tensor evaluation lemma
`smoothTensorInducedGradedResolutionAugmentationApp_apply_tprod` out of simp-normal form. -/
theorem smoothTensorInducedGradedResolutionFunctor_obj
    (A : SmoothDiscreteTopRep.{u, v, max v w} R U) :
    (smoothTensorInducedGradedResolutionFunctor U hU s).obj A =
      (smoothTensorInductionFunctor R G U hU s).obj (smoothGradedResolutionFunctor.obj A) :=
  rfl

/-- The morphism map of the tensor-induced total resolution tensor-induces the induced map of
total resolutions. -/
@[simp]
theorem smoothTensorInducedGradedResolutionFunctor_map
    {A B : SmoothDiscreteTopRep.{u, v, max v w} R U} (f : A ⟶ B) :
    (smoothTensorInducedGradedResolutionFunctor U hU s).map f =
      (smoothTensorInductionFunctor R G U hU s).map (smoothGradedResolutionFunctor.map f) :=
  rfl

end TauCeti

namespace Subgroup

open TauCeti

/-- On carriers, the induced morphism of tensor-induced total resolutions applies the total
resolution map in each tensor factor. -/
theorem smoothTensorInducedGradedResolutionFunctor_map_hom_hom_apply
    {A B : SmoothDiscreteTopRep.{u, v, max v w} R U} (f : A ⟶ B)
    (x : ⨂[R] _ : G ⧸ U, A.obj.gradedResolutionModule) :
    ((smoothTensorInducedGradedResolutionFunctor U hU s).map f).hom.hom x =
      PiTensorProduct.map (fun _ ↦
        TopRep.gradedResolutionMap (ContinuousMonoidHom.id U) f.hom) x := by
  have hg : (smoothGradedResolutionFunctor.map f).hom.hom.toLinearMap =
      TopRep.gradedResolutionMap (ContinuousMonoidHom.id U) f.hom := by
    rw [smoothGradedResolutionFunctor_map]
    exact LinearMap.ext (TopRep.gradedResolutionTopRepMap_apply f.hom)
  exact (smoothTensorInductionFunctor_map_hom_hom_apply R G U hU s
    (smoothGradedResolutionFunctor.map f) x).trans
      (congrArg (fun g ↦ PiTensorProduct.map (fun _ : G ⧸ U ↦ g) x) hg)

/-- On a pure tensor, the induced morphism applies the total resolution map in each coset
coordinate. -/
-- Evaluate pure tensors before the functor-map simp rules expand the smooth-discrete dictionary.
@[simp↓]
theorem smoothTensorInducedGradedResolutionFunctor_map_hom_hom_apply_tprod
    {A B : SmoothDiscreteTopRep.{u, v, max v w} R U} (f : A ⟶ B)
    (x : G ⧸ U → A.obj.gradedResolutionModule) :
    ((smoothTensorInducedGradedResolutionFunctor U hU s).map f).hom.hom
        (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R fun i ↦
        TopRep.gradedResolutionMap (ContinuousMonoidHom.id U) f.hom (x i) :=
  (smoothTensorInducedGradedResolutionFunctor_map_hom_hom_apply U hU s f _).trans
    (PiTensorProduct.map_tprod _ _)

end Subgroup

end SmoothFunctor

namespace TauCeti

section Augmentation

variable {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : Subgroup G) (hU : IsOpen (U : Set G)) (s : U.LeftTransversal) [U.FiniteIndex]
  [CompactSpace U]

/-- The action of `G` on the tensor-induced total resolution is tensor induction of the action of
`U` on the total resolution. -/
theorem smoothTensorInducedGradedResolutionFunctor_obj_ρ_apply
    (A : SmoothDiscreteTopRep.{u, v, max v w} R U) (g : G)
    (x : ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj.V) :
    ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj.ρ g x =
      U.tensorInducedRepresentation s
        ((ofSmoothDiscrete R U).obj (smoothGradedResolutionFunctor.obj A)).ρ g x :=
  -- `toSmoothDiscrete` keeps the action of the discrete tensor induction.
  DiscreteRep.tensorInduced_ρ_apply U hU s _ g x

/-- The action of `G` on the tensor-induced total resolution is tensor induction of the action
`TopRep.gradedResolutionRepresentation` of `U` on the total resolution, with no passage through the
smooth-discrete dictionary. -/
theorem smoothTensorInducedGradedResolutionFunctor_obj_ρ_apply'
    (A : SmoothDiscreteTopRep.{u, v, max v w} R U) (g : G)
    (x : ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj.V) :
    ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj.ρ g x =
      U.tensorInducedRepresentation s A.obj.gradedResolutionRepresentation g x := by
  have hρ : ((ofSmoothDiscrete R U).obj (smoothGradedResolutionFunctor.obj A)).ρ =
      A.obj.gradedResolutionRepresentation :=
    MonoidHom.ext fun u ↦ LinearMap.ext fun y ↦
      (ofSmoothDiscrete_obj_ρ_apply R U _ u y).trans
        ((smoothGradedResolutionFunctor_obj_obj_ρ_apply A u y).trans
          (A.obj.gradedResolutionTopRep_ρ_apply u y))
  exact (smoothTensorInducedGradedResolutionFunctor_obj_ρ_apply U hU s A g x).trans
    (congrArg (fun ρ ↦ U.tensorInducedRepresentation s ρ g x) hρ)

/-- Tensor induction of the coefficient augmentation into the total shifted coinduced
resolution.

The source is written in the simp-normal form produced by `smoothTensorInductionFunctor_obj`, so
that the pure-tensor computation rule below can be a simp lemma. -/
noncomputable def smoothTensorInducedGradedResolutionAugmentationApp
    (A : SmoothDiscreteTopRep.{u, v, max v w} R U) :
    (toSmoothDiscrete R G).obj
        (DiscreteRep.tensorInduced U hU s ((ofSmoothDiscrete R U).obj A)) ⟶
      (smoothTensorInducedGradedResolutionFunctor U hU s).obj A :=
  (smoothTensorInductionFunctor R G U hU s).map (smoothGradedResolutionAugmentationApp A)

/-- On a pure tensor, the tensor-induced augmentation applies the coinduced-resolution
augmentation in every coset coordinate. -/
@[simp]
theorem smoothTensorInducedGradedResolutionAugmentationApp_apply_tprod
    (A : SmoothDiscreteTopRep.{u, v, max v w} R U) (x : G ⧸ U → A.obj.V) :
    (smoothTensorInducedGradedResolutionAugmentationApp U hU s A).hom.hom
        (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R fun i ↦ A.obj.gradedResolutionAugmentation (x i) :=
  -- The discrete functor is sandwiched between `ofSmoothDiscrete` and `toSmoothDiscrete`, whose
  -- round trips on maps are the identity by definition because `discreteRepEquivSmoothTopRep`
  -- has identity unit and counit components.
  (Representation.IntertwiningMap.tensorInduced_apply_tprod
    ((ofSmoothDiscrete R U).map (smoothGradedResolutionAugmentationApp A)) s x).trans <|
      congrArg (PiTensorProduct.tprod R) <| funext fun i ↦
        smoothGradedResolutionAugmentationApp_hom_apply A (x i)

/-- The tensor-induced coefficient augmentations, as a natural transformation into the
tensor-induced total resolution: the right whiskering of `smoothGradedResolutionAugmentation` by
smooth tensor induction. -/
noncomputable def smoothTensorInducedGradedResolutionAugmentation :
    smoothTensorInductionFunctor R G U hU s ⟶
      smoothTensorInducedGradedResolutionFunctor U hU s :=
  Functor.whiskerRight smoothGradedResolutionAugmentation
    (smoothTensorInductionFunctor R G U hU s)

/-- The component of the tensor-induced augmentation is the named tensor-induced augmentation. -/
@[simp]
theorem smoothTensorInducedGradedResolutionAugmentation_app
    (A : SmoothDiscreteTopRep.{u, v, max v w} R U) :
    (smoothTensorInducedGradedResolutionAugmentation U hU s).app A =
      smoothTensorInducedGradedResolutionAugmentationApp U hU s A := by
  rw [smoothTensorInducedGradedResolutionAugmentation, Functor.whiskerRight_app,
    smoothGradedResolutionAugmentation_app, smoothTensorInducedGradedResolutionAugmentationApp]

/-- The tensor-induced augmentation applies the coinduced-resolution augmentation in every coset
factor.

This is not a simp lemma, so that `smoothTensorInducedGradedResolutionAugmentationApp_apply_tprod`
still evaluates the augmentation on pure tensors. -/
theorem smoothTensorInducedGradedResolutionAugmentationApp_hom_apply
    (A : SmoothDiscreteTopRep.{u, v, max v w} R U) (x : ⨂[R] _ : G ⧸ U, A.obj.V) :
    (smoothTensorInducedGradedResolutionAugmentationApp U hU s A).hom.hom x =
      PiTensorProduct.map (fun _ ↦ A.obj.gradedResolutionAugmentation) x := by
  have hf : ((ofSmoothDiscrete R U).map (smoothGradedResolutionAugmentationApp A)).toLinearMap =
      A.obj.gradedResolutionAugmentation :=
    (ofSmoothDiscrete_map_toLinearMap _ _ _).trans
      (LinearMap.ext (smoothGradedResolutionAugmentationApp_hom_apply A))
  -- The bundled augmentation is tensor induction of the augmentation, through the dictionary
  -- functors, whose round trips on maps are the identity by definition.
  exact (LinearMap.congr_fun (Representation.IntertwiningMap.tensorInduced_toLinearMap
      ((ofSmoothDiscrete R U).map (smoothGradedResolutionAugmentationApp A)) s) x).trans
    (congrArg (fun φ ↦ PiTensorProduct.map (fun _ : G ⧸ U ↦ φ) x) hf)

end Augmentation

/-! ### The contracted tensor-induced resolution -/

section Contraction

section PieceAndDifferential

variable {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : Subgroup G) (hU : IsOpen (U : Set G)) (s : U.LeftTransversal) [U.FiniteIndex]
  [CompactSpace U] (A : SmoothDiscreteTopRep.{u, v, max v w} R U) [Fintype (G ⧸ U)]

/-- The **total-degree grading** of the tensor-induced total resolution: a pure tensor of
homogeneous factors has the sum of their degrees. -/
noncomputable abbrev smoothTensorInducedGradedResolutionPiece :
    ℤ → Submodule R ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj.V :=
  PiTensorProduct.totalDegreePiece (G ⧸ U) (fun _ ↦ A.obj.gradedResolutionPiece)

/-- The total-degree pieces decompose the tensor-induced resolution. Thus a degreewise
comparison out of this resolution assembles into a map on its whole underlying module. -/
noncomputable instance smoothTensorInducedGradedResolutionPieceDecomposition :
    DirectSum.Decomposition (smoothTensorInducedGradedResolutionPiece U hU s A) := by
  exact PiTensorProduct.totalDegreePieceDecomposition _
    (hℳ := fun _ ↦ A.obj.isInternal_gradedResolutionPiece.chooseDecomposition)

/-- The action of `G` on the tensor-induced total resolution preserves the total degree. -/
theorem smoothTensorInducedGradedResolutionPiece_ρ_mem (n : ℤ) (g : G)
    (x : ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj.V)
    (hx : x ∈ smoothTensorInducedGradedResolutionPiece U hU s A n) :
    ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj.ρ g x ∈
      smoothTensorInducedGradedResolutionPiece U hU s A n := by
  let B := (ofSmoothDiscrete R U).obj ((smoothGradedResolutionFunctor (R := R)).obj A)
  have hB (u : U) :
      LinearMap.IsHomogeneous (B.ρ u) A.obj.gradedResolutionPiece
        A.obj.gradedResolutionPiece 0 :=
    LinearMap.isHomogeneous_def.2 fun p y hy ↦
      (congrArg₂ (· ∈ A.obj.gradedResolutionPiece ·)
        ((ofSmoothDiscrete_obj_ρ_apply R U _ u y).trans
          (smoothGradedResolutionFunctor_obj_obj_ρ_apply A u y)) (add_zero p)).mpr
        (A.obj.gradedResolutionTopRep_ρ_mem p u y hy)
  have h := (B.ρ.isHomogeneous_wreathTensor hB (U.monomialHom s g)).map_mem hx
  rw [add_zero] at h
  rw [smoothTensorInducedGradedResolutionFunctor_obj_ρ_apply]
  exact (congrArg (· ∈ smoothTensorInducedGradedResolutionPiece U hU s A n)
    (Subgroup.tensorInducedRepresentation_apply U s B.ρ g x)).mpr h

/-- The **differential of the tensor-induced total resolution**: the slot sum of the total
differential, which applies it in one coset factor at a time. It is a complex in characteristic
two (`TauCeti.smoothTensorInducedGradedResolutionDifferential_sq`). -/
noncomputable def smoothTensorInducedGradedResolutionDifferential :
    (smoothTensorInducedGradedResolutionFunctor U hU s).obj A ⟶
      (smoothTensorInducedGradedResolutionFunctor U hU s).obj A :=
  letI := Classical.decEq (G ⧸ U)
  (toSmoothDiscrete R G).map
    (((ofSmoothDiscrete R U).map (smoothGradedResolutionDifferential A)).tensorInducedSlotSum s :
      DiscreteRep.tensorInduced U hU s _ ⟶ DiscreteRep.tensorInduced U hU s _)

/-- The differential of the tensor-induced total resolution is the slot sum of the total
differential. -/
@[simp]
theorem smoothTensorInducedGradedResolutionDifferential_apply [DecidableEq (G ⧸ U)]
    (z : ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj.V) :
    (smoothTensorInducedGradedResolutionDifferential U hU s A).hom.hom z =
      PiTensorProduct.slotSum (G ⧸ U) (fun _ ↦ A.obj.gradedResolutionDifferential) z := by
  obtain rfl : ‹DecidableEq (G ⧸ U)› = Classical.decEq _ := Subsingleton.elim _ _
  let := Classical.decEq (G ⧸ U)
  have hf : ((ofSmoothDiscrete R U).map (smoothGradedResolutionDifferential A)).toLinearMap =
      A.obj.gradedResolutionDifferential :=
    (ofSmoothDiscrete_map_toLinearMap _ _ _).trans
      (LinearMap.ext (smoothGradedResolutionDifferential_hom_apply A))
  exact (toSmoothDiscrete_map_hom_hom_apply R G _ z).trans <|
    (LinearMap.congr_fun (Representation.IntertwiningMap.tensorInducedSlotSum_toLinearMap _ s)
      z).trans (congrArg (fun φ ↦ PiTensorProduct.slotSum (G ⧸ U) (fun _ ↦ φ) z) hf)

/-- As an endomorphism of the discrete tensor-induced total resolution, the differential is the
slot sum of the total differential. -/
theorem ofSmoothDiscrete_map_smoothTensorInducedGradedResolutionDifferential_toLinearMap
    [DecidableEq (G ⧸ U)] :
    ((ofSmoothDiscrete R G).map
        (smoothTensorInducedGradedResolutionDifferential U hU s A)).toLinearMap =
      PiTensorProduct.slotSum (G ⧸ U) fun _ ↦ A.obj.gradedResolutionDifferential :=
  LinearMap.ext (smoothTensorInducedGradedResolutionDifferential_apply U hU s A)

/-- The differential of the tensor-induced total resolution raises the total degree by one. -/
theorem isHomogeneous_smoothTensorInducedGradedResolutionDifferential :
    LinearMap.IsHomogeneous
      (smoothTensorInducedGradedResolutionDifferential U hU s A).hom.hom.toLinearMap
      (smoothTensorInducedGradedResolutionPiece U hU s A)
      (smoothTensorInducedGradedResolutionPiece U hU s A) 1 := by
  classical
  have h := PiTensorProduct.isHomogeneous_slotSum (ι := G ⧸ U)
    (fun _ ↦ A.obj.isHomogeneous_gradedResolutionDifferential)
  exact LinearMap.isHomogeneous_def.2 fun n x hx ↦
    (congrArg (· ∈ smoothTensorInducedGradedResolutionPiece U hU s A (n + 1))
      (smoothTensorInducedGradedResolutionDifferential_apply U hU s A x)).mpr (h.map_mem hx)

/-- **The tensor-induced total resolution is a complex in characteristic two**: if every
coefficient is its own additive inverse, its differential squares to zero. Applying the total
differential in two distinct coset factors gives the same term in either order, and these terms
cancel in pairs. -/
theorem smoothTensorInducedGradedResolutionDifferential_sq (hA : ∀ a : A.obj.V, a + a = 0) :
    (smoothTensorInducedGradedResolutionDifferential U hU s A).hom ≫
      (smoothTensorInducedGradedResolutionDifferential U hU s A).hom = 0 := by
  classical
  ext z
  have h := LinearMap.congr_fun (PiTensorProduct.slotSum_comp_slotSum (ι := G ⧸ U) (R := R)
    (fun _ ↦ A.obj.gradedResolutionModule_add_self_eq_zero hA)
    (f := fun _ ↦ A.obj.gradedResolutionDifferential)
    (fun _ ↦ LinearMap.ext A.obj.gradedResolutionDifferential_sq)) z
  exact (smoothTensorInducedGradedResolutionDifferential_apply U hU s A _).trans <|
    (congrArg (PiTensorProduct.slotSum (G ⧸ U) (fun _ ↦ A.obj.gradedResolutionDifferential))
      (smoothTensorInducedGradedResolutionDifferential_apply U hU s A z)).trans h

omit [Fintype (G ⧸ U)] in
/-- Every element of the tensor-induced total resolution of coefficients killed by `2` is its
own additive inverse: `2` already annihilates each tensor factor. -/
theorem smoothTensorInducedGradedResolution_add_self_eq_zero (hA : ∀ a : A.obj.V, a + a = 0)
    (z : ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj.V) : z + z = 0 := by
  rw [← two_smul R z]
  exact PiTensorProduct.smul_eq_zero_of_forall_smul_eq_zero z ((1 : G) : G ⧸ U) fun m ↦ by
    rw [two_smul]
    exact A.obj.gradedResolutionModule_add_self_eq_zero hA m

/-- The tensor-induced total resolution has no pieces of negative total degree. -/
theorem smoothTensorInducedGradedResolutionPiece_eq_bot_of_neg {p : ℤ} (hp : p < 0) :
    smoothTensorInducedGradedResolutionPiece U hU s A p = ⊥ :=
  PiTensorProduct.totalDegreePiece_eq_bot_of_neg
    (fun _ _ hp ↦ A.obj.gradedResolutionPiece_of_neg hp) hp

end PieceAndDifferential

section SlotwiseResMap

variable {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  (φ : H →* G) (hφ : Continuous φ) (ι : Type*) (A : SmoothDiscreteTopRep.{u, v, max v w} R G)

/-- Pulling cochains back along `φ` in every slot of a tensor power of the total resolution
preserves the total degree. -/
theorem isHomogeneous_piTensorProductMap_smoothGradedResolutionResMap [Fintype ι] :
    LinearMap.IsHomogeneous
      (PiTensorProduct.map fun _ : ι ↦ (smoothGradedResolutionResMap φ hφ A).hom.hom.toLinearMap)
      (PiTensorProduct.totalDegreePiece ι fun _ ↦ A.obj.gradedResolutionPiece)
      (PiTensorProduct.totalDegreePiece ι fun _ ↦
        ((smoothResFunctor R φ hφ).obj A).obj.gradedResolutionPiece) 0 := by
  have h := PiTensorProduct.isHomogeneous_map fun _ : ι ↦
    isHomogeneous_smoothGradedResolutionResMap φ hφ A
  rwa [Finset.sum_const_zero] at h

/-- Pulling cochains back along `φ` in every slot of a tensor power of the total resolution
commutes with the slot sums of the total differentials. -/
theorem slotSum_comp_piTensorProductMap_smoothGradedResolutionResMap [Fintype ι]
    [DecidableEq ι] :
    PiTensorProduct.slotSum ι
        (fun _ ↦ ((smoothResFunctor R φ hφ).obj A).obj.gradedResolutionDifferential) ∘ₗ
        PiTensorProduct.map (fun _ ↦ (smoothGradedResolutionResMap φ hφ A).hom.hom.toLinearMap) =
      PiTensorProduct.map (fun _ ↦ (smoothGradedResolutionResMap φ hφ A).hom.hom.toLinearMap) ∘ₗ
        PiTensorProduct.slotSum ι fun _ ↦ A.obj.gradedResolutionDifferential :=
  PiTensorProduct.slotSum_comp_map _ fun _ ↦ LinearMap.ext fun x ↦
    (smoothGradedResolutionResMap_differential φ hφ A x).symm

/-- Pulling cochains back along `φ` in every slot of a tensor power of the total resolution
carries the slotwise augmentation of `A` to the slotwise augmentation of its restriction. -/
theorem piTensorProductMap_smoothGradedResolutionResMap_comp_augmentation :
    PiTensorProduct.map (fun _ : ι ↦ (smoothGradedResolutionResMap φ hφ A).hom.hom.toLinearMap) ∘ₗ
        PiTensorProduct.map (fun _ ↦ A.obj.gradedResolutionAugmentation) =
      PiTensorProduct.map fun _ ↦
        ((smoothResFunctor R φ hφ).obj A).obj.gradedResolutionAugmentation :=
  (PiTensorProduct.map_comp _ _).symm.trans <| congrArg PiTensorProduct.map <| funext fun _ ↦
    LinearMap.ext (smoothGradedResolutionResMap_augmentation φ hφ A)

end SlotwiseResMap

section Projection

variable {R : Type u} [CommRing R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : Subgroup G) (A : SmoothDiscreteTopRep.{u, v, max v w} R U)

/-- The projection of the tensor-induced total resolution onto the tensor induction of the
coefficients: the projection of the total resolution, evaluation at `1` in degree zero, in every
coset factor. It is not equivariant. -/
noncomputable def smoothTensorInducedGradedResolutionProjection :
    (⨂[R] _ : G ⧸ U, A.obj.gradedResolutionModule) →ₗ[R] ⨂[R] _ : G ⧸ U, A.obj.V :=
  PiTensorProduct.map fun _ ↦ A.obj.gradedResolutionProjection

/-- The projection of the tensor-induced total resolution is the projection of the total
resolution in every coset factor. -/
theorem smoothTensorInducedGradedResolutionProjection_def :
    smoothTensorInducedGradedResolutionProjection U A =
      PiTensorProduct.map fun _ ↦ A.obj.gradedResolutionProjection :=
  (rfl)

/-- On a pure tensor, the projection applies the projection of the total resolution in every
coset factor. -/
@[simp]
theorem smoothTensorInducedGradedResolutionProjection_tprod
    (m : G ⧸ U → A.obj.gradedResolutionModule) :
    smoothTensorInducedGradedResolutionProjection U A (PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod R fun i ↦ A.obj.gradedResolutionProjection (m i) :=
  PiTensorProduct.map_tprod _ _

/-- The projection retracts the tensor-induced augmentation. -/
theorem smoothTensorInducedGradedResolutionProjection_augmentation (x : ⨂[R] _ : G ⧸ U, A.obj.V) :
    smoothTensorInducedGradedResolutionProjection U A
      (PiTensorProduct.map (fun _ ↦ A.obj.gradedResolutionAugmentation) x) = x := by
  have h : A.obj.gradedResolutionProjection ∘ₗ A.obj.gradedResolutionAugmentation =
      LinearMap.id :=
    LinearMap.ext A.obj.gradedResolutionProjection_augmentation
  rw [smoothTensorInducedGradedResolutionProjection, ← LinearMap.comp_apply,
    ← PiTensorProduct.map_comp, h, PiTensorProduct.map_id, LinearMap.id_apply]

end Projection

section AugmentationMem

variable {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : Subgroup G) (hU : IsOpen (U : Set G)) (s : U.LeftTransversal) [U.FiniteIndex]
  [CompactSpace U] (A : SmoothDiscreteTopRep.{u, v, max v w} R U) [Fintype (G ⧸ U)]

/-- The tensor-induced augmentation lands in total degree zero. -/
theorem smoothTensorInducedGradedResolutionAugmentationApp_mem
    (x : ((toSmoothDiscrete R G).obj
      (DiscreteRep.tensorInduced U hU s ((ofSmoothDiscrete R U).obj A))).obj.V) :
    (smoothTensorInducedGradedResolutionAugmentationApp U hU s A).hom.hom x ∈
      smoothTensorInducedGradedResolutionPiece U hU s A 0 :=
  (congrArg (· ∈ smoothTensorInducedGradedResolutionPiece U hU s A 0)
    (smoothTensorInducedGradedResolutionAugmentationApp_hom_apply U hU s A x)).mpr
      (PiTensorProduct.map_mem_totalDegreePiece_zero
        (fun _ ↦ A.obj.gradedResolutionAugmentation_mem) x)

omit [Fintype (G ⧸ U)] in
/-- The projection of the tensor-induced total resolution retracts the tensor-induced
augmentation. -/
theorem smoothTensorInducedGradedResolutionProjection_augmentationApp
    (x : ((toSmoothDiscrete R G).obj
      (DiscreteRep.tensorInduced U hU s ((ofSmoothDiscrete R U).obj A))).obj.V) :
    smoothTensorInducedGradedResolutionProjection U A
      ((smoothTensorInducedGradedResolutionAugmentationApp U hU s A).hom.hom x) = x :=
  (congrArg (smoothTensorInducedGradedResolutionProjection U A)
    (smoothTensorInducedGradedResolutionAugmentationApp_hom_apply U hU s A x)).trans
      (smoothTensorInducedGradedResolutionProjection_augmentation U A x)

/-- The projection of the tensor-induced total resolution vanishes in positive total degree. -/
theorem smoothTensorInducedGradedResolutionProjection_eq_zero_of_pos {p : ℤ} (hp : 0 < p)
    {v : ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj.V}
    (hv : v ∈ smoothTensorInducedGradedResolutionPiece U hU s A p) :
    smoothTensorInducedGradedResolutionProjection U A v = 0 :=
  PiTensorProduct.map_eq_zero_of_mem_totalDegreePiece_of_pos
    (fun _ _ hp _ hv ↦ A.obj.gradedResolutionProjection_eq_zero_of_mem hp.ne' hv) hp hv

end AugmentationMem

section Homotopy

variable {R : Type u} [CommRing R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : Subgroup G) (A : SmoothDiscreteTopRep.{u, v, max v w} R U)
  [Fintype (G ⧸ U)] [LinearOrder (G ⧸ U)]

/-- The contracting homotopy of the tensor-induced total resolution, for an order on the cosets:
the slot homotopy applying the projection followed by the augmentation in the factors before a
slot, the contracting homotopy of the total resolution at the slot, and the identity after it.
It lowers the total degree by one and is not equivariant. -/
noncomputable def smoothTensorInducedGradedResolutionHomotopy :
    Module.End R (⨂[R] _ : G ⧸ U, A.obj.gradedResolutionModule) :=
  PiTensorProduct.slotHomotopy (G ⧸ U)
    (fun _ ↦ A.obj.gradedResolutionAugmentation ∘ₗ A.obj.gradedResolutionProjection)
    (fun _ ↦ A.obj.gradedResolutionHomotopy)

/-- The contracting homotopy of the tensor-induced total resolution is the slot homotopy of the
projection followed by the augmentation, and of the contracting homotopy of the total
resolution. -/
theorem smoothTensorInducedGradedResolutionHomotopy_def :
    smoothTensorInducedGradedResolutionHomotopy U A =
      PiTensorProduct.slotHomotopy (G ⧸ U)
        (fun _ ↦ A.obj.gradedResolutionAugmentation ∘ₗ A.obj.gradedResolutionProjection)
        (fun _ ↦ A.obj.gradedResolutionHomotopy) :=
  (rfl)

/-- The contracting homotopy of the tensor-induced total resolution lowers the total degree by
one. -/
theorem isHomogeneous_smoothTensorInducedGradedResolutionHomotopy :
    LinearMap.IsHomogeneous (smoothTensorInducedGradedResolutionHomotopy U A)
      (PiTensorProduct.totalDegreePiece (G ⧸ U) (fun _ ↦ A.obj.gradedResolutionPiece))
      (PiTensorProduct.totalDegreePiece (G ⧸ U) (fun _ ↦ A.obj.gradedResolutionPiece)) (-1) := by
  refine PiTensorProduct.isHomogeneous_slotHomotopy (fun _ ↦ ?_)
    (fun _ ↦ A.obj.isHomogeneous_gradedResolutionHomotopy)
  rw [LinearMap.isHomogeneous_def]
  intro p v hv
  rw [add_zero]
  rcases eq_or_ne p 0 with rfl | hp
  · exact A.obj.gradedResolutionAugmentation_mem _
  · rw [LinearMap.comp_apply, A.obj.gradedResolutionProjection_eq_zero_of_mem hp hv, map_zero]
    exact zero_mem _

/-- **The contraction identity** of the tensor-induced total resolution in characteristic two:
`d ∘ h + h ∘ d = 1 - ι ∘ π` for the slot sum `d` of the total differential, the contracting
homotopy `h`, the tensor-induced augmentation `ι` and the projection `π`. -/
theorem slotSum_smoothTensorInducedGradedResolutionHomotopy_add (hA : ∀ a : A.obj.V, a + a = 0)
    (v : ⨂[R] _ : G ⧸ U, A.obj.gradedResolutionModule) :
    PiTensorProduct.slotSum (G ⧸ U) (fun _ ↦ A.obj.gradedResolutionDifferential)
          (smoothTensorInducedGradedResolutionHomotopy U A v) +
        smoothTensorInducedGradedResolutionHomotopy U A
          (PiTensorProduct.slotSum (G ⧸ U) (fun _ ↦ A.obj.gradedResolutionDifferential) v) =
      v - PiTensorProduct.map (fun _ ↦ A.obj.gradedResolutionAugmentation)
        (smoothTensorInducedGradedResolutionProjection U A v) := by
  rw [smoothTensorInducedGradedResolutionProjection,
    ← LinearMap.comp_apply (PiTensorProduct.map fun _ ↦ A.obj.gradedResolutionAugmentation),
    ← PiTensorProduct.map_comp, smoothTensorInducedGradedResolutionHomotopy_def]
  exact LinearMap.congr_fun (PiTensorProduct.slotSum_comp_slotHomotopy_add
    (fun _ ↦ A.obj.gradedResolutionModule_add_self_eq_zero hA)
    (fun _ ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, TopRep.gradedResolutionDifferential_augmentation,
        TopRep.gradedResolutionProjection_differential, map_zero])
    (fun _ ↦ LinearMap.ext fun x ↦ by
      simpa using A.obj.gradedResolutionDifferential_gradedResolutionHomotopy_add x)) v

end Homotopy

section ContractionOfOrder

variable {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : Subgroup G) (hU : IsOpen (U : Set G)) (s : U.LeftTransversal) [U.FiniteIndex]
  [CompactSpace U] (A : SmoothDiscreteTopRep.{u, v, max v w} R U)
  [Fintype (G ⧸ U)] [LinearOrder (G ⧸ U)]

/-- **The contraction of the tensor-induced total resolution** onto the tensor induction of the
coefficients, in characteristic two and for an order on the cosets: the tensor-induced
augmentation, the projection `smoothTensorInducedGradedResolutionProjection` and the slot
homotopy `smoothTensorInducedGradedResolutionHomotopy`. Through it an invariant cocycle of the
tensor-induced resolution has a class in the continuous cohomology of the tensor induction. -/
noncomputable def smoothTensorInducedGradedResolutionContraction
    (hA : ∀ a : A.obj.V, a + a = 0) :
    TopRep.ResolutionContraction.{u, v, max u w}
      ((toSmoothDiscrete R G).obj
        (DiscreteRep.tensorInduced U hU s ((ofSmoothDiscrete R U).obj A))).obj
      (((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj.gradedCochainComplex
        (smoothTensorInducedGradedResolutionPiece U hU s A)
        (smoothTensorInducedGradedResolutionPiece_ρ_mem U hU s A)
        (smoothTensorInducedGradedResolutionDifferential U hU s A).hom
        (isHomogeneous_smoothTensorInducedGradedResolutionDifferential U hU s A)
        (smoothTensorInducedGradedResolutionDifferential_sq U hU s A hA)) :=
  TopRep.ResolutionContraction.ofGraded.{u, v, max u w} _
    (smoothTensorInducedGradedResolutionAugmentationApp U hU s A).hom
    (smoothTensorInducedGradedResolutionAugmentationApp_mem U hU s A)
    (smoothTensorInducedGradedResolutionProjection U A)
    (smoothTensorInducedGradedResolutionHomotopy U A)
    (isHomogeneous_smoothTensorInducedGradedResolutionHomotopy U A)
    (smoothTensorInducedGradedResolutionProjection_augmentationApp U hU s A)
    (fun n _ hv ↦ smoothTensorInducedGradedResolutionProjection_eq_zero_of_pos U hU s A
      (Int.natCast_pos.2 n.succ_pos) hv)
    (fun _ hv ↦ PiTensorProduct.slotHomotopy_eq_zero_of_mem_totalDegreePiece_zero
      (fun _ _ hp ↦ A.obj.gradedResolutionPiece_of_neg hp)
      (fun _ _ hv ↦ A.obj.gradedResolutionHomotopy_eq_zero_of_mem_zero hv) hv)
    (fun v ↦ by
      rw [smoothTensorInducedGradedResolutionDifferential_apply,
        smoothTensorInducedGradedResolutionDifferential_apply]
      exact (slotSum_smoothTensorInducedGradedResolutionHomotopy_add U A hA v).trans
        (congrArg (v - ·) (smoothTensorInducedGradedResolutionAugmentationApp_hom_apply U hU s A
          (smoothTensorInducedGradedResolutionProjection U A v)).symm))
    (IsSmoothDiscrete.continuous_conj
      ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).property
      ((smoothTensorInductionFunctor R G U hU s).obj A).property _)
    (IsSmoothDiscrete.continuous_conj
      ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).property
      ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).property _)

/-- The augmentation of the contraction of the tensor-induced total resolution is the
tensor-induced augmentation; in particular it does not depend on the order on the cosets. -/
theorem smoothTensorInducedGradedResolutionContraction_ι (hA : ∀ a : A.obj.V, a + a = 0) :
    (smoothTensorInducedGradedResolutionContraction U hU s A hA).ι =
      ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj.gradedCochainComplexLift
        (smoothTensorInducedGradedResolutionPiece U hU s A)
        (smoothTensorInducedGradedResolutionPiece_ρ_mem U hU s A)
        (smoothTensorInducedGradedResolutionDifferential U hU s A).hom
        (isHomogeneous_smoothTensorInducedGradedResolutionDifferential U hU s A)
        (smoothTensorInducedGradedResolutionDifferential_sq U hU s A hA) 0
        (smoothTensorInducedGradedResolutionAugmentationApp U hU s A).hom
        (smoothTensorInducedGradedResolutionAugmentationApp_mem U hU s A) :=
  TopRep.ResolutionContraction.ofGraded_ι ..

/-- The augmentation of the contraction of the tensor-induced total resolution applies the
coinduced-resolution augmentation in every coset factor. -/
@[simp]
theorem smoothTensorInducedGradedResolutionContraction_ι_apply (hA : ∀ a : A.obj.V, a + a = 0)
    (x : ((toSmoothDiscrete R G).obj
      (DiscreteRep.tensorInduced U hU s ((ofSmoothDiscrete R U).obj A))).obj.V) :
    ((smoothTensorInducedGradedResolutionContraction U hU s A hA).ι.hom x).val =
      PiTensorProduct.map (fun _ ↦ A.obj.gradedResolutionAugmentation) x := by
  rw [smoothTensorInducedGradedResolutionContraction_ι]
  exact (TopRep.gradedCochainComplexLift_apply _ _ _ _ _ _ 0 _ _ x).trans
    (smoothTensorInducedGradedResolutionAugmentationApp_hom_apply U hU s A x)

/-- The retraction of the contraction of the tensor-induced total resolution is
`TauCeti.smoothTensorInducedGradedResolutionProjection`. -/
@[simp]
theorem smoothTensorInducedGradedResolutionContraction_proj_apply
    (hA : ∀ a : A.obj.V, a + a = 0)
    (v : ((((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj.gradedCochainComplex
      (smoothTensorInducedGradedResolutionPiece U hU s A)
      (smoothTensorInducedGradedResolutionPiece_ρ_mem U hU s A)
      (smoothTensorInducedGradedResolutionDifferential U hU s A).hom
      (isHomogeneous_smoothTensorInducedGradedResolutionDifferential U hU s A)
      (smoothTensorInducedGradedResolutionDifferential_sq U hU s A hA)).X 0).V) :
    (smoothTensorInducedGradedResolutionContraction U hU s A hA).proj v =
      smoothTensorInducedGradedResolutionProjection U A v.val :=
  TopRep.ResolutionContraction.ofGraded_proj_apply ..

/-- The contracting homotopy of the contraction of the tensor-induced total resolution is
`TauCeti.smoothTensorInducedGradedResolutionHomotopy`. -/
@[simp]
theorem smoothTensorInducedGradedResolutionContraction_hom_apply
    (hA : ∀ a : A.obj.V, a + a = 0) (n : ℕ)
    (v : ((((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj.gradedCochainComplex
      (smoothTensorInducedGradedResolutionPiece U hU s A)
      (smoothTensorInducedGradedResolutionPiece_ρ_mem U hU s A)
      (smoothTensorInducedGradedResolutionDifferential U hU s A).hom
      (isHomogeneous_smoothTensorInducedGradedResolutionDifferential U hU s A)
      (smoothTensorInducedGradedResolutionDifferential_sq U hU s A hA)).X (n + 1)).V) :
    ((smoothTensorInducedGradedResolutionContraction U hU s A hA).hom n v).val =
      smoothTensorInducedGradedResolutionHomotopy U A v.val :=
  TopRep.ResolutionContraction.ofGraded_hom_apply ..

end ContractionOfOrder

section Diagonal

variable {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : Subgroup G) (hU : IsOpen (U : Set G)) (s : U.LeftTransversal) [U.FiniteIndex]
  [CompactSpace U] (A : SmoothDiscreteTopRep.{u, v, max v w} R U)

variable [Fintype (G ⧸ U)] in
/-- The diagonal tensor `z ⊗ ⋯ ⊗ z` of a homogeneous element of degree `n` has total degree
`l * n`, for `l` the number of cosets. -/
theorem tprod_const_mem_smoothTensorInducedGradedResolutionPiece {n : ℕ}
    {z : A.obj.gradedResolutionModule} (hz : z ∈ A.obj.gradedResolutionPiece n) :
    PiTensorProduct.tprod R (fun _ : G ⧸ U ↦ z) ∈
      smoothTensorInducedGradedResolutionPiece U hU s A (Fintype.card (G ⧸ U) * n : ℕ) := by
  have h := PiTensorProduct.tprod_mem_totalDegreePiece_const (ι := G ⧸ U) (R := R)
    (ℳ := fun _ ↦ A.obj.gradedResolutionPiece) (n : ℤ) (m := fun _ ↦ z) (fun _ ↦ hz)
  rw [nsmul_eq_mul] at h
  exact_mod_cast h

/-- The diagonal tensor `z ⊗ ⋯ ⊗ z` of a `U`-invariant element of the total resolution is
`G`-invariant. -/
theorem smoothTensorInducedGradedResolutionFunctor_obj_ρ_tprod_const
    {z : A.obj.gradedResolutionModule} (hinv : ∀ u, A.obj.gradedResolutionTopRep.ρ u z = z)
    (g : G) :
    ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj.ρ g
        (PiTensorProduct.tprod R (fun _ : G ⧸ U ↦ z)) =
      PiTensorProduct.tprod R (fun _ : G ⧸ U ↦ z) := by
  let B := (ofSmoothDiscrete R U).obj ((smoothGradedResolutionFunctor (R := R)).obj A)
  have hB (u : U) : B.ρ u z = z :=
    (ofSmoothDiscrete_obj_ρ_apply R U (smoothGradedResolutionFunctor.obj A) u z).trans
      ((smoothGradedResolutionFunctor_obj_obj_ρ_apply A u z).trans (hinv u))
  have h := (B.ρ.tensorInducedDiagonal s ⟨z, hB⟩).property g
  rw [Representation.coe_tensorInducedDiagonal] at h
  exact (smoothTensorInducedGradedResolutionFunctor_obj_ρ_apply U hU s A g _).trans h

section DiagonalClass

variable [Fintype (G ⧸ U)]

/-- The diagonal tensor `z ⊗ ⋯ ⊗ z` of a cocycle is a cocycle: each term of the slot sum
applies the differential to a factor. -/
theorem smoothTensorInducedGradedResolutionDifferential_tprod_const_eq_zero
    {z : A.obj.gradedResolutionModule} (hdz : A.obj.gradedResolutionDifferential z = 0) :
    (smoothTensorInducedGradedResolutionDifferential U hU s A).hom.hom
      (PiTensorProduct.tprod R (fun _ : G ⧸ U ↦ z)) = 0 := by
  classical
  exact (smoothTensorInducedGradedResolutionDifferential_apply U hU s A _).trans
    (PiTensorProduct.slotSum_tprod_eq_zero _ _ (fun _ ↦ hdz))

/-- **The Evens norm of a cocycle**: for a homogeneous cocycle `z` of degree `n` of the total
coinduced resolution of `A`, fixed by `U`, the class in `H^{l n}(G, Ind⊗ A)` of its diagonal
tensor `z ⊗ ⋯ ⊗ z`, one factor for each of the `l` cosets of `U`. Here `A` has characteristic two,
so that the tensor-induced resolution is a complex, and the class is computed through
`TauCeti.smoothTensorInducedGradedResolutionContraction` for some order on the cosets; by
`TauCeti.smoothTensorInducedDiagonalClass_eq` it does not depend on that order. -/
noncomputable def smoothTensorInducedDiagonalClass (hA : ∀ a : A.obj.V, a + a = 0) {n : ℕ}
    (z : A.obj.gradedResolutionModule) (hz : z ∈ A.obj.gradedResolutionPiece n)
    (hinv : ∀ u, A.obj.gradedResolutionTopRep.ρ u z = z)
    (hdz : A.obj.gradedResolutionDifferential z = 0) :
    continuousCohomology.{u, v, max u w} (Fintype.card (G ⧸ U) * n)
      ((toSmoothDiscrete R G).obj
        (DiscreteRep.tensorInduced U hU s ((ofSmoothDiscrete R U).obj A))).obj :=
  letI : LinearOrder (G ⧸ U) := LinearOrder.lift' _ (Fintype.equivFin (G ⧸ U)).injective
  TopRep.ResolutionContraction.gradedCohomologyClass.{u, v, max u w}
    (smoothTensorInducedGradedResolutionContraction U hU s A hA) _
    (tprod_const_mem_smoothTensorInducedGradedResolutionPiece U hU s A hz)
    (smoothTensorInducedGradedResolutionFunctor_obj_ρ_tprod_const U hU s A hinv)
    (smoothTensorInducedGradedResolutionDifferential_tprod_const_eq_zero U hU s A hdz)

/-- **The norm of a cocycle does not depend on the order on the cosets**: it is the class of the
diagonal tensor through the contraction of the tensor-induced resolution for any order. -/
theorem smoothTensorInducedDiagonalClass_eq [LinearOrder (G ⧸ U)]
    (hA : ∀ a : A.obj.V, a + a = 0) {n : ℕ} (z : A.obj.gradedResolutionModule)
    (hz : z ∈ A.obj.gradedResolutionPiece n) (hinv : ∀ u, A.obj.gradedResolutionTopRep.ρ u z = z)
    (hdz : A.obj.gradedResolutionDifferential z = 0) :
    smoothTensorInducedDiagonalClass U hU s A hA z hz hinv hdz =
      TopRep.ResolutionContraction.gradedCohomologyClass.{u, v, max u w}
        (smoothTensorInducedGradedResolutionContraction U hU s A hA) _
        (tprod_const_mem_smoothTensorInducedGradedResolutionPiece U hU s A hz)
        (smoothTensorInducedGradedResolutionFunctor_obj_ρ_tprod_const U hU s A hinv)
        (smoothTensorInducedGradedResolutionDifferential_tprod_const_eq_zero U hU s A hdz) := by
  have : LocallyCompactSpace G :=
    (isCompact_iff_compactSpace.2 ‹CompactSpace U›).locallyCompactSpace_of_mem_nhds_of_group
      (hU.mem_nhds U.one_mem)
  unfold smoothTensorInducedDiagonalClass
  apply TopRep.ResolutionContraction.gradedCohomologyClass_eq_of_ι_eq
  rw [smoothTensorInducedGradedResolutionContraction_ι,
    smoothTensorInducedGradedResolutionContraction_ι]

/-- The retraction of the diagonal tensor `z ⊗ ⋯ ⊗ z` of a `U`-invariant cocycle is the diagonal
tensor of the values `z(1)`. -/
private theorem smoothTensorInducedGradedResolutionContraction_proj_tprod_const
    [LinearOrder (G ⧸ U)] (hA : ∀ a : A.obj.V, a + a = 0) {z : A.obj.gradedResolutionModule}
    (hz : z ∈ A.obj.gradedResolutionPiece (0 : ℕ))
    (hinv : ∀ u, A.obj.gradedResolutionTopRep.ρ u z = z) :
    (smoothTensorInducedGradedResolutionContraction U hU s A hA).proj
        (TopRep.gradedCochainComplexInvariant
          ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj
          (smoothTensorInducedGradedResolutionPiece U hU s A)
          (smoothTensorInducedGradedResolutionPiece_ρ_mem U hU s A)
          (smoothTensorInducedGradedResolutionDifferential U hU s A).hom
          (isHomogeneous_smoothTensorInducedGradedResolutionDifferential U hU s A)
          (smoothTensorInducedGradedResolutionDifferential_sq U hU s A hA) _ _
          (tprod_const_mem_smoothTensorInducedGradedResolutionPiece U hU s A hz)
          (smoothTensorInducedGradedResolutionFunctor_obj_ρ_tprod_const U hU s A hinv)) =
      PiTensorProduct.tprod R fun _ : G ⧸ U ↦ A.obj.gradedResolutionProjection z :=
  (smoothTensorInducedGradedResolutionContraction_proj_apply U hU s A hA _).trans <|
    (congrArg (smoothTensorInducedGradedResolutionProjection U A)
      (TopRep.gradedCochainComplexInvariant_val _ _ _ _ _ _ _ _ _ _)).trans
      (smoothTensorInducedGradedResolutionProjection_tprod U A _)

end DiagonalClass

/-- The diagonal tensor `a ⊗ ⋯ ⊗ a` of the value `a = z(1)` of a `U`-invariant cocycle `z` of the
total resolution is `G`-invariant. Only the degree-zero component of `z` enters. -/
theorem _root_.Subgroup.smoothTensorInduced_ρ_tprod_gradedResolutionProjection
    {z : A.obj.gradedResolutionModule}
    (hinv : ∀ u, A.obj.gradedResolutionTopRep.ρ u z = z)
    (hdz : A.obj.gradedResolutionDifferential z = 0) (g : G) :
    ((toSmoothDiscrete R G).obj
        (DiscreteRep.tensorInduced U hU s ((ofSmoothDiscrete R U).obj A))).obj.ρ g
        (PiTensorProduct.tprod R fun _ : G ⧸ U ↦ A.obj.gradedResolutionProjection z) =
      PiTensorProduct.tprod R fun _ : G ⧸ U ↦ A.obj.gradedResolutionProjection z := by
  classical
  -- Only the degree-zero component of `z` enters, and it is again invariant and closed.
  let c := DirectSum.component R ℕ (fun n ↦ (TopRep.resolutionX A.obj (n + 1)).V) 0 z
  let z₀ := DirectSum.lof R ℕ (fun n ↦ (TopRep.resolutionX A.obj (n + 1)).V) 0 c
  have hz : z₀ ∈ A.obj.gradedResolutionPiece (0 : ℕ) :=
    TopRep.lof_mem_gradedResolutionPiece A.obj 0 c
  have hproj : A.obj.gradedResolutionProjection z₀ = A.obj.gradedResolutionProjection z :=
    TopRep.gradedResolutionProjection_lof_component_zero A.obj z
  have hinv₀ : ∀ u, A.obj.gradedResolutionTopRep.ρ u z₀ = z₀ := fun u ↦ by
    have h := congrArg (DirectSum.component R ℕ (fun n ↦ (TopRep.resolutionX A.obj (n + 1)).V) 0)
      (hinv u)
    rw [TopRep.gradedResolutionTopRep_ρ_apply,
      TopRep.component_gradedResolutionRepresentation] at h
    rw [TopRep.gradedResolutionTopRep_ρ_lof, h]
  have hdz₀ : A.obj.gradedResolutionDifferential z₀ = 0 := by
    -- The differential has degree one: its degree-one component is `d` of the degree-zero one.
    have h := TopRep.component_gradedResolutionDifferential_succ A.obj 0 z
    rw [hdz, map_zero] at h
    rw [TopRep.gradedResolutionDifferential_lof, ← h]
    simp
  rw [← hproj]
  clear_value z₀
  clear hproj
  -- The value `z₀(1)` is the retraction of `z₀` in the contraction of the total resolution of `A`,
  -- so it is `U`-invariant, and the diagonal tensor of a `U`-invariant vector is `G`-invariant.
  let κ := TopRep.gradedResolutionContraction A.property
  have hproj (u : U) :
      A.obj.ρ u (A.obj.gradedResolutionProjection z₀) = A.obj.gradedResolutionProjection z₀ := by
    have h := κ.ρ_proj_of_d_eq_zero
      (TopRep.gradedCochainComplex_d_invariant _ _ _ _ _ _ hz hinv₀
        ((A.obj.gradedResolutionTopRepDifferential_apply z₀).trans hdz₀))
      ((ContRepresentation.mem_invariants _).1 (Subtype.property _)) u
    refine (congrArg (A.obj.ρ u) ?_).symm.trans (h.trans ?_) <;>
      exact (TopRep.gradedResolutionContraction_proj_apply _ _).trans
        (congrArg _ (TopRep.gradedCochainComplexInvariant_val _ _ _ _ _ _ _ _ _ _))
  let B := (ofSmoothDiscrete R U).obj A
  have hB (u : U) : B.ρ u (A.obj.gradedResolutionProjection z₀) =
      A.obj.gradedResolutionProjection z₀ :=
    (ofSmoothDiscrete_obj_ρ_apply R U A u _).trans (hproj u)
  have h := (B.ρ.tensorInducedDiagonal s ⟨_, hB⟩).property g
  rw [Representation.coe_tensorInducedDiagonal] at h
  exact (DiscreteRep.tensorInduced_ρ_apply U hU s _ g _).trans h

variable [Fintype (G ⧸ U)] in
/-- **The norm of a degree-zero cocycle**: in degree zero the class of the diagonal tensor of a
cocycle `z` is the degree-zero class of the diagonal tensor `a ⊗ ⋯ ⊗ a` of its value
`a = z(1) ∈ A`, read through `H⁰(G, Ind⊗ A) = (Ind⊗ A)^G`. -/
theorem _root_.Subgroup.smoothTensorInducedDiagonalClass_eq_degreeZeroClass
    (hA : ∀ a : A.obj.V, a + a = 0) (z : A.obj.gradedResolutionModule)
    (hz : z ∈ A.obj.gradedResolutionPiece (0 : ℕ))
    (hinv : ∀ u, A.obj.gradedResolutionTopRep.ρ u z = z)
    (hdz : A.obj.gradedResolutionDifferential z = 0) :
    smoothTensorInducedDiagonalClass U hU s A hA z hz hinv hdz =
      ContinuousCohomology.degreeZeroClass _
        (PiTensorProduct.tprod R fun _ : G ⧸ U ↦ A.obj.gradedResolutionProjection z)
        (U.smoothTensorInduced_ρ_tprod_gradedResolutionProjection hU s A hinv hdz) := by
  let : LinearOrder (G ⧸ U) := LinearOrder.lift' _ (Fintype.equivFin (G ⧸ U)).injective
  rw [smoothTensorInducedDiagonalClass_eq]
  refine (TopRep.ResolutionContraction.gradedCohomologyClass_eq_degreeZeroClass.{u, v, max u w}
    _ _ _ _ _).trans ?_
  congr 1
  exact smoothTensorInducedGradedResolutionContraction_proj_tprod_const U hU s A hA hz hinv

section Endomorphism

variable (Φ : A.obj.gradedResolutionTopRep ⟶ A.obj.gradedResolutionTopRep)

/-- The tensor induction of an endomorphism of the total resolution of `A`. -/
private noncomputable def tensorInducedEndo :
    ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj ⟶
      ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj :=
  ((smoothTensorInductionFunctor R G U hU s).map
    (ObjectProperty.homMk Φ : (smoothGradedResolutionFunctor (R := R)).obj A ⟶
      smoothGradedResolutionFunctor.obj A)).hom

private theorem tensorInducedEndo_apply (x : ⨂[R] _ : G ⧸ U, A.obj.gradedResolutionModule) :
    (tensorInducedEndo U hU s A Φ).hom x =
      PiTensorProduct.map (fun _ : G ⧸ U ↦
        (Φ.hom.toLinearMap : Module.End R A.obj.gradedResolutionModule)) x :=
  smoothTensorInductionFunctor_map_hom_hom_apply R G U hU s
    (ObjectProperty.homMk Φ : (smoothGradedResolutionFunctor (R := R)).obj A ⟶
      smoothGradedResolutionFunctor.obj A) x

section EndomorphismFintype

variable [Fintype (G ⧸ U)]

private theorem isHomogeneous_tensorInducedEndo
    (hΦ : LinearMap.IsHomogeneous Φ.hom.toLinearMap A.obj.gradedResolutionPiece
      A.obj.gradedResolutionPiece 0) :
    LinearMap.IsHomogeneous (tensorInducedEndo U hU s A Φ).hom.toLinearMap
      (smoothTensorInducedGradedResolutionPiece U hU s A)
      (smoothTensorInducedGradedResolutionPiece U hU s A) 0 := by
  have hΦ' : LinearMap.IsHomogeneous
      (Φ.hom.toLinearMap : Module.End R A.obj.gradedResolutionModule)
      A.obj.gradedResolutionPiece A.obj.gradedResolutionPiece 0 := hΦ
  have h := PiTensorProduct.isHomogeneous_map (ι := G ⧸ U) fun _ ↦ hΦ'
  rw [Finset.sum_const_zero] at h
  exact LinearMap.isHomogeneous_def.2 fun p x hx ↦
    (congrArg (· ∈ smoothTensorInducedGradedResolutionPiece U hU s A (p + 0))
      (tensorInducedEndo_apply U hU s A Φ x)).mpr (h.map_mem hx)

private theorem tensorInducedEndo_comm
    (hΦd : A.obj.gradedResolutionTopRepDifferential ≫ Φ =
      Φ ≫ A.obj.gradedResolutionTopRepDifferential) :
    (smoothTensorInducedGradedResolutionDifferential U hU s A).hom ≫
        tensorInducedEndo U hU s A Φ =
      tensorInducedEndo U hU s A Φ ≫
        (smoothTensorInducedGradedResolutionDifferential U hU s A).hom := by
  classical
  let Φ' : Module.End R A.obj.gradedResolutionModule := Φ.hom.toLinearMap
  have hΦd' : A.obj.gradedResolutionDifferential ∘ₗ Φ' = Φ' ∘ₗ A.obj.gradedResolutionDifferential :=
    LinearMap.ext fun v ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        ← TopRep.gradedResolutionTopRepDifferential_apply,
        ← TopRep.gradedResolutionTopRepDifferential_apply]
      -- Composition of morphisms of `TopRep` evaluates by definition (`TopRep.comp_apply`).
      exact (congrArg (fun f ↦ f.hom v) hΦd).symm
  -- Both differentials are slot sums, and the slot sum is natural in factorwise maps.
  have key (x : ((smoothTensorInducedGradedResolutionFunctor U hU s).obj A).obj.V) :
      (tensorInducedEndo U hU s A Φ).hom
          ((smoothTensorInducedGradedResolutionDifferential U hU s A).hom.hom x) =
        (smoothTensorInducedGradedResolutionDifferential U hU s A).hom.hom
          ((tensorInducedEndo U hU s A Φ).hom x) :=
    (congrArg (tensorInducedEndo U hU s A Φ).hom
      (smoothTensorInducedGradedResolutionDifferential_apply U hU s A x)).trans <|
        (tensorInducedEndo_apply U hU s A Φ _).trans <|
          (LinearMap.congr_fun (PiTensorProduct.slotSum_comp_map
            (fun _ : G ⧸ U ↦ Φ') fun _ ↦ hΦd') x).symm.trans <|
              (congrArg (PiTensorProduct.slotSum (G ⧸ U)
                (fun _ ↦ A.obj.gradedResolutionDifferential))
                (tensorInducedEndo_apply U hU s A Φ x).symm).trans
                  (smoothTensorInducedGradedResolutionDifferential_apply U hU s A
                    ((tensorInducedEndo U hU s A Φ).hom x)).symm
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  apply ContinuousLinearMap.ext
  exact key

end EndomorphismFintype

private theorem tensorInducedEndo_augmentation
    (hΦι : ∀ x, Φ.hom (A.obj.gradedResolutionAugmentation x) = A.obj.gradedResolutionAugmentation x)
    (x : ⨂[R] _ : G ⧸ U, A.obj.V) :
    (tensorInducedEndo U hU s A Φ).hom
        (PiTensorProduct.map (fun _ ↦ A.obj.gradedResolutionAugmentation) x) =
      PiTensorProduct.map (fun _ ↦ A.obj.gradedResolutionAugmentation) x := by
  have hΦι' : (Φ.hom.toLinearMap : Module.End R A.obj.gradedResolutionModule) ∘ₗ
      A.obj.gradedResolutionAugmentation = A.obj.gradedResolutionAugmentation :=
    LinearMap.ext hΦι
  rw [tensorInducedEndo_apply]
  exact (LinearMap.congr_fun (PiTensorProduct.map_comp
    (fun _ : G ⧸ U ↦ (Φ.hom.toLinearMap : Module.End R A.obj.gradedResolutionModule))
      fun _ : G ⧸ U ↦ A.obj.gradedResolutionAugmentation) x).symm.trans
        (congrArg (fun φ ↦ PiTensorProduct.map (fun _ : G ⧸ U ↦ φ) x) hΦι')

end Endomorphism

variable [Fintype (G ⧸ U)]

/-- **The norm of a cocycle is invariant under chain endomorphisms over the identity.** Let `Φ` be
an endomorphism of the total resolution of `A` of degree zero, commuting with the differential and
fixing the augmentation. Then a `U`-invariant cocycle `z` and its image `Φ z` have the same norm:
the tensor induction of `Φ` carries the diagonal tensor of `z` to that of `Φ z` and is a chain map
over the identity of the tensor-induced coefficients. -/
theorem smoothTensorInducedDiagonalClass_eq_of_hom_apply_eq (hA : ∀ a : A.obj.V, a + a = 0)
    {n : ℕ} {z z' : A.obj.gradedResolutionModule} (hz : z ∈ A.obj.gradedResolutionPiece n)
    (hz' : z' ∈ A.obj.gradedResolutionPiece n) (hinv : ∀ u, A.obj.gradedResolutionTopRep.ρ u z = z)
    (hinv' : ∀ u, A.obj.gradedResolutionTopRep.ρ u z' = z')
    (hdz : A.obj.gradedResolutionDifferential z = 0)
    (hdz' : A.obj.gradedResolutionDifferential z' = 0)
    (Φ : A.obj.gradedResolutionTopRep ⟶ A.obj.gradedResolutionTopRep)
    (hΦd : A.obj.gradedResolutionTopRepDifferential ≫ Φ =
      Φ ≫ A.obj.gradedResolutionTopRepDifferential)
    (hΦι : ∀ x, Φ.hom (A.obj.gradedResolutionAugmentation x) = A.obj.gradedResolutionAugmentation x)
    (hΦ : LinearMap.IsHomogeneous Φ.hom.toLinearMap A.obj.gradedResolutionPiece
      A.obj.gradedResolutionPiece 0)
    (hΦz : Φ.hom z = z') :
    smoothTensorInducedDiagonalClass.{u, v, w} U hU s A hA z' hz' hinv' hdz' =
      smoothTensorInducedDiagonalClass.{u, v, w} U hU s A hA z hz hinv hdz := by
  let : LinearOrder (G ⧸ U) := LinearOrder.lift' _ (Fintype.equivFin (G ⧸ U)).injective
  have : LocallyCompactSpace G :=
    (isCompact_iff_compactSpace.2 ‹CompactSpace U›).locallyCompactSpace_of_mem_nhds_of_group
      (hU.mem_nhds U.one_mem)
  rw [smoothTensorInducedDiagonalClass_eq, smoothTensorInducedDiagonalClass_eq]
  refine Eq.trans ?_
    ((smoothTensorInducedGradedResolutionContraction U hU s A hA).gradedCohomologyClass_map _
      (tensorInducedEndo U hU s A Φ) (isHomogeneous_tensorInducedEndo U hU s A Φ hΦ)
      (tensorInducedEndo_comm U hU s A Φ hΦd) (fun x ↦ by
        rw [smoothTensorInducedGradedResolutionContraction_ι_apply]
        exact tensorInducedEndo_augmentation U hU s A Φ hΦι x)
      (tprod_const_mem_smoothTensorInducedGradedResolutionPiece U hU s A hz)
      (smoothTensorInducedGradedResolutionFunctor_obj_ρ_tprod_const U hU s A hinv)
      (smoothTensorInducedGradedResolutionDifferential_tprod_const_eq_zero U hU s A hdz))
  congr 1
  rw [tensorInducedEndo_apply]
  exact ((PiTensorProduct.map_tprod _ _).trans
    (congrArg (PiTensorProduct.tprod R) (funext fun _ ↦ hΦz))).symm

/-- **Cohomologous cocycles have the same norm.** Let `R` be a commutative ring in which `2`
generates a maximal ideal, such as `ℤ`, so that `A`, whose elements are their own additive
inverses, is a vector space over the field `R ⧸ (2)`. If two `U`-invariant cocycles `z` and `z'` of
the total resolution of `A` differ by the differential of a `U`-invariant element, their diagonal
tensors have the same class in `H^{l (n + 1)}(G, Ind⊗ A)`. So the norm of a cocycle depends only
on its class.

Although the norm is not additive, the coboundary can be moved by a chain endomorphism of the total
resolution over the identity of `A`
(`TopRep.exists_gradedResolutionTopRep_hom_apply_eq_add_of_add_self_eq_zero`), under which the norm
is invariant (`TauCeti.smoothTensorInducedDiagonalClass_eq_of_hom_apply_eq`). -/
theorem smoothTensorInducedDiagonalClass_eq_of_sub_eq_d [(Ideal.span {(2 : R)}).IsMaximal]
    (hA : ∀ a : A.obj.V, a + a = 0) {n : ℕ} {z z' : A.obj.gradedResolutionModule}
    (hz : z ∈ A.obj.gradedResolutionPiece (n + 1 : ℕ))
    (hz' : z' ∈ A.obj.gradedResolutionPiece (n + 1 : ℕ))
    (hinv : ∀ u, A.obj.gradedResolutionTopRep.ρ u z = z)
    (hinv' : ∀ u, A.obj.gradedResolutionTopRep.ρ u z' = z')
    (hdz : A.obj.gradedResolutionDifferential z = 0)
    (hdz' : A.obj.gradedResolutionDifferential z' = 0) {y : A.obj.gradedResolutionModule}
    (hy : y ∈ A.obj.gradedResolutionPiece n) (hyinv : ∀ u, A.obj.gradedResolutionTopRep.ρ u y = y)
    (hzy : z - z' = A.obj.gradedResolutionDifferential y) :
    smoothTensorInducedDiagonalClass.{u, v, w} U hU s A hA z hz hinv hdz =
      smoothTensorInducedDiagonalClass.{u, v, w} U hU s A hA z' hz' hinv' hdz' := by
  by_cases hz0 : z = 0
  · by_cases hz'0 : z' = 0
    · subst hz0 hz'0
      rfl
    -- Move `z'` to `z' + d y = z`.
    obtain ⟨Φ, hΦd, hΦι, hΦ, hΦz⟩ :=
      TopRep.exists_gradedResolutionTopRep_hom_apply_eq_add_of_add_self_eq_zero A.property hA hz'
        hinv' hz'0 hy hyinv
    exact smoothTensorInducedDiagonalClass_eq_of_hom_apply_eq U hU s A hA hz' hz hinv' hinv hdz'
      hdz Φ hΦd hΦι hΦ (by rw [hΦz, ← hzy, add_sub_cancel])
  -- Move `z` to `z + d (-y) = z'`.
  obtain ⟨Φ, hΦd, hΦι, hΦ, hΦz⟩ :=
    TopRep.exists_gradedResolutionTopRep_hom_apply_eq_add_of_add_self_eq_zero A.property hA hz
      hinv hz0 (neg_mem hy) fun u ↦ (map_neg (A.obj.gradedResolutionTopRep.ρ u) y).trans
        (congrArg Neg.neg (hyinv u))
  exact (smoothTensorInducedDiagonalClass_eq_of_hom_apply_eq U hU s A hA hz hz' hinv hinv' hdz
    hdz' Φ hΦd hΦι hΦ (by rw [hΦz, map_neg, ← hzy, ← sub_eq_add_neg, sub_sub_cancel])).symm

end Diagonal

end Contraction

/-! ### The comparison with the total resolution of the tensor-induced coefficients -/

section Comparison

-- Over a coefficient ring in `Type`, the tensor-induced coefficients live in the universe of `A`,
-- so that the universes of their total resolution are determined by unification.
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : Subgroup G) (hU : IsOpen (U : Set G)) (s : U.LeftTransversal) [U.FiniteIndex]
  [CompactSpace U] {R : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  [CompactSpace G] [Fintype (G ⧸ U)] [LinearOrder (G ⧸ U)]
  (A : SmoothDiscreteTopRep.{0, v, max v w} R U) (hA : ∀ a : A.obj.V, a + a = 0)

/-- **The comparison of the tensor-induced resolution with the total resolution** of the
tensor-induced coefficients: both are contracted onto `Ind⊗_U^G A`, and this is the morphism of
degree zero over the identity of `Ind⊗_U^G A` given by the comparison theorem
(`TopRep.ResolutionContraction.gradedComparison`), for the contraction of the tensor-induced
resolution through the order on `G ⧸ U`. -/
noncomputable def smoothTensorInducedGradedResolutionComparison :
    (smoothTensorInducedGradedResolutionFunctor U hU s).obj A ⟶
      smoothGradedResolutionFunctor.obj
        ((toSmoothDiscrete R G).obj
          (DiscreteRep.tensorInduced U hU s ((ofSmoothDiscrete R U).obj A))) :=
  ObjectProperty.homMk (smoothTensorInducedGradedResolutionContraction U hU s A hA).gradedComparison

/-- The comparison is the comparison of the contraction of the tensor-induced resolution with the
total resolution. -/
theorem smoothTensorInducedGradedResolutionComparison_hom :
    (smoothTensorInducedGradedResolutionComparison U hU s A hA).hom =
      (smoothTensorInducedGradedResolutionContraction U hU s A hA).gradedComparison :=
  (rfl)

/-- The comparison carries the total degree of the tensor-induced resolution to the degree of the
total resolution. -/
theorem isHomogeneous_smoothTensorInducedGradedResolutionComparison :
    LinearMap.IsHomogeneous
      (smoothTensorInducedGradedResolutionComparison U hU s A hA).hom.hom.toLinearMap
      (smoothTensorInducedGradedResolutionPiece U hU s A)
      (TopRep.gradedResolutionPiece ((toSmoothDiscrete R G).obj
          (DiscreteRep.tensorInduced U hU s ((ofSmoothDiscrete R U).obj A))).obj) 0 :=
  TopRep.ResolutionContraction.isHomogeneous_gradedComparison _

/-- The comparison commutes with the differentials: it carries the slot sum of the total
differential of `A` to the total differential of the tensor-induced coefficients. -/
theorem smoothTensorInducedGradedResolutionComparison_slotSum
    (y : ⨂[R] _ : G ⧸ U, A.obj.gradedResolutionModule) :
    (smoothTensorInducedGradedResolutionComparison U hU s A hA).hom.hom
        (PiTensorProduct.slotSum (G ⧸ U) (fun _ ↦ A.obj.gradedResolutionDifferential) y) =
      TopRep.gradedResolutionDifferential
          ((toSmoothDiscrete R G).obj
            (DiscreteRep.tensorInduced U hU s ((ofSmoothDiscrete R U).obj A))).obj
          ((smoothTensorInducedGradedResolutionComparison U hU s A hA).hom.hom y) := by
  -- The tensor-induced resolution has no pieces of negative total degree.
  have hneg : ∀ v ∈ smoothTensorInducedGradedResolutionPiece U hU s A (-1),
      (smoothTensorInducedGradedResolutionDifferential U hU s A).hom.hom v = 0 := by
    intro v hv
    rw [smoothTensorInducedGradedResolutionPiece_eq_bot_of_neg U hU s A
      (by norm_num : (-1 : ℤ) < 0), Submodule.mem_bot] at hv
    rw [hv, map_zero]
  have h := congrArg (fun f ↦ f.hom y)
    ((smoothTensorInducedGradedResolutionContraction U hU s A hA).gradedComparison_differential
      hneg)
  exact (congrArg _ (smoothTensorInducedGradedResolutionDifferential_apply U hU s A y).symm).trans
    (h.trans (TopRep.gradedResolutionTopRepDifferential_apply _ _))

/-- The comparison lies over the identity of the tensor-induced coefficients: it carries their
augmentation into the tensor-induced resolution to their augmentation into the total
resolution. -/
@[simp]
theorem smoothTensorInducedGradedResolutionComparison_augmentation
    (x : ((toSmoothDiscrete R G).obj
      (DiscreteRep.tensorInduced U hU s ((ofSmoothDiscrete R U).obj A))).obj.V) :
    (smoothTensorInducedGradedResolutionComparison U hU s A hA).hom.hom
        (PiTensorProduct.map (fun _ ↦ A.obj.gradedResolutionAugmentation) x) =
      TopRep.gradedResolutionAugmentation
        ((toSmoothDiscrete R G).obj
          (DiscreteRep.tensorInduced U hU s ((ofSmoothDiscrete R U).obj A))).obj x :=
  (congrArg _ (smoothTensorInducedGradedResolutionContraction_ι_apply U hU s A hA x).symm).trans
    (TopRep.ResolutionContraction.gradedComparison_ι_apply _ x)

/-- The comparison carries the diagonal tensor `z ⊗ ⋯ ⊗ z` of a homogeneous element of degree `n`
into degree `l * n` of the total resolution, for `l` the number of cosets. -/
theorem smoothTensorInducedGradedResolutionComparison_tprod_const_mem_gradedResolutionPiece
    {n : ℕ} {z : A.obj.gradedResolutionModule} (hz : z ∈ A.obj.gradedResolutionPiece n) :
    (smoothTensorInducedGradedResolutionComparison U hU s A hA).hom.hom
        (PiTensorProduct.tprod R fun _ : G ⧸ U ↦ z) ∈
      ((toSmoothDiscrete R G).obj (DiscreteRep.tensorInduced U hU s
        ((ofSmoothDiscrete R U).obj A))).obj.gradedResolutionPiece (Fintype.card (G ⧸ U) * n : ℕ) :=
  TopRep.ResolutionContraction.gradedComparison_mem_gradedResolutionPiece _
    (tprod_const_mem_smoothTensorInducedGradedResolutionPiece U hU s A hz)

/-- The comparison carries the diagonal tensor `z ⊗ ⋯ ⊗ z` of a `U`-invariant element to a
`G`-invariant element of the total resolution. -/
theorem gradedResolutionTopRep_ρ_smoothTensorInducedGradedResolutionComparison_tprod_const
    {z : A.obj.gradedResolutionModule} (hinv : ∀ u, A.obj.gradedResolutionTopRep.ρ u z = z)
    (g : G) :
    ((toSmoothDiscrete R G).obj (DiscreteRep.tensorInduced U hU s
        ((ofSmoothDiscrete R U).obj A))).obj.gradedResolutionTopRep.ρ g
        ((smoothTensorInducedGradedResolutionComparison U hU s A hA).hom.hom
          (PiTensorProduct.tprod R fun _ : G ⧸ U ↦ z)) =
      (smoothTensorInducedGradedResolutionComparison U hU s A hA).hom.hom
        (PiTensorProduct.tprod R fun _ : G ⧸ U ↦ z) :=
  TopRep.ResolutionContraction.gradedResolutionTopRep_ρ_gradedComparison _
    (smoothTensorInducedGradedResolutionFunctor_obj_ρ_tprod_const U hU s A hinv) g

/-- The comparison carries the diagonal tensor `z ⊗ ⋯ ⊗ z` of a cocycle to a cocycle of the total
resolution. -/
theorem gradedResolutionTopRepDifferential_smoothTensorInducedGradedResolutionComparison_eq_zero
    {z : A.obj.gradedResolutionModule} (hdz : A.obj.gradedResolutionDifferential z = 0) :
    ((toSmoothDiscrete R G).obj (DiscreteRep.tensorInduced U hU s
        ((ofSmoothDiscrete R U).obj A))).obj.gradedResolutionTopRepDifferential.hom
        ((smoothTensorInducedGradedResolutionComparison U hU s A hA).hom.hom
          (PiTensorProduct.tprod R fun _ : G ⧸ U ↦ z)) = 0 :=
  (TopRep.gradedResolutionTopRepDifferential_apply _ _).trans <|
    (smoothTensorInducedGradedResolutionComparison_slotSum U hU s A hA _).symm.trans <|
      (congrArg _ (PiTensorProduct.slotSum_tprod_eq_zero _ _ fun _ ↦ hdz)).trans (map_zero _)

/-- **The norm of a cocycle on the total resolution.** Let `z` be a `U`-invariant cocycle of degree
`n` of the total resolution of `A`, and `y` the image under the comparison of its diagonal tensor
`z ⊗ ⋯ ⊗ z`. Then `y` is a cocycle of degree `l * n` of the total resolution of `Ind⊗_U^G A`,
fixed by `G` (`smoothTensorInducedGradedResolutionComparison_tprod_const_mem_gradedResolutionPiece`,
`gradedResolutionTopRep_ρ_smoothTensorInducedGradedResolutionComparison_tprod_const`,
`gradedResolutionTopRepDifferential_smoothTensorInducedGradedResolutionComparison_eq_zero`), and
its class, for any such proofs `hy`, `hyinv` and `hdy`, is the norm of `z`. -/
theorem gradedCohomologyClass_smoothTensorInducedGradedResolutionComparison {n : ℕ}
    {z : A.obj.gradedResolutionModule} (hz : z ∈ A.obj.gradedResolutionPiece n)
    (hinv : ∀ u, A.obj.gradedResolutionTopRep.ρ u z = z)
    (hdz : A.obj.gradedResolutionDifferential z = 0)
    {y : ((toSmoothDiscrete R G).obj
      (DiscreteRep.tensorInduced U hU s ((ofSmoothDiscrete R U).obj A))).obj.gradedResolutionModule}
    (hy : y ∈ ((toSmoothDiscrete R G).obj (DiscreteRep.tensorInduced U hU s
      ((ofSmoothDiscrete R U).obj A))).obj.gradedResolutionPiece (Fintype.card (G ⧸ U) * n : ℕ))
    (hyinv : ∀ g, ((toSmoothDiscrete R G).obj (DiscreteRep.tensorInduced U hU s
      ((ofSmoothDiscrete R U).obj A))).obj.gradedResolutionTopRep.ρ g y = y)
    (hdy : ((toSmoothDiscrete R G).obj (DiscreteRep.tensorInduced U hU s
      ((ofSmoothDiscrete R U).obj A))).obj.gradedResolutionTopRepDifferential.hom y = 0)
    (hyz : y = (smoothTensorInducedGradedResolutionComparison U hU s A hA).hom.hom
      (PiTensorProduct.tprod R fun _ : G ⧸ U ↦ z)) :
    (TopRep.gradedResolutionContraction ((toSmoothDiscrete R G).obj (DiscreteRep.tensorInduced U hU
      s ((ofSmoothDiscrete R U).obj A))).property).gradedCohomologyClass y hy hyinv hdy =
      smoothTensorInducedDiagonalClass.{0, v, w} U hU s A hA z hz hinv hdz := by
  subst hyz
  rw [smoothTensorInducedDiagonalClass_eq]
  exact TopRep.ResolutionContraction.gradedCohomologyClass_gradedComparison _ _ _ _ _

end Comparison

end TauCeti
