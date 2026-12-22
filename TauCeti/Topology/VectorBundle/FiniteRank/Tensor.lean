/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Pullback
public import TauCeti.Topology.VectorBundle.TensorProduct.Operations
public import TauCeti.Analysis.Normed.Operator.Kronecker

/-!
# Tensor products of finite-rank bundle cores

The tensor product of two point-indexed cores of ranks `a` and `b` has rank `a * b`, the
intersections of the two charts at each point, and the Kronecker products of the two
transition maps as its transitions (`ContinuousLinearMap.kronecker`, with coordinate pair
`(i, j)` at index `finProdFinEquiv (i, j)`). The mixed-product law for Kronecker products is
exactly the cocycle condition, so this is again a Mathlib `VectorBundleCore`.

Two bundle morphisms have the Kronecker product of their chart operators as tensor product,
a continuous fibrewise linear map whose fibre maps are the Kronecker products of the fibre maps
(`FiniteRankBundleCore.fiberMap_tensorHom`). The construction is a bifunctor: it preserves
identities and composition, is additive in each variable, preserves isomorphisms, and commutes
strictly with pullback along continuous maps of bases (`pullback_tensor`,
`pullbackMap_tensorHom`). The base is arbitrary, and the scalar field need not be complete.

The fibre of `tensor A D` at `x` is the tensor product of the fibres of `A` and `D`
(`FiniteRankBundleCore.tensorFiberEquiv`, reading the coordinate at `finProdFinEquiv (i, j)` as
the coefficient of `Pi.single i 1 ⊗ₜ Pi.single j 1`). Over a complete scalar field this
identification is a homeomorphism of total spaces with the tensor-product bundle
`fun x ↦ A.core.Fiber x ⊗[𝕜] D.core.Fiber x` of
`TauCeti.Topology.VectorBundle.TensorProduct.Basic`
(`FiniteRankBundleCore.tensorTotalSpaceHomeomorph`): in the charts induced by the charts of `A`
and `D` it is a fixed linear isomorphism of model fibres
(`FiniteRankBundleCore.tensorFiberEquiv_inCoordinates`), because Kronecker products of
transitions are `TensorProduct.map` of the transitions in these coordinates. It carries
`tensorHom f g` to the fibrewise tensor product `TauCeti.bundleTensorMap` of the fibre maps
(`FiniteRankBundleCore.tensorTotalSpaceHomeomorph_naturality`).

The construction uses Mathlib's coordinate cores and the coordinate morphisms
`VectorBundleCore.CoordinateHom`.
-/

public section

open Bundle CategoryTheory VectorBundleCore Set
open scoped TensorProduct Topology

namespace TauCeti.FiniteRankBundleCore

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]

/-- The tensor product, with intersected charts and Kronecker products of the transitions. -/
-- Expose the rank projection so the dependent model reduces to the product coordinates.
@[expose]
def tensor (A D : FiniteRankBundleCore 𝕜 B) : FiniteRankBundleCore 𝕜 B where
  rank := A.rank * D.rank
  core :=
    { baseSet := fun i => A.core.baseSet i ∩ D.core.baseSet i
      isOpen_baseSet := fun i => (A.core.isOpen_baseSet i).inter (D.core.isOpen_baseSet i)
      indexAt := id
      mem_baseSet_at := fun x => by
        simpa only [mem_inter_iff, id_eq, A.indexAt_eq, D.indexAt_eq] using
          And.intro (A.core.mem_baseSet_at x) (D.core.mem_baseSet_at x)
      coordChange := fun i j x =>
        (A.core.coordChange i j x).kronecker (D.core.coordChange i j x)
      coordChange_self := fun i x hx v => by
        rw [A.core.coordChange_self_eq_id hx.1, D.core.coordChange_self_eq_id hx.2,
          ContinuousLinearMap.id_kronecker_id, ContinuousLinearMap.id_apply]
      continuousOn_coordChange := fun i j =>
        ((A.core.continuousOn_coordChange i j).mono
          (inter_subset_inter inter_subset_left inter_subset_left)).clm_kronecker
          ((D.core.continuousOn_coordChange i j).mono
            (inter_subset_inter inter_subset_right inter_subset_right))
      coordChange_comp := fun i j k x hx v => by
        rw [← ContinuousLinearMap.comp_apply, ContinuousLinearMap.kronecker_comp_kronecker,
          A.core.coordChange_linear_comp i j k x ⟨⟨hx.1.1.1, hx.1.2.1⟩, hx.2.1⟩,
          D.core.coordChange_linear_comp i j k x ⟨⟨hx.1.1.2, hx.1.2.2⟩, hx.2.2⟩] }
  indexAt_eq := fun _ => rfl

@[simp] theorem rank_tensor (A D : FiniteRankBundleCore 𝕜 B) :
    (tensor A D).rank = A.rank * D.rank := (rfl)

@[simp] theorem localTriv_baseSet_tensor (A D : FiniteRankBundleCore 𝕜 B) (i : B) :
    ((tensor A D).core.localTriv i).baseSet = A.core.baseSet i ∩ D.core.baseSet i := (rfl)

/-- The transitions of the tensor product are the Kronecker products of the transitions. -/
@[simp] theorem coordChange_tensor (A D : FiniteRankBundleCore 𝕜 B) (i j x : B) :
    (tensor A D).core.coordChange i j x =
      (A.core.coordChange i j x).kronecker (D.core.coordChange i j x) := (rfl)

variable {A A' A'' D D' D'' : FiniteRankBundleCore 𝕜 B}

/-- Changing frames in a tensor product acts separately on the two operator factors.
The formula holds even outside the chart domains, using the core transition operators there. -/
@[simp]
theorem inChartCoordinates_tensor_kronecker (A A' D D' : FiniteRankBundleCore 𝕜 B)
    (f : (Fin A.rank → 𝕜) →L[𝕜] (Fin A'.rank → 𝕜))
    (g : (Fin D.rank → 𝕜) →L[𝕜] (Fin D'.rank → 𝕜)) (i j x : B) :
    (tensor A D).core.inChartCoordinates (tensor A' D').core i j x (f.kronecker g) =
      (A.core.inChartCoordinates A'.core i j x f).kronecker
        (D.core.inChartCoordinates D'.core i j x g) := by
  -- Normalize the dependent coordinate spaces; the tensor core has indexAt = id and
  -- coordChange = the Kronecker product, which identifies the first frame-change expression.
  dsimp +instances only [tensor]
  calc
    _ = ((A'.core.coordChange x j x).kronecker (D'.core.coordChange x j x)).comp
        ((f.kronecker g).comp
          ((A.core.coordChange i x x).kronecker (D.core.coordChange i x x))) := by
      ext v
      simp only [VectorBundleCore.inChartCoordinates_apply, ContinuousLinearMap.comp_apply]
      rfl
    _ = ((A'.core.coordChange x j x).comp (f.comp (A.core.coordChange i x x))).kronecker
        ((D'.core.coordChange x j x).comp (g.comp (D.core.coordChange i x x))) := by
      rw [ContinuousLinearMap.kronecker_comp_kronecker,
        ContinuousLinearMap.kronecker_comp_kronecker]
    _ = _ := by
      congr 1 <;> ext v <;>
        simp only [VectorBundleCore.inChartCoordinates_apply, ContinuousLinearMap.comp_apply,
          indexAt_eq]

/-- The tensor product of two bundle maps, given in charts by Kronecker products of the chart
operators. -/
def tensorHom (f : A ⟶ A') (g : D ⟶ D') : tensor A D ⟶ tensor A' D' where
  operator i j :=
    ⟨fun x => (f.operator i j ⟨x.val, x.property.1.1, x.property.2.1⟩).kronecker
        (g.operator i j ⟨x.val, x.property.1.2, x.property.2.2⟩),
      ((f.operator i j).continuous.comp (continuous_subtypeVal.subtype_mk _)).clm_kronecker
        ((g.operator i j).continuous.comp (continuous_subtypeVal.subtype_mk _))⟩
  compatible i i' j j' x hi hi' hj hj' v := by
    -- Both sides are Kronecker products; compare the two factors as operators.
    change ((A'.core.coordChange j j' x).kronecker (D'.core.coordChange j j' x)).comp
        ((f.operator i j ⟨x, hi.1, hj.1⟩).kronecker (g.operator i j ⟨x, hi.2, hj.2⟩)) v =
      ((f.operator i' j' ⟨x, hi'.1, hj'.1⟩).kronecker (g.operator i' j' ⟨x, hi'.2, hj'.2⟩)).comp
        ((A.core.coordChange i i' x).kronecker (D.core.coordChange i i' x)) v
    rw [ContinuousLinearMap.kronecker_comp_kronecker, ContinuousLinearMap.kronecker_comp_kronecker,
      f.coordChange_comp_operator i i' j j' x hi.1 hi'.1 hj.1 hj'.1,
      g.coordChange_comp_operator i i' j j' x hi.2 hi'.2 hj.2 hj'.2]

/-- On every fibre, the tensor product of two bundle maps is the Kronecker product of their
fibre maps. -/
@[simp] theorem fiberMap_tensorHom (f : A ⟶ A') (g : D ⟶ D') (x : B) :
    (tensorHom f g).fiberMap x = (f.fiberMap x).kronecker (g.fiberMap x) := by
  calc
    _ = (f.operator x x ⟨x, A.mem_baseSet_self x, A'.mem_baseSet_self x⟩).kronecker
        (g.operator x x ⟨x, D.mem_baseSet_self x, D'.mem_baseSet_self x⟩) :=
      CoordinateHom.fiberMap_def _ x
    _ = _ := by rw [operator_self, operator_self]

/-- The tensor product of two identity morphisms is the identity. -/
@[simp] theorem id_tensorHom_id (A D : FiniteRankBundleCore 𝕜 B) :
    tensorHom (𝟙 A) (𝟙 D) = 𝟙 (tensor A D) := by
  apply hom_ext
  intro x
  rw [fiberMap_tensorHom, fiberMap_id, fiberMap_id, fiberMap_id]
  exact ContinuousLinearMap.id_kronecker_id

-- In the following proofs the fibre maps of tensor products have the product coordinates as
-- model, which the Kronecker-product lemmas state for `Fin (A.rank * D.rank) → 𝕜`; the exposed
-- rank projection identifies the two models.

/-- Tensor products of morphisms compose factorwise: composing in both factors simultaneously
commutes with forming the tensor product. -/
@[reassoc (attr := simp)] theorem tensorHom_comp_tensorHom (f : A ⟶ A') (f' : A' ⟶ A'')
    (g : D ⟶ D') (g' : D' ⟶ D'') :
    tensorHom f g ≫ tensorHom f' g' = tensorHom (f ≫ f') (g ≫ g') := by
  apply hom_ext
  intro x
  rw [fiberMap_comp, fiberMap_tensorHom, fiberMap_tensorHom, fiberMap_tensorHom, fiberMap_comp,
    fiberMap_comp]
  exact ContinuousLinearMap.kronecker_comp_kronecker _ _ _ _

@[simp] theorem add_tensorHom (f f' : A ⟶ A') (g : D ⟶ D') :
    tensorHom (f + f') g = tensorHom f g + tensorHom f' g := by
  apply hom_ext
  intro x
  rw [fiberMap_add, fiberMap_tensorHom, fiberMap_tensorHom, fiberMap_tensorHom, fiberMap_add]
  exact ContinuousLinearMap.add_kronecker _ _ _

@[simp] theorem tensorHom_add (f : A ⟶ A') (g g' : D ⟶ D') :
    tensorHom f (g + g') = tensorHom f g + tensorHom f g' := by
  apply hom_ext
  intro x
  rw [fiberMap_add, fiberMap_tensorHom, fiberMap_tensorHom, fiberMap_tensorHom, fiberMap_add]
  exact ContinuousLinearMap.kronecker_add _ _ _

@[simp] theorem zero_tensorHom (g : D ⟶ D') : tensorHom (0 : A ⟶ A') g = 0 := by
  apply hom_ext
  intro x
  rw [fiberMap_tensorHom, CoordinateHom.fiberMap_zero, CoordinateHom.fiberMap_zero]
  exact ContinuousLinearMap.zero_kronecker _

@[simp] theorem tensorHom_zero (f : A ⟶ A') : tensorHom f (0 : D ⟶ D') = 0 := by
  apply hom_ext
  intro x
  rw [fiberMap_tensorHom, CoordinateHom.fiberMap_zero, CoordinateHom.fiberMap_zero]
  exact ContinuousLinearMap.kronecker_zero _

@[simp] theorem neg_tensorHom (f : A ⟶ A') (g : D ⟶ D') :
    tensorHom (-f) g = -tensorHom f g := by
  rw [eq_neg_iff_add_eq_zero, ← add_tensorHom, neg_add_cancel, zero_tensorHom]

@[simp] theorem tensorHom_neg (f : A ⟶ A') (g : D ⟶ D') :
    tensorHom f (-g) = -tensorHom f g := by
  rw [eq_neg_iff_add_eq_zero, ← tensorHom_add, neg_add_cancel, tensorHom_zero]

/-- The tensor product of two bundle isomorphisms is an isomorphism. -/
instance (f : A ⟶ A') (g : D ⟶ D') [IsIso f] [IsIso g] : IsIso (tensorHom f g) :=
  ⟨tensorHom (inv f) (inv g), by simp, by simp⟩

section Pullback

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pulling back commutes strictly with tensor products of cores. -/
@[simp] theorem pullback_tensor (A D : FiniteRankBundleCore 𝕜 Y) (f : C(X, Y)) :
    (tensor A D).pullback f = tensor (A.pullback f) (D.pullback f) := (rfl)

/-- Pulling back commutes with tensor products of bundle morphisms. -/
@[simp] theorem pullbackMap_tensorHom {A A' D D' : FiniteRankBundleCore 𝕜 Y}
    (a : A ⟶ A') (b : D ⟶ D') (f : C(X, Y)) :
    pullbackMap (tensorHom a b) f = tensorHom (pullbackMap a f) (pullbackMap b f) := by
  apply hom_ext
  intro x
  rw [fiberMap_pullbackMap, fiberMap_tensorHom, ← fiberMap_pullbackMap a f x,
    ← fiberMap_pullbackMap b f x]
  -- `(tensor A D).pullback f` is definitionally `tensor (A.pullback f) (D.pullback f)`
  -- (`pullback_tensor`), identifying the implicit cores of `fiberMap` on the right.
  exact Eq.symm (fiberMap_tensorHom _ _ x)

end Pullback

/-! ### Identification with the tensor-product bundle -/

section TensorProductBundle

variable (A D : FiniteRankBundleCore 𝕜 B)
  [∀ x, TopologicalSpace (A.core.Fiber x ⊗[𝕜] D.core.Fiber x)]
  [∀ x, IsModuleTopology 𝕜 (A.core.Fiber x ⊗[𝕜] D.core.Fiber x)]

/-- The fibres of the tensor core carry the product topology of their model, a module topology. -/
local instance (x : B) : IsModuleTopology 𝕜 ((tensor A D).core.Fiber x) :=
  inferInstanceAs (IsModuleTopology 𝕜 (Fin (A.rank * D.rank) → 𝕜))

/-- The fibre of the tensor core `tensor A D` at `x` is the tensor product of the fibres of `A`
and `D`: the coordinate at `finProdFinEquiv (i, j)` is the coefficient of
`Pi.single i 1 ⊗ₜ Pi.single j 1` (`TauCeti.piTensorEquiv`). -/
noncomputable def tensorFiberEquiv (x : B) :
    (tensor A D).core.Fiber x ≃L[𝕜] A.core.Fiber x ⊗[𝕜] D.core.Fiber x :=
  LinearEquiv.toContinuousLinearEquivOfIsModuleTopology
    (M := (tensor A D).core.Fiber x) (N := A.core.Fiber x ⊗[𝕜] D.core.Fiber x)
    (piTensorEquiv 𝕜 A.rank D.rank).symm

theorem tensorFiberEquiv_apply (x : B) (v : (tensor A D).core.Fiber x) :
    tensorFiberEquiv A D x v = (piTensorEquiv 𝕜 A.rank D.rank).symm v := by
  unfold tensorFiberEquiv
  exact congrFun (LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology _) v

theorem tensorFiberEquiv_symm_apply (x : B) (u : A.core.Fiber x ⊗[𝕜] D.core.Fiber x) :
    (tensorFiberEquiv A D x).symm u = piTensorEquiv 𝕜 A.rank D.rank u :=
  (ContinuousLinearEquiv.symm_apply_eq _).2 ((tensorFiberEquiv_apply A D x _).trans
    ((piTensorEquiv 𝕜 A.rank D.rank).symm_apply_apply u)).symm

/-- The coordinate of a pure tensor at `finProdFinEquiv (i, j)` is the product of the
coordinates of its factors. -/
@[simp] theorem tensorFiberEquiv_symm_tmul_apply (x : B) (u : A.core.Fiber x)
    (w : D.core.Fiber x) (i : Fin A.rank) (j : Fin D.rank) :
    (tensorFiberEquiv A D x).symm (u ⊗ₜ w) (finProdFinEquiv (i, j)) = u i * w j :=
  (congrFun (tensorFiberEquiv_symm_apply A D x (u ⊗ₜ w)) _).trans
    (piTensorEquiv_tmul_apply u w i j)

/-- A coordinate vector supported at `finProdFinEquiv (i, j)` is a pure tensor of coordinate
vectors. -/
@[simp] theorem tensorFiberEquiv_single (x : B) (i : Fin A.rank) (j : Fin D.rank) (r : 𝕜) :
    tensorFiberEquiv A D x (Pi.single (finProdFinEquiv (i, j)) r) =
      (Pi.single i r : A.core.Fiber x) ⊗ₜ (Pi.single j 1 : D.core.Fiber x) :=
  (tensorFiberEquiv_apply A D x _).trans (piTensorEquiv_symm_single i j r)

/-- In the charts at `a` containing `x`, reading `tensorFiberEquiv A D x v` through
`TensorProduct.inCoordinates` recovers the coordinates of `v` in `(tensor A D).core.localTriv a`,
read as a tensor. -/
theorem tensorFiberEquiv_inCoordinates (a x : B)
    (hxA : x ∈ A.core.baseSet a) (hxD : x ∈ D.core.baseSet a)
    (v : (tensor A D).core.Fiber x) :
    TensorProduct.inCoordinates (Fin A.rank → 𝕜) A.core.Fiber (Fin D.rank → 𝕜) D.core.Fiber
        a x a x (tensorFiberEquiv A D x v) =
      ((ProjectiveTensor.linearEquiv 𝕜 _ _).symm.toLinearMap ∘ₗ
        (piTensorEquiv 𝕜 A.rank D.rank).symm.toLinearMap)
        (((tensor A D).core.localTriv a) ⟨x, v⟩).2 := by
  rw [TensorProduct.inCoordinates_eq (by rwa [A.trivializationAt_core])
    (by rwa [D.trivializationAt_core]), linearEquivAt_trivializationAt_core,
    linearEquivAt_trivializationAt_core, tensorFiberEquiv_apply, localTriv_apply,
    coordChange_tensor, (tensor A D).indexAt_eq]
  -- `v` lives in the fibre, only definitionally the model `Fin (A.rank * D.rank) → 𝕜`, so `simp`
  -- and `rw` cannot apply `piTensorEquiv_symm_kronecker_apply` or `LinearMap.comp_apply` here.
  refine (congrArg ProjectiveTensor.mk (ContinuousLinearMap.piTensorEquiv_symm_kronecker_apply _ _
    (v : Fin (A.rank * D.rank) → 𝕜)).symm).trans ?_
  exact (ProjectiveTensor.linearEquiv_symm_apply _).symm.trans (LinearMap.comp_apply _ _ _).symm

/-- Near any point `p` of the total space of the tensor core, `tensorFiberEquiv` read through
`TensorProduct.inCoordinates` at `p.proj` is a fixed linear map applied to the coordinates in
`(tensor A D).core.localTriv p.proj`. -/
theorem tensorFiberEquiv_inCoordinates_eventuallyEq (p : (tensor A D).core.TotalSpace) :
    (fun q : (tensor A D).core.TotalSpace ↦
      TensorProduct.inCoordinates (Fin A.rank → 𝕜) A.core.Fiber (Fin D.rank → 𝕜) D.core.Fiber
        p.proj q.proj p.proj q.proj (tensorFiberEquiv A D q.proj q.snd)) =ᶠ[𝓝 p]
      fun q ↦ ((ProjectiveTensor.linearEquiv 𝕜 _ _).symm.toLinearMap ∘ₗ
        (piTensorEquiv 𝕜 A.rank D.rank).symm.toLinearMap)
        (((tensor A D).core.localTriv p.proj) q).2 := by
  have hp : p ∈ ((tensor A D).core.localTriv p.proj).source :=
    ((tensor A D).core.mem_localTriv_source p.proj p).2 ((tensor A D).core.mem_baseSet_at p.proj)
  filter_upwards [((tensor A D).core.localTriv p.proj).open_source.mem_nhds hp] with q hq
  have hq' := ((tensor A D).core.mem_localTriv_source p.proj q).1 hq
  exact tensorFiberEquiv_inCoordinates A D p.proj q.proj hq'.1 hq'.2 q.snd

variable [CompleteSpace 𝕜]

/-- Reading the coordinates of the tensor core as tensors is continuous on total spaces. -/
theorem continuous_tensorFiberEquiv :
    Continuous fun p : (tensor A D).core.TotalSpace ↦
      TotalSpace.mk' (ProjectiveTensor 𝕜 (Fin A.rank → 𝕜) (Fin D.rank → 𝕜))
        (E := fun x ↦ A.core.Fiber x ⊗[𝕜] D.core.Fiber x) p.proj
        (tensorFiberEquiv A D p.proj p.snd) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  rw [continuousAt_tensorProduct_bundle]
  refine ⟨(tensor A D).core.continuous_proj.continuousAt, ?_⟩
  have hU := ((tensor A D).core.localTriv p.proj).open_source.mem_nhds
    (((tensor A D).core.mem_localTriv_source p.proj p).2 ((tensor A D).core.mem_baseSet_at p.proj))
  have hc := (((tensor A D).core.localTriv p.proj).continuousOn.continuousAt hU).snd
  have hL := ((ProjectiveTensor.linearEquiv 𝕜 (Fin A.rank → 𝕜) (Fin D.rank → 𝕜)).symm.toLinearMap ∘ₗ
    (piTensorEquiv 𝕜 A.rank D.rank).symm.toLinearMap).continuous_of_finiteDimensional
  exact (hL.continuousAt.comp hc).congr (tensorFiberEquiv_inCoordinates_eventuallyEq A D p).symm

/-- The total space of the tensor core `tensor A D` is homeomorphic, over the identity of the
base, to the tensor-product bundle `fun x ↦ A.core.Fiber x ⊗[𝕜] D.core.Fiber x`, by
`tensorFiberEquiv` on every fibre. -/
noncomputable def tensorTotalSpaceHomeomorph :
    (tensor A D).core.TotalSpace ≃ₜ
      TotalSpace (ProjectiveTensor 𝕜 (Fin A.rank → 𝕜) (Fin D.rank → 𝕜))
        (fun x ↦ A.core.Fiber x ⊗[𝕜] D.core.Fiber x) :=
  bundleHomeomorph (tensorFiberEquiv A D) (continuous_tensorFiberEquiv A D)

@[simp] theorem tensorTotalSpaceHomeomorph_apply (p : (tensor A D).core.TotalSpace) :
    tensorTotalSpaceHomeomorph A D p = ⟨p.proj, tensorFiberEquiv A D p.proj p.snd⟩ :=
  bundleHomeomorph_apply _ _ p

@[simp] theorem tensorTotalSpaceHomeomorph_symm_apply
    (p : TotalSpace (ProjectiveTensor 𝕜 (Fin A.rank → 𝕜) (Fin D.rank → 𝕜))
      (fun x ↦ A.core.Fiber x ⊗[𝕜] D.core.Fiber x)) :
    (tensorTotalSpaceHomeomorph A D).symm p =
      ⟨p.proj, (tensorFiberEquiv A D p.proj).symm p.snd⟩ :=
  bundleHomeomorph_symm_apply _ _ p

end TensorProductBundle

section TensorProductBundleNaturality

variable {A A' D D' : FiniteRankBundleCore 𝕜 B}
  [∀ x, TopologicalSpace (A.core.Fiber x ⊗[𝕜] D.core.Fiber x)]
  [∀ x, IsModuleTopology 𝕜 (A.core.Fiber x ⊗[𝕜] D.core.Fiber x)]
  [∀ x, TopologicalSpace (A'.core.Fiber x ⊗[𝕜] D'.core.Fiber x)]
  [∀ x, IsModuleTopology 𝕜 (A'.core.Fiber x ⊗[𝕜] D'.core.Fiber x)]

/-- Under `tensorFiberEquiv`, the tensor product `tensorHom f g` of bundle maps acts as the
fibrewise tensor product `TauCeti.bundleTensorMap` of their fibre maps. -/
theorem tensorFiberEquiv_fiberMap_tensorHom (f : A ⟶ A') (g : D ⟶ D') (x : B)
    (v : (tensor A D).core.Fiber x) :
    tensorFiberEquiv A' D' x ((tensorHom f g).fiberMap x v) =
      bundleTensorMap (E₁ := A.core.Fiber) (E₁' := A'.core.Fiber) (E₂ := D.core.Fiber)
        (E₂' := D'.core.Fiber) f.fiberMap g.fiberMap x (tensorFiberEquiv A D x v) := by
  -- The fibre map of `tensorHom f g` has the fibre types of `tensor A D`, which are only
  -- definitionally the coordinate spaces, so the rewrites go through `Eq.trans` at that type.
  have h := congrArg (fun L ↦ (piTensorEquiv 𝕜 A'.rank D'.rank).symm (L v))
    (fiberMap_tensorHom f g x)
  refine (tensorFiberEquiv_apply A' D' x _).trans (h.trans
    ((ContinuousLinearMap.piTensorEquiv_symm_kronecker_apply _ _ _).trans ?_))
  rw [tensorFiberEquiv_apply]
  induction (piTensorEquiv 𝕜 A.rank D.rank).symm v using TensorProduct.inductionOn with
  | tmul u w => exact (bundleTensorMap_tmul (E₁ := A.core.Fiber) (E₁' := A'.core.Fiber)
      (E₂ := D.core.Fiber) (E₂' := D'.core.Fiber) f.fiberMap g.fiberMap x u w).symm
  | add s t hs ht => rw [map_add, hs, ht]; exact (map_add _ s t).symm

/-- `tensorTotalSpaceHomeomorph` intertwines `tensorHom f g` on the tensor core with the fibrewise
tensor product `TauCeti.bundleTensorMap` of the fibre maps on the tensor-product bundle. -/
theorem tensorTotalSpaceHomeomorph_naturality [CompleteSpace 𝕜] (f : A ⟶ A') (g : D ⟶ D')
    (p : (tensor A D).core.TotalSpace) :
    tensorTotalSpaceHomeomorph A' D' ((tensorHom f g).totalSpaceMap p) =
      ⟨p.proj, bundleTensorMap (E₁ := A.core.Fiber) (E₁' := A'.core.Fiber) (E₂ := D.core.Fiber)
        (E₂' := D'.core.Fiber) f.fiberMap g.fiberMap p.proj
          (tensorTotalSpaceHomeomorph A D p).snd⟩ := by
  rcases p with ⟨x, v⟩
  rw [CoordinateHom.totalSpaceMap_mk, tensorTotalSpaceHomeomorph_apply,
    tensorTotalSpaceHomeomorph_apply]
  exact congrArg (TotalSpace.mk' (ProjectiveTensor 𝕜 (Fin A'.rank → 𝕜) (Fin D'.rank → 𝕜)) x)
    (tensorFiberEquiv_fiberMap_tensorHom f g x v)

end TensorProductBundleNaturality

end TauCeti.FiniteRankBundleCore
