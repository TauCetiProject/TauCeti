/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Open quotients of continuous actions and topological modules

Let `π : X → Y` be an equivariant map which is an open quotient map (`IsOpenQuotientMap`): it is
surjective, continuous and open, so `Y` carries the quotient topology of `X`. If the scalar
multiplication on `X` is continuous, then so is the scalar multiplication on `Y`
(`IsOpenQuotientMap.continuousSMul`), since its composite with the open quotient map `id × π` is
continuous. Together with `IsOpenQuotientMap.isTopologicalAddGroup` (in
`TauCeti.Topology.Algebra.Group.OpenQuotient`), this makes the target of an open quotient linear
map out of a topological vector space a topological vector space.

Local convexity passes to such targets as well: an open continuous linear map carries the convex
neighbourhoods of `x` to convex neighbourhoods of its image, so the codomain of an open quotient
linear map out of a locally convex space is locally convex
(`IsOpenQuotientMap.locallyConvexSpace`). The quotient map `E → E ⧸ S` by a submodule is an open
quotient map, so **quotients of locally convex spaces are locally convex**
(`Submodule.locallyConvexSpace_quotient`). This is the counterpart for quotients of Mathlib's
`LocallyConvexSpace.induced` and of its instance for submodules.

These results identify the quotient topology of a topological vector space presented as a
quotient, such as a cohomology space of closed forms modulo exact ones, as a locally convex
vector topology, without first building the quotient module `E ⧸ S`.

## Main results

* `IsOpenQuotientMap.continuousSMul`: the target of an open quotient equivariant map out of a
  space with continuous scalar multiplication has continuous scalar multiplication.
* `QuotientGroup.instContinuousSMulOfQuotientAction`: a continuous action descending to a
  coset space is continuous there when multiplication is separately continuous.
* `IsOpenQuotientMap.locallyConvexSpace`: the target of an open quotient linear map out of a
  locally convex space is locally convex.
* `Submodule.locallyConvexSpace_quotient`: the quotient of a locally convex topological module by
  a submodule is locally convex.
-/

public section

open Filter Topology

/-- **An open quotient preserves continuity of scalar multiplication.** If `f : X → Y` is an
equivariant map that is an open quotient map and the scalar multiplication of `R` on `X` is
continuous, then so is the scalar multiplication of `R` on `Y`, because its composite with the open
quotient map `id × f` is continuous. -/
theorem IsOpenQuotientMap.continuousSMul {F R X Y : Type*} [TopologicalSpace R] [SMul R X]
    [TopologicalSpace X] [ContinuousSMul R X] [SMul R Y] [TopologicalSpace Y] [FunLike F X Y]
    [MulActionHomClass F R X Y] {f : F} (hf : IsOpenQuotientMap f) : ContinuousSMul R Y := by
  refine ⟨?_⟩
  rw [← (IsOpenQuotientMap.id.prodMap hf).continuous_comp_iff]
  exact hf.continuous.comp continuous_smul |>.congr fun p ↦ by simp

/-- A continuous monoid action that descends to left cosets is jointly continuous on the
coset space, since the projection is an open quotient map. -/
instance (priority := low) QuotientGroup.instContinuousSMulOfQuotientAction
    {M G : Type*} [Monoid M] [TopologicalSpace M] [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [MulAction M G] [ContinuousSMul M G] {N : Subgroup G}
    [MulAction.QuotientAction M N] : ContinuousSMul M (G ⧸ N) :=
  let f : G →[M] (G ⧸ N) :=
    ⟨QuotientGroup.mk, fun m x ↦ (MulAction.Quotient.smul_mk N m x).symm⟩
  IsOpenQuotientMap.continuousSMul (f := f) QuotientGroup.isOpenQuotientMap_mk

/-- **An open quotient of a locally convex space is locally convex.** If `f : E →ₗ[𝕜] F` is an
open quotient map and `E` is locally convex, then so is `F`: the images of the convex
neighbourhoods of a preimage of a point form a basis of its neighbourhoods. -/
theorem IsOpenQuotientMap.locallyConvexSpace {𝕜 E F : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] [LocallyConvexSpace 𝕜 E]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] {f : E →ₗ[𝕜] F}
    (hf : IsOpenQuotientMap f) : LocallyConvexSpace 𝕜 F := by
  refine (locallyConvexSpace_iff_exists_convex_subset 𝕜 F).2 fun y U hU ↦ ?_
  obtain ⟨x, rfl⟩ := hf.surjective y
  obtain ⟨S, hS, hSc, hSU⟩ := (locallyConvexSpace_iff_exists_convex_subset 𝕜 E).1 ‹_› x _
    (hf.continuous.continuousAt.preimage_mem_nhds hU)
  exact ⟨f '' S, hf.isOpenMap.image_mem_nhds hS, hSc.linear_image f, Set.image_subset_iff.2 hSU⟩

/-- **Quotients of locally convex spaces are locally convex**: the quotient topology on `E ⧸ S`
is locally convex for every submodule `S` of a locally convex topological module `E`. -/
instance Submodule.locallyConvexSpace_quotient {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E]
    [LocallyConvexSpace 𝕜 E] (S : Submodule 𝕜 E) : LocallyConvexSpace 𝕜 (E ⧸ S) :=
  S.isOpenQuotientMap_mkQ.locallyConvexSpace
