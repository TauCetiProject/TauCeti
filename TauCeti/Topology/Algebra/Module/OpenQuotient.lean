/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Open quotients of topological groups and modules

Let `π : X → Y` be a homomorphism which is an open quotient map (`IsOpenQuotientMap`): it is
surjective, continuous and open, so `Y` carries the quotient topology of `X`. Then the algebraic
operations of `Y` are continuous as soon as those of `X` are, since their composites with the open
quotient map `π × π` are continuous. So the target of an open quotient homomorphism out of a
topological group is a topological group (`IsOpenQuotientMap.isTopologicalGroup`), and the
target of an open quotient equivariant map out of a module with continuous scalar multiplication
has continuous scalar multiplication (`IsOpenQuotientMap.continuousSMul`). These are the
counterparts for groups and modules of `IsOpenQuotientMap.isTopologicalRing`. Every surjective
homomorphism out of a topological group is an open quotient map for the topology it coinduces on
its target, by Mathlib's `MonoidHom.isOpenQuotientMap_of_isQuotientMap`.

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

* `IsOpenQuotientMap.isTopologicalGroup`, `IsOpenQuotientMap.isTopologicalAddGroup`: the target
  of an open quotient homomorphism out of a topological group is a topological group.
* `IsOpenQuotientMap.continuousSMul`: the target of an open quotient equivariant map out of a
  space with continuous scalar multiplication has continuous scalar multiplication.
* `IsOpenQuotientMap.locallyConvexSpace`: the target of an open quotient linear map out of a
  locally convex space is locally convex.
* `Submodule.locallyConvexSpace_quotient`: the quotient of a locally convex topological module by
  a submodule is locally convex.
-/

public section

open Filter Topology

/-- **An open quotient of a topological group is a topological group.** If `f : G → H` is a
homomorphism that is an open quotient map and `G` is a topological group, then multiplication and
inversion on `H` are continuous, because their composites with the open quotient map `f × f`
(resp. `f`) are continuous. -/
@[to_additive /-- **An open quotient of a topological additive group is a topological additive
group.** If `f : G → H` is an additive homomorphism that is an open quotient map and `G` is a
topological additive group, then addition and negation on `H` are continuous, because their
composites with the open quotient map `f × f` (resp. `f`) are continuous. -/]
theorem IsOpenQuotientMap.isTopologicalGroup {F G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [FunLike F G H] [MonoidHomClass F G H]
    {f : F} (hf : IsOpenQuotientMap f) : IsTopologicalGroup H := by
  have hmul : Continuous fun p : H × H ↦ p.1 * p.2 := by
    rw [← (hf.prodMap hf).continuous_comp_iff]
    exact hf.continuous.comp (continuous_fst.mul continuous_snd) |>.congr fun p ↦ by simp
  have hinv : Continuous fun h : H ↦ h⁻¹ := by
    rw [← hf.continuous_comp_iff]
    exact hf.continuous.comp continuous_inv |>.congr fun p ↦ by simp
  have : ContinuousMul H := ⟨hmul⟩
  have : ContinuousInv H := ⟨hinv⟩
  exact {}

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
