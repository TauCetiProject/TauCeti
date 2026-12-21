/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Topology.ContinuousMap.Bounded.Star
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Topology.ContinuousMap.Bounded.UniformContinuous
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Bounded continuous functions vanishing at infinity

The bounded continuous functions tending to zero at infinity form a closed subset of `X →ᵇ F`,
the range of Mathlib's inclusion `ZeroAtInftyContinuousMap.toBCF`
(`ZeroAtInftyContinuousMap.isClosed_range_toBCF`). So a uniform limit of functions vanishing at
infinity vanishes at infinity (`BoundedContinuousFunction.tendsto_cocompact_of_mem_closure`).

On a noncompact space a nonzero constant does not vanish at infinity, so it is not a uniform limit
of such functions (`BoundedContinuousFunction.const_notMem_closure_of_forall_tendsto_cocompact`).
Hence, as soon as `F` is nontrivial, a set of bounded uniformly continuous functions that all vanish
at infinity is not dense in the space of bounded uniformly continuous functions
(`BoundedContinuousFunction.not_dense_of_forall_tendsto_cocompact`).
For instance, smooth compactly supported functions are not uniformly dense there.

A bounded continuous function lies in this range exactly when it tends to zero at infinity
(`BoundedContinuousFunction.mem_range_toBCF_iff`). The range is an ideal: the product of a bounded
continuous function with a function vanishing at infinity, in either order, vanishes at infinity
(`BoundedContinuousFunction.mul_toBCF_mem_range_toBCF`,
`BoundedContinuousFunction.toBCF_mul_mem_range_toBCF`). For a normed star ring `β`, the inclusion
is the non-unital star-algebra homomorphism `ZeroAtInftyContinuousMap.toBCFNonUnitalStarAlgHom`.
-/

public section

open Filter Set Topology
open scoped BoundedContinuousFunction ZeroAtInfty

namespace BoundedContinuousFunction

variable {X F : Type*}

/-- **Vanishing at infinity passes to uniform limits.** A bounded continuous function in the
uniform closure of a set of bounded continuous functions tending to zero at infinity tends to zero
at infinity. -/
theorem tendsto_cocompact_of_mem_closure [TopologicalSpace X] [PseudoMetricSpace F] [Zero F]
    {S : Set (X →ᵇ F)} (hS : ∀ f ∈ S, Tendsto f (cocompact X) (𝓝 0)) {f : X →ᵇ F}
    (hf : f ∈ closure S) : Tendsto f (cocompact X) (𝓝 0) := by
  have hsub : S ⊆ range ZeroAtInftyContinuousMap.toBCF := fun g hg =>
    ⟨⟨⟨g, g.continuous⟩, hS g hg⟩, rfl⟩
  obtain ⟨g, rfl⟩ := closure_minimal hsub ZeroAtInftyContinuousMap.isClosed_range_toBCF hf
  exact zero_at_infty g

/-- **A nonzero constant is not a uniform limit of functions vanishing at infinity.** On a
noncompact space, no nonzero constant lies in the uniform closure of a set of bounded continuous
functions tending to zero at infinity. -/
theorem const_notMem_closure_of_forall_tendsto_cocompact [TopologicalSpace X] [NoncompactSpace X]
    [MetricSpace F] [Zero F] {S : Set (X →ᵇ F)} (hS : ∀ f ∈ S, Tendsto f (cocompact X) (𝓝 0))
    {c : F} (hc : c ≠ 0) : const X c ∉ closure S := fun h =>
  hc (tendsto_nhds_unique tendsto_const_nhds (tendsto_cocompact_of_mem_closure hS h))

/-- **Functions vanishing at infinity are not dense among bounded uniformly continuous
functions.** On a noncompact space, a set of bounded uniformly continuous functions which all tend
to zero at infinity is not dense in `uniformContinuousSubmodule 𝕜 X F`, as soon as `F` has a nonzero
vector: no nonzero constant lies in its closure. -/
theorem not_dense_of_forall_tendsto_cocompact {𝕜 : Type*} [NormedField 𝕜] [UniformSpace X]
    [NoncompactSpace X] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Nontrivial F]
    {S : Set (uniformContinuousSubmodule 𝕜 X F)}
    (hS : ∀ f ∈ S, Tendsto (f.val : X → F) (cocompact X) (𝓝 0)) : ¬ Dense S := by
  intro hd
  obtain ⟨c, hc⟩ := exists_ne (0 : F)
  let f : uniformContinuousSubmodule 𝕜 X F :=
    ⟨const X c, (mem_uniformContinuousSubmodule _).2 uniformContinuous_const⟩
  -- The inclusion into `X →ᵇ F` maps the closure of `S` into the closure of its image.
  have hf : f.val ∈ closure (Subtype.val '' S) :=
    map_mem_closure continuous_subtypeVal (hd f) fun g hg => mem_image_of_mem _ hg
  exact const_notMem_closure_of_forall_tendsto_cocompact (by simpa using hS) hc hf

/-- A bounded continuous function comes from a function vanishing at infinity exactly when it
tends to zero at infinity. -/
theorem mem_range_toBCF_iff [TopologicalSpace X] [PseudoMetricSpace F] [Zero F] {g : X →ᵇ F} :
    g ∈ range ZeroAtInftyContinuousMap.toBCF ↔ Tendsto g (cocompact X) (𝓝 0) := by
  refine ⟨?_, fun h => ⟨⟨⟨g, g.continuous⟩, h⟩, rfl⟩⟩
  rintro ⟨f, rfl⟩
  exact f.zero_at_infty'

/-- **Functions vanishing at infinity absorb bounded multipliers on the left.** The product of a
bounded continuous function with a function vanishing at infinity vanishes at infinity. -/
theorem mul_toBCF_mem_range_toBCF [TopologicalSpace X] [NonUnitalSeminormedRing F] (g : X →ᵇ F)
    (f : C₀(X, F)) : g * f.toBCF ∈ range ZeroAtInftyContinuousMap.toBCF :=
  mem_range_toBCF_iff.2 <| isBoundedUnder_le_mul_tendsto_zero
    (isBoundedUnder_of ⟨‖g‖, g.norm_coe_le_norm⟩) f.zero_at_infty'

/-- **Functions vanishing at infinity absorb bounded multipliers on the right.** The product of a
function vanishing at infinity with a bounded continuous function vanishes at infinity. -/
theorem toBCF_mul_mem_range_toBCF [TopologicalSpace X] [NonUnitalSeminormedRing F] (f : C₀(X, F))
    (g : X →ᵇ F) : f.toBCF * g ∈ range ZeroAtInftyContinuousMap.toBCF :=
  mem_range_toBCF_iff.2 <| f.zero_at_infty'.zero_mul_isBoundedUnder_le
    (isBoundedUnder_of ⟨‖g‖, g.norm_coe_le_norm⟩)

end BoundedContinuousFunction

namespace ZeroAtInftyContinuousMap

variable (R : Type*) {X β : Type*} [TopologicalSpace X] [PseudoMetricSpace R] [MonoidWithZero R]
  [NonUnitalNormedRing β] [StarRing β] [NormedStarGroup β] [DistribMulAction R β]
  [IsBoundedSMul R β]

/-- The inclusion `C₀(X, β) → (X →ᵇ β)` as a non-unital star-algebra homomorphism. -/
def toBCFNonUnitalStarAlgHom : C₀(X, β) →⋆ₙₐ[R] (X →ᵇ β) where
  toFun := toBCF
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp]
theorem coe_toBCFNonUnitalStarAlgHom :
    ⇑(toBCFNonUnitalStarAlgHom R : C₀(X, β) →⋆ₙₐ[R] (X →ᵇ β)) = toBCF :=
  (rfl)

theorem toBCFNonUnitalStarAlgHom_apply (f : C₀(X, β)) : toBCFNonUnitalStarAlgHom R f = f.toBCF :=
  (rfl)

theorem toBCFNonUnitalStarAlgHom_injective :
    Function.Injective (toBCFNonUnitalStarAlgHom R : C₀(X, β) →⋆ₙₐ[R] (X →ᵇ β)) :=
  toBCF_injective X β

end ZeroAtInftyContinuousMap
