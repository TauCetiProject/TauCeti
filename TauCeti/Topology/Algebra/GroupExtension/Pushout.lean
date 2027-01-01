/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Separation.Hausdorff
public import TauCeti.GroupTheory.GroupExtension.Quotient.Pushout

/-!
# Topology on the push-out of an extension along a surjective homomorphism

Let `1 → N → E → G → 1` be an extension of topological groups and `f : N →* M` a surjective
homomorphism whose kernel is normal in `E`. The push-out `1 → M → E ⧸ ker f → G → 1`
(`GroupExtension.pushoutOfSurjective`) has the quotient topology on its middle group. This file
shows that its projection is continuous, and that its inclusion is a closed embedding if `N` is
compact and the groups are Hausdorff, as for extensions of profinite groups.

## Main results

* `GroupExtension.continuous_pushoutOfSurjective_rightHom`: the projection is continuous.
* `GroupExtension.isClosedEmbedding_pushoutOfSurjective_inl`: the inclusion is a closed embedding.
-/

public section

namespace GroupExtension

variable {N E G M : Type*} [Group N] [Group E] [Group G] [Group M] (S : GroupExtension N E G)
  {f : N →* M} [(f.ker.map S.inl).Normal] (hf : Function.Surjective f)
  [TopologicalSpace E]

/-- The projection of the push-out is continuous if that of the extension is. -/
theorem continuous_pushoutOfSurjective_rightHom [TopologicalSpace G]
    (h : Continuous S.rightHom) : Continuous (S.pushoutOfSurjective hf).rightHom :=
  isQuotientMap_quotient_mk'.continuous_iff.2 <| h.congr fun e ↦
    (S.pushoutOfSurjective_rightHom_mk hf e).symm

/-- **The kernel of the push-out is a closed subgroup**, with the subspace topology, for a compact
kernel `N` and Hausdorff groups `E` and `M`. -/
theorem isClosedEmbedding_pushoutOfSurjective_inl [TopologicalSpace N] [TopologicalSpace M]
    [CompactSpace N] [T2Space M] [T2Space E]
    [IsTopologicalGroup E] (hinl : Continuous S.inl) (hfc : Continuous f) :
    Topology.IsClosedEmbedding (S.pushoutOfSurjective hf).inl := by
  have hker : IsClosed (f.ker : Set N) := isClosed_singleton.preimage hfc
  have : IsClosed ((f.ker.map S.inl : Subgroup E) : Set E) :=
    (hker.isCompact.image hinl).isClosed
  have : CompactSpace M := ⟨hf.range_eq ▸ isCompact_range hfc⟩
  refine Continuous.isClosedEmbedding ?_ (S.pushoutOfSurjective hf).inl_injective
  refine (hfc.isClosedMap.isQuotientMap hfc hf).continuous_iff.2 ?_
  exact (QuotientGroup.continuous_mk.comp hinl).congr fun n ↦
    (S.pushoutOfSurjective_inl_apply hf n).symm

end GroupExtension
