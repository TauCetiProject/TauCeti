/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.OpenMapping.Complete
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Maps.Strict.Module
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Topology.Algebra.Module.Submodule

/-!
# Henkel's open mapping theorem

A surjective equivariant additive map out of a complete first-countable uniform additive group is
open, provided the scalars carry a zero sequence of units and the target is a Baire space. This
file assembles that statement from the pieces built around it, in the stronger form that asks only
that the range of the map is not meagre in the target.

Each hypothesis pays for one step and no other.

* The zero sequence of units and a range that is not meagre give
  `TauCeti.HasZeroSequenceOfUnits.closure_image_mem_nhds_zero`: the *closure* of the image of a
  neighbourhood of zero is a neighbourhood of zero. A surjection onto a Baire space has such a
  range, and this is the only use the Baire hypothesis is put to here.
* Completeness and countable generation of `𝓝 0` remove the closure in
  `TauCeti.isOpenMap_of_closure_image_mem_nhds` via an antitone basis of zero-neighbourhoods
  `V` with `V (n + 1) + V (n + 1) ⊆ V n`.

This file feeds the Baire step into `TauCeti.isOpenMap_of_closure_image_mem_nhds`.

## Main results

* `TauCeti.HasZeroSequenceOfUnits.isOpenMap_of_not_isMeagre_range`: an equivariant additive map out
  of a complete first-countable uniform additive group is open as soon as its range is not meagre.
* `TauCeti.HasZeroSequenceOfUnits.isOpenMap`: Henkel's open mapping theorem for complete
  first-countable uniform additive groups.
* `TauCeti.HasZeroSequenceOfUnits.isQuotientMap`: the surjective map in `isOpenMap` induces the
  quotient topology on its target, so the target's topology is determined by the source's.
* `LinearMap.isStrictMap_of_isClosed_range_of_hasZeroSequenceOfUnits`: over a ring with a zero
  sequence of units, closed-range linear maps from a complete first-countable uniform module into
  a completely metrisable module are strict, assuming continuity at zero for the map and for the
  scalar action on the source, and continuity of constant scalar actions on the target.

The other two implications of Wedhorn's Theorem 6.16, that an open linear map is surjective and that
a continuous one has a complete target, are in `TauCeti.Topology.Algebra.OpenMapping.Converse`.

Mathlib's `MonoidHom.isOpenMap_of_sigmaCompact` proves openness for a continuous surjection from
a σ-compact source onto a T2 Baire target group (locally compact groups being the standard
example of such a target). Neither theorem implies the other: both ask the target to be Baire,
but this one asks the *source* to be complete and first countable where that one asks it to be
σ-compact, and neither of those conditions implies the other.

## References

* L. Henkel, *An Open Mapping Theorem for rings which have a zero sequence of units*,
  [arXiv:1407.5647](https://arxiv.org/abs/1407.5647).
* T. Wedhorn, *Adic Spaces*, Theorem 6.16.
* N. Bourbaki, *Topological Vector Spaces*, Chapter I, §3, Theorem 1 (Banach–Schauder open mapping
  theorem).
-/

public section

open Filter Topology

namespace TauCeti

variable {A M N : Type*} [MonoidWithZero A] [TopologicalSpace A] [HasZeroSequenceOfUnits A]
  [AddCommGroup M] [UniformSpace M] [IsUniformAddGroup M] [CompleteSpace M]
  [(𝓝 (0 : M)).IsCountablyGenerated] [MulActionWithZero A M]
  [AddGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] [T0Space N]
  [MulAction A N] [ContinuousConstSMul A N]

/-- **Openness from a non-meagre range.** An `A`-equivariant additive map from a complete
first-countable uniform additive group to a `T₀` topological additive group is open when its range
is not meagre and `A` has a zero sequence of units. The target need be neither a Baire space nor
complete.

Only continuity at zero is asked of `f`, and only continuity in the scalar at zero is asked of
the action, in the form `hc` that the Baire step already uses. -/
theorem HasZeroSequenceOfUnits.isOpenMap_of_not_isMeagre_range {F : Type*} [FunLike F M N]
    [MulActionHomClass F A M N] [AddMonoidHomClass F M N] (f : F) (hf : ¬ IsMeagre (Set.range f))
    (hfc : ContinuousAt (f : M → N) 0) (hc : ∀ x : M, ContinuousAt (fun a : A ↦ a • x) 0) :
    IsOpenMap (f : M → N) :=
  isOpenMap_of_closure_image_mem_nhds f hfc fun _ hU ↦
    HasZeroSequenceOfUnits.closure_image_mem_nhds_zero f hf hc hU

variable [BaireSpace N]

/-- **Henkel's open mapping theorem.** A surjective `A`-equivariant additive map from a complete
first-countable uniform additive group to a `T₀` Baire space is open, when `A` has a zero sequence
of units.

This is `TauCeti.HasZeroSequenceOfUnits.isOpenMap_of_not_isMeagre_range`, since a nonempty Baire
space is not meagre in itself. -/
theorem HasZeroSequenceOfUnits.isOpenMap {F : Type*} [FunLike F M N] [MulActionHomClass F A M N]
    [AddMonoidHomClass F M N] (f : F) (hf : Function.Surjective f)
    (hfc : ContinuousAt (f : M → N) 0) (hc : ∀ x : M, ContinuousAt (fun a : A ↦ a • x) 0) :
    IsOpenMap (f : M → N) :=
  HasZeroSequenceOfUnits.isOpenMap_of_not_isMeagre_range f
    (hf.range_eq ▸ not_isMeagre_of_isOpen isOpen_univ ⟨0, Set.mem_univ 0⟩) hfc hc

/-- **Henkel's theorem in quotient form.** Under exactly the hypotheses of
`TauCeti.HasZeroSequenceOfUnits.isOpenMap`, the map does not merely carry open sets to open sets:
the topology of `N` is the one coinduced from `M`, so a map out of `N` is continuous exactly when
its composite with `f` is.

The quotient conclusion needs `f` continuous everywhere, but that is not an extra hypothesis: an
additive homomorphism out of a topological group is continuous as soon as it is continuous at `0`
(`continuous_of_continuousAt_zero`), so `hfc` is the same assumption the open-mapping theorem
makes. This is the form behind `TauCeti.Huber.IsTateRing.isModuleTopology`, which pins down the
topology of a finite module over a Tate ring. -/
theorem HasZeroSequenceOfUnits.isQuotientMap {F : Type*} [FunLike F M N]
    [MulActionHomClass F A M N] [AddMonoidHomClass F M N] (f : F) (hf : Function.Surjective f)
    (hfc : ContinuousAt (f : M → N) 0) (hc : ∀ x : M, ContinuousAt (fun a : A ↦ a • x) 0) :
    IsQuotientMap (f : M → N) :=
  have hcont : Continuous (f : M → N) := continuous_of_continuousAt_zero f hfc
  (HasZeroSequenceOfUnits.isOpenMap f hf hfc hc).isQuotientMap hcont hf

end TauCeti

namespace LinearMap

open TopologicalSpace

variable {R E F : Type*} [Ring R] [TopologicalSpace R] [TauCeti.HasZeroSequenceOfUnits R]
  [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [Module R E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [IsCompletelyMetrizableSpace F] [Module R F] [ContinuousConstSMul R F]

/-- A linear map with closed range is strict when the scalar ring has a zero sequence of units,
the source is complete and first countable, and the target is completely metrisable. Only
continuity at zero is needed for the map and for scalar multiplication.

The target's additive operations need only be continuous: no uniform structure on the target
or uniform continuity of its operations is assumed. -/
theorem isStrictMap_of_isClosed_range_of_hasZeroSequenceOfUnits (f : E →ₗ[R] F)
    (hfc : ContinuousAt (f : E → F) 0)
    (hc : ∀ x : E, ContinuousAt (fun a : R ↦ a • x) 0)
    (hr : IsClosed (f.range : Set F)) : Topology.IsStrictMap (f : E → F) := by
  have : IsCompletelyMetrizableSpace f.range :=
    hr.isClosedEmbedding_subtypeVal.IsCompletelyMetrizableSpace
  have hcont : Continuous (f.rangeRestrict : E → f.range) :=
    (continuous_of_continuousAt_zero f hfc).subtype_mk _
  exact LinearMap.isStrictMap_iff_isOpenQuotientMap_rangeRestrict.mpr
    ⟨f.surjective_rangeRestrict, hcont,
      TauCeti.HasZeroSequenceOfUnits.isOpenMap f.rangeRestrict f.surjective_rangeRestrict
        hcont.continuousAt hc⟩

end LinearMap

end
