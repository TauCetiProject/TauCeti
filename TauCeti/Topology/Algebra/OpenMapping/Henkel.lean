/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.OpenMapping.Complete
public import Mathlib.Topology.Maps.Strict.Module
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Henkel's open mapping theorem

A surjective equivariant additive map out of a complete first-countable uniform additive group is
open, provided the scalars carry a zero sequence of units and the target is a `T₀` Baire space.
This file assembles that statement from the pieces built around it.

Each hypothesis pays for one step and no other.

* The zero sequence of units and the Baire property give
  `TauCeti.HasZeroSequenceOfUnits.closure_image_mem_nhds_zero`: the *closure* of the image of a
  neighbourhood of zero is a neighbourhood of zero. Supplying that closure step is the only use
  the Baire hypothesis is put to here; whether a weaker hypothesis would do is not addressed.
* Completeness, uniform continuity of addition, and countable generation of `𝓝 0` remove the
  closure in `TauCeti.isOpenMap_of_closure_image_mem_nhds` without any nonarchimedean
  assumption; this file feeds the Baire step into it.

## Main results

* `TauCeti.HasZeroSequenceOfUnits.isOpenMap`: Henkel's open mapping theorem for complete
  first-countable uniform additive groups.
* `TauCeti.HasZeroSequenceOfUnits.isQuotientMap`: the surjective map in `isOpenMap` induces the
  quotient topology on its target, so the target's topology is determined by the source's.
* `LinearMap.isStrictMap_of_isClosed_range_of_hasZeroSequenceOfUnits`: over a semiring with a zero
  sequence of units, closed-range semilinear maps from a complete first-countable uniform module
  into a completely pseudometrisable `T₀` module are strict, assuming continuity at zero for the
  map and for the scalar action on the source, and continuity of constant scalar actions on the
  target.

The other two implications of Wedhorn's Theorem 6.16, that an open linear map is surjective and that
a continuous one has a complete target, are in `TauCeti.Topology.Algebra.OpenMapping.Converse`.

Mathlib's `MonoidHom.isOpenMap_of_sigmaCompact` proves openness for a continuous surjection from
a σ-compact source onto a T2 Baire target group (locally compact groups being the standard
example of such a target). Neither theorem implies the other: both ask the target to be Baire,
but this one asks the *source* to be complete, first countable and uniform where that one
asks it to be σ-compact, and neither of those conditions implies the other.

## References

* L. Henkel, *An Open Mapping Theorem for rings which have a zero sequence of units*,
  [arXiv:1407.5647](https://arxiv.org/abs/1407.5647).
* T. Wedhorn, *Adic Spaces*, Theorem 6.16.
-/

public section

open Filter Topology

namespace TauCeti

variable {A M N : Type*} [MonoidWithZero A] [TopologicalSpace A] [HasZeroSequenceOfUnits A]
  [AddCommGroup M] [UniformSpace M] [IsUniformAddGroup M] [CompleteSpace M]
  [(𝓝 (0 : M)).IsCountablyGenerated] [MulActionWithZero A M]
  [AddGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] [T0Space N] [BaireSpace N]
  [MulAction A N] [ContinuousConstSMul A N]

/-- **Henkel's open mapping theorem.** A surjective `A`-equivariant additive map from a complete
first-countable uniform additive group to a `T₀` Baire space is open, when `A` has a zero sequence
of units.

Only continuity at zero is asked of `f`, and only continuity in the scalar at zero is asked of
the action, in the form `hc` that the Baire step already uses. -/
theorem HasZeroSequenceOfUnits.isOpenMap {F : Type*} [FunLike F M N] [MulActionHomClass F A M N]
    [AddMonoidHomClass F M N] (f : F) (hf : Function.Surjective f)
    (hfc : ContinuousAt (f : M → N) 0) (hc : ∀ x : M, ContinuousAt (fun a : A ↦ a • x) 0) :
    IsOpenMap (f : M → N) :=
  isOpenMap_of_closure_image_mem_nhds f hfc fun _ hU ↦
    HasZeroSequenceOfUnits.closure_image_mem_nhds_zero f hf hc hU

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

variable {R S E F : Type*} [Semiring R] [Semiring S] {σ : R →+* S} [RingHomSurjective σ]
  [TopologicalSpace R] [TauCeti.HasZeroSequenceOfUnits R]
  [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [Module R E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [IsCompletelyPseudoMetrizableSpace F] [T0Space F] [Module S F] [ContinuousConstSMul S F]

/-- A semilinear map with closed range is strict when the source scalar semiring has a zero
sequence of units, the source is complete, first countable and uniform, and the target is
completely pseudometrisable and `T₀`. Only continuity at zero is needed for the map and for scalar
multiplication.

The target's additive operations need only be continuous: no uniform structure on the target
or uniform continuity of its operations is assumed. -/
theorem isStrictMap_of_isClosed_range_of_hasZeroSequenceOfUnits (f : E →ₛₗ[σ] F)
    (hfc : ContinuousAt (f : E → F) 0)
    (hc : ∀ x : E, ContinuousAt (fun a : R ↦ a • x) 0)
    (hr : IsClosed (f.range : Set F)) : Topology.IsStrictMap (f : E → F) := by
  have hr' : IsClosed (f.toAddMonoidHom.range : Set F) := by
    simpa [AddMonoidHom.coe_range, LinearMap.coe_range] using hr
  have : IsCompletelyPseudoMetrizableSpace f.toAddMonoidHom.range :=
    hr'.isCompletelyPseudoMetrizableSpace
  let : SMul R f.toAddMonoidHom.range :=
    ⟨fun r y ↦ ⟨σ r • y.val, by
      obtain ⟨x, hx⟩ := y.property
      exact ⟨r • x, by rw [← hx]; exact f.map_smulₛₗ r x⟩⟩⟩
  let : DistribMulAction R f.toAddMonoidHom.range :=
    { one_smul := fun y ↦ Subtype.ext (by
        change σ 1 • y.val = y.val
        rw [map_one, one_smul])
      mul_smul := fun r₁ r₂ y ↦ Subtype.ext (by
        change σ (r₁ * r₂) • y.val = σ r₁ • (σ r₂ • y.val)
        rw [map_mul, mul_smul])
      smul_zero := fun r ↦ Subtype.ext (smul_zero (σ r))
      smul_add := fun r y₁ y₂ ↦ Subtype.ext (smul_add (σ r) y₁.val y₂.val) }
  have : ContinuousConstSMul R f.toAddMonoidHom.range :=
    ⟨fun r ↦ ((continuous_const_smul (σ r)).comp continuous_subtypeVal).subtype_mk _⟩
  let g : E →+[R] f.toAddMonoidHom.range :=
    { toFun := f.toAddMonoidHom.rangeRestrict
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y ↦ Subtype.ext (map_add f x y)
      map_smul' := fun r x ↦ Subtype.ext (f.map_smulₛₗ r x) }
  have hcont : Continuous g := (continuous_of_continuousAt_zero f hfc).subtype_mk _
  exact f.toAddMonoidHom.isStrictMap_iff_isOpenQuotientMap_rangeRestrict.mpr
    ⟨f.toAddMonoidHom.rangeRestrict_surjective, hcont,
      TauCeti.HasZeroSequenceOfUnits.isOpenMap g f.toAddMonoidHom.rangeRestrict_surjective
        hcont.continuousAt hc⟩

end LinearMap

end
