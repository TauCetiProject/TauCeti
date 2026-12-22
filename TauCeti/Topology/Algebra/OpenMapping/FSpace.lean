/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.OpenMapping.Henkel
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import TauCeti.Topology.Algebra.Group.Baire

/-!
# The open mapping and closed graph theorems for F-spaces

An *F-space* over `ℝ` or `ℂ` is a Hausdorff topological vector space whose topology comes from a
complete translation-invariant metric (Rudin, *Functional Analysis*, §1.8). In Lean this is a
complete uniform additive group whose neighbourhood filter at zero is countably generated, with a
continuous scalar multiplication and a `T₀` (equivalently, for a topological group, Hausdorff)
topology. No local convexity is asked for: `ℓ^(1/2)` with the metric `∑ |xₙ - yₙ|^(1/2)` is an
F-space that is not a Fréchet space.

This file proves, for continuous linear maps between such spaces,

* the **open mapping theorem**: a continuous linear surjection is open, and a quotient map;
* the **bounded inverse theorem**: a continuous linear bijection is a continuous linear
  equivalence;
* the **closed graph theorem**: a linear map whose graph is closed is continuous.

The scalars need not be `ℝ` or `ℂ`. Everything holds over any topological semiring `R` with a
sequence of units tending to zero (`TauCeti.HasZeroSequenceOfUnits`), which every nontrivially
normed field has through the instances `TauCeti.NormedRing.IsTate.of_nontriviallyNormedField`
and `TauCeti.NormedRing.IsTate.hasZeroSequenceOfUnits` of
`TauCeti.Analysis.Normed.Ring.PseudoUniformizer`.
The closed graph theorem asks for a ring rather than a semiring, so that the graph is an additive
group.

The open mapping theorem is Henkel's theorem `TauCeti.HasZeroSequenceOfUnits.isOpenMap`, whose
target is only required to be a Baire space. A complete uniform additive group with countably
generated neighbourhoods of zero is completely pseudometrizable and hence a Baire space
(`TauCeti.baireSpace_of_complete_isUniformAddGroup`), so for F-spaces that hypothesis is automatic.
Mathlib's own theorems do not cover F-spaces: `ContinuousLinearMap.isOpenMap` is for Banach spaces,
and `MonoidHom.isOpenMap_of_sigmaCompact` needs a σ-compact source, which an infinite-dimensional
F-space is not. The closed graph theorem follows by applying the bounded inverse theorem to the
first projection of the graph, which is itself an F-space. The bounded-inverse and closed-graph
packaging follows Mathlib's Banach-space versions `LinearEquiv.continuous_symm`,
`ContinuousLinearEquiv.ofBijective` and `LinearMap.continuous_of_isClosed_graph` in
`Mathlib/Analysis/Normed/Operator/Banach.lean`.

The hypothesis that the target is `T₀` cannot be dropped: the identity from `ℝ` to `ℝ` with the
indiscrete topology is a continuous linear surjection between complete pseudometrizable spaces, and
the image of `(0, 1)` is not open.

## Main results

* `ContinuousLinearMap.isOpenMap_of_hasZeroSequenceOfUnits`: the open mapping theorem.
* `ContinuousLinearMap.isQuotientMap_of_hasZeroSequenceOfUnits`: its quotient-map form.
* `LinearEquiv.continuous_symm_of_hasZeroSequenceOfUnits` and
  `ContinuousLinearEquiv.ofBijectiveOfHasZeroSequenceOfUnits`: the bounded inverse theorem.
* `LinearMap.continuous_of_isClosed_graph_of_hasZeroSequenceOfUnits`: the closed graph theorem.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, Theorems 2.11, 2.12 and 2.15.
* L. Henkel, *An Open Mapping Theorem for rings which have a zero sequence of units*,
  [arXiv:1407.5647](https://arxiv.org/abs/1407.5647).
-/

public section

open Function Topology

section OpenMapping

variable {R E F : Type*} [Semiring R] [TopologicalSpace R] [TauCeti.HasZeroSequenceOfUnits R]
  [AddCommGroup E] [Module R E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [ContinuousSMul R E]
  [AddCommGroup F] [Module R F] [UniformSpace F] [IsUniformAddGroup F] [CompleteSpace F]
  [(𝓝 (0 : F)).IsCountablyGenerated] [T0Space F] [ContinuousConstSMul R F]

namespace ContinuousLinearMap

/-- **Open mapping theorem for F-spaces.** A continuous surjective linear map between complete
uniform additive groups with countably generated neighbourhoods of zero is open, when the target is
`T₀` and the scalar semiring has a sequence of units tending to zero. In particular a continuous
linear surjection between F-spaces over `ℝ` or `ℂ` (complete metrizable Hausdorff topological
vector spaces, not necessarily locally convex) is open.
See Rudin, *Functional Analysis*, Theorem 2.11. -/
theorem isOpenMap_of_hasZeroSequenceOfUnits (f : E →L[R] F) (hf : Surjective f) :
    IsOpenMap f := by
  have : BaireSpace F := TauCeti.baireSpace_of_complete_isUniformAddGroup
  exact TauCeti.HasZeroSequenceOfUnits.isOpenMap f hf f.continuous.continuousAt
    fun _ ↦ (continuous_id.smul continuous_const).continuousAt

/-- **Open mapping theorem for F-spaces, quotient form.** Under the hypotheses of
`ContinuousLinearMap.isOpenMap_of_hasZeroSequenceOfUnits`, a continuous surjective linear map is a
quotient map: the topology of the target is the one coinduced from the source. -/
theorem isQuotientMap_of_hasZeroSequenceOfUnits (f : E →L[R] F) (hf : Surjective f) :
    IsQuotientMap f :=
  (f.isOpenMap_of_hasZeroSequenceOfUnits hf).isQuotientMap f.continuous hf

end ContinuousLinearMap

/-- **Bounded inverse theorem for F-spaces.** The inverse of a continuous linear equivalence
between complete uniform additive groups with countably generated neighbourhoods of zero, with a
`T₀` target, is continuous, when the scalar semiring has a sequence of units tending to zero.
See Rudin, *Functional Analysis*, Corollary 2.12. -/
theorem LinearEquiv.continuous_symm_of_hasZeroSequenceOfUnits (e : E ≃ₗ[R] F)
    (he : Continuous e) : Continuous e.symm := by
  have hopen : IsOpenMap e :=
    ContinuousLinearMap.isOpenMap_of_hasZeroSequenceOfUnits ⟨e.toLinearMap, he⟩ e.surjective
  exact (e.toEquiv.toHomeomorphOfContinuousOpen he hopen).symm.continuous

namespace ContinuousLinearEquiv

/-- **Bounded inverse theorem for F-spaces**, bundled: a bijective continuous linear map between
complete uniform additive groups with countably generated neighbourhoods of zero, with a `T₀`
target, is a continuous linear equivalence, when the scalar semiring has a sequence of units
tending to zero. -/
noncomputable def ofBijectiveOfHasZeroSequenceOfUnits (f : E →L[R] F) (hf : Bijective f) :
    E ≃L[R] F where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  continuous_toFun := f.continuous
  continuous_invFun :=
    (LinearEquiv.ofBijective f.toLinearMap hf).continuous_symm_of_hasZeroSequenceOfUnits
      f.continuous

@[simp]
theorem coeFn_ofBijectiveOfHasZeroSequenceOfUnits (f : E →L[R] F) (hf : Bijective f) :
    ⇑(ofBijectiveOfHasZeroSequenceOfUnits f hf) = f :=
  (rfl)

@[simp]
theorem coe_ofBijectiveOfHasZeroSequenceOfUnits (f : E →L[R] F) (hf : Bijective f) :
    (ofBijectiveOfHasZeroSequenceOfUnits f hf : E →L[R] F) = f :=
  ContinuousLinearMap.ext fun _ ↦ rfl

@[simp]
theorem ofBijectiveOfHasZeroSequenceOfUnits_symm_apply_apply (f : E →L[R] F) (hf : Bijective f)
    (x : E) : (ofBijectiveOfHasZeroSequenceOfUnits f hf).symm (f x) = x :=
  (ofBijectiveOfHasZeroSequenceOfUnits f hf).symm_apply_apply x

@[simp]
theorem ofBijectiveOfHasZeroSequenceOfUnits_apply_symm_apply (f : E →L[R] F) (hf : Bijective f)
    (y : F) : f ((ofBijectiveOfHasZeroSequenceOfUnits f hf).symm y) = y :=
  (ofBijectiveOfHasZeroSequenceOfUnits f hf).apply_symm_apply y

end ContinuousLinearEquiv

end OpenMapping

section ClosedGraph

variable {R E F : Type*} [Ring R] [TopologicalSpace R] [TauCeti.HasZeroSequenceOfUnits R]
  [AddCommGroup E] [Module R E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [T0Space E] [ContinuousSMul R E]
  [AddCommGroup F] [Module R F] [UniformSpace F] [IsUniformAddGroup F] [CompleteSpace F]
  [(𝓝 (0 : F)).IsCountablyGenerated] [ContinuousSMul R F]

/-- **Closed graph theorem for F-spaces.** A linear map between complete uniform additive groups
with countably generated neighbourhoods of zero, with a `T₀` source, whose graph is closed is
continuous, when the scalar ring has a sequence of units tending to zero.
See Rudin, *Functional Analysis*, Theorem 2.15. -/
theorem LinearMap.continuous_of_isClosed_graph_of_hasZeroSequenceOfUnits (f : E →ₗ[R] F)
    (hg : IsClosed (f.graph : Set (E × F))) : Continuous f := by
  -- The graph is a closed subspace of `E × F`, hence again complete and first countable, and its
  -- first projection is a continuous linear bijection onto `E`. The bounded inverse theorem makes
  -- its inverse `x ↦ (x, f x)` continuous, and `f` is that inverse followed by `Prod.snd`.
  have : CompleteSpace f.graph := hg.completeSpace_coe
  have : IsUniformAddGroup f.graph :=
    isUniformEmbedding_subtypeVal.isUniformInducing.isUniformAddGroup f.graph.subtype
  have : (𝓝 (0 : f.graph)).IsCountablyGenerated := by
    rw [nhds_induced, ZeroMemClass.coe_zero, Prod.zero_eq_mk, nhds_prod_eq]
    infer_instance
  let π : f.graph →L[R] E := (ContinuousLinearMap.fst R E F).comp f.graph.subtypeL
  have hπ : Bijective π := by
    refine ⟨fun p q hpq ↦ Subtype.ext (Prod.ext hpq ?_), fun x ↦ ⟨⟨(x, f x), rfl⟩, rfl⟩⟩
    rw [(f.mem_graph_iff _).1 p.property, (f.mem_graph_iff _).1 q.property]
    exact congrArg f hpq
  let e := ContinuousLinearEquiv.ofBijectiveOfHasZeroSequenceOfUnits π hπ
  have hfe : (f : E → F) = fun x ↦ ((e.symm x : f.graph) : E × F).2 := by
    funext x
    rw [(f.mem_graph_iff _).1 (e.symm x).property]
    exact congrArg f (e.apply_symm_apply x).symm
  rw [hfe]
  exact (continuous_subtypeVal.comp e.symm.continuous).snd

end ClosedGraph
