/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.OpenMapping.Henkel
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Sequences
import TauCeti.Topology.Algebra.Group.FirstCountable
import TauCeti.Topology.Algebra.Group.Baire
import TauCeti.Topology.Algebra.IsUniformGroup.Submodule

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
The range equivalence and the closed graph theorem ask for a ring rather than a semiring, so that
the range and the graph are additive groups.

The open mapping theorem is Henkel's theorem `TauCeti.HasZeroSequenceOfUnits.isOpenMap`, whose
target is only required to be a Baire space. A complete uniform additive group with countably
generated neighbourhoods of zero is completely pseudometrizable and hence a Baire space
(`TauCeti.baireSpace_of_complete_isUniformAddGroup`), so for F-spaces that hypothesis is automatic.
Mathlib's own theorems do not cover F-spaces: `ContinuousLinearMap.isOpenMap` is for Banach spaces,
and `MonoidHom.isOpenMap_of_sigmaCompact` needs a σ-compact source, which an infinite-dimensional
F-space is not. The closed graph theorem follows by applying the bounded inverse theorem to the
first projection of the graph, which is itself an F-space. The bounded-inverse, range-equivalence,
unit and closed-graph packaging follows Mathlib's Banach-space versions
`LinearEquiv.continuous_symm`, `LinearEquiv.toContinuousLinearEquivOfContinuous`,
`ContinuousLinearEquiv.ofBijective`, `ContinuousLinearMap.equivRange`,
`ContinuousLinearMap.isUnit_iff_bijective`, `LinearMap.continuous_of_isClosed_graph`,
`LinearMap.continuous_of_seq_closed_graph`, `ContinuousLinearMap.ofIsClosedGraph` and
`ContinuousLinearMap.ofSeqClosedGraph` in `Mathlib/Analysis/Normed/Operator/Banach.lean`.

The hypothesis that the target is `T₀` cannot be dropped: the identity from `ℝ` to `ℝ` with the
indiscrete topology is a continuous linear surjection between complete pseudometrizable spaces, and
the image of `(0, 1)` is not open.

## Main results

* `ContinuousLinearMap.isOpenMap_of_hasZeroSequenceOfUnits`: the open mapping theorem.
* `ContinuousLinearMap.isQuotientMap_of_hasZeroSequenceOfUnits`: its quotient-map form.
* `LinearEquiv.continuous_symm_of_hasZeroSequenceOfUnits`,
  `LinearEquiv.toContinuousLinearEquivOfContinuousOfHasZeroSequenceOfUnits` and
  `ContinuousLinearEquiv.ofBijectiveOfHasZeroSequenceOfUnits`: the bounded inverse theorem.
* `ContinuousLinearMap.equivRangeOfHasZeroSequenceOfUnits`: an injective continuous linear map with
  closed range is a continuous linear equivalence onto its range.
* `ContinuousLinearMap.isUnit_iff_bijective_of_hasZeroSequenceOfUnits`: a continuous linear
  endomorphism is a unit if and only if it is bijective.
* `LinearMap.continuous_of_isClosed_graph_of_hasZeroSequenceOfUnits` and
  `LinearMap.continuous_of_seq_closed_graph_of_hasZeroSequenceOfUnits`: the closed graph theorem,
  bundled as `ContinuousLinearMap.ofIsClosedGraphOfHasZeroSequenceOfUnits` and
  `ContinuousLinearMap.ofSeqClosedGraphOfHasZeroSequenceOfUnits`.
* `LinearMap.continuous_of_injective_comp_eq_of_hasZeroSequenceOfUnits`: a linear map is continuous
  as soon as its composite with an injective continuous map into a Hausdorff space is.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, Theorems 2.11, 2.12 and 2.15.
* L. Henkel, *An Open Mapping Theorem for rings which have a zero sequence of units*,
  [arXiv:1407.5647](https://arxiv.org/abs/1407.5647).
-/

public section

open Filter Function Topology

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

/-- **Bounded inverse theorem for F-spaces.** If a linear equivalence between complete uniform
additive groups with countably generated neighbourhoods of zero, with a `T₀` target, is continuous,
then its inverse is continuous, when the scalar semiring has a sequence of units tending to zero.
See Rudin, *Functional Analysis*, Corollary 2.12. -/
theorem LinearEquiv.continuous_symm_of_hasZeroSequenceOfUnits (e : E ≃ₗ[R] F)
    (he : Continuous e) : Continuous e.symm := by
  have hopen : IsOpenMap e :=
    ContinuousLinearMap.isOpenMap_of_hasZeroSequenceOfUnits ⟨e.toLinearMap, he⟩ e.surjective
  exact (e.toEquiv.toHomeomorphOfContinuousOpen he hopen).symm.continuous

namespace LinearEquiv

/-- **Bounded inverse theorem for F-spaces**, bundled: a continuous linear equivalence between
complete uniform additive groups with countably generated neighbourhoods of zero, with a `T₀`
target, promoted to a `ContinuousLinearEquiv`, when the scalar semiring has a sequence of units
tending to zero. -/
def toContinuousLinearEquivOfContinuousOfHasZeroSequenceOfUnits (e : E ≃ₗ[R] F)
    (he : Continuous e) : E ≃L[R] F where
  toLinearEquiv := e
  continuous_toFun := he
  continuous_invFun := e.continuous_symm_of_hasZeroSequenceOfUnits he

@[simp]
theorem toLinearEquiv_toContinuousLinearEquivOfContinuousOfHasZeroSequenceOfUnits
    (e : E ≃ₗ[R] F) (he : Continuous e) :
    (e.toContinuousLinearEquivOfContinuousOfHasZeroSequenceOfUnits he).toLinearEquiv = e :=
  (rfl)

@[simp]
theorem coeFn_toContinuousLinearEquivOfContinuousOfHasZeroSequenceOfUnits (e : E ≃ₗ[R] F)
    (he : Continuous e) : ⇑(e.toContinuousLinearEquivOfContinuousOfHasZeroSequenceOfUnits he) = e :=
  (rfl)

@[simp]
theorem coeFn_toContinuousLinearEquivOfContinuousOfHasZeroSequenceOfUnits_symm (e : E ≃ₗ[R] F)
    (he : Continuous e) :
    ⇑(e.toContinuousLinearEquivOfContinuousOfHasZeroSequenceOfUnits he).symm = e.symm :=
  (rfl)

@[simp]
theorem toContinuousLinearEquivOfContinuousOfHasZeroSequenceOfUnits_apply (e : E ≃ₗ[R] F)
    (he : Continuous e) (x : E) :
    e.toContinuousLinearEquivOfContinuousOfHasZeroSequenceOfUnits he x = e x :=
  (rfl)

@[simp]
theorem toContinuousLinearEquivOfContinuousOfHasZeroSequenceOfUnits_symm_apply (e : E ≃ₗ[R] F)
    (he : Continuous e) (y : F) :
    (e.toContinuousLinearEquivOfContinuousOfHasZeroSequenceOfUnits he).symm y = e.symm y :=
  (rfl)

end LinearEquiv

namespace ContinuousLinearEquiv

/-- **Bounded inverse theorem for F-spaces**, bundled: a bijective continuous linear map between
complete uniform additive groups with countably generated neighbourhoods of zero, with a `T₀`
target, is a continuous linear equivalence, when the scalar semiring has a sequence of units
tending to zero. -/
noncomputable def ofBijectiveOfHasZeroSequenceOfUnits (f : E →L[R] F) (hf : Bijective f) :
    E ≃L[R] F :=
  LinearEquiv.toContinuousLinearEquivOfContinuousOfHasZeroSequenceOfUnits
    (LinearEquiv.ofBijective f.toLinearMap hf) f.continuous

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

namespace ContinuousLinearMap

/-- A continuous linear endomorphism of a complete uniform additive group with countably generated
neighbourhoods of zero and a `T₀` topology is a unit if and only if it is bijective, when the scalar
semiring has a sequence of units tending to zero. -/
theorem isUnit_iff_bijective_of_hasZeroSequenceOfUnits [T0Space E] (f : E →L[R] E) :
    IsUnit f ↔ Bijective f :=
  ⟨fun ⟨u, hu⟩ ↦ hu ▸ (ContinuousLinearEquiv.ofUnit u).bijective,
    fun hf ↦ ⟨(ContinuousLinearEquiv.ofBijectiveOfHasZeroSequenceOfUnits f hf).toUnit,
      ContinuousLinearEquiv.coe_ofBijectiveOfHasZeroSequenceOfUnits f hf⟩⟩

end ContinuousLinearMap

end OpenMapping

section RangeEquiv

variable {R E F : Type*} [Ring R] [TopologicalSpace R] [TauCeti.HasZeroSequenceOfUnits R]
  [AddCommGroup E] [Module R E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [ContinuousSMul R E]
  [AddCommGroup F] [Module R F] [UniformSpace F] [IsUniformAddGroup F] [CompleteSpace F]
  [(𝓝 (0 : F)).IsCountablyGenerated] [T0Space F] [ContinuousConstSMul R F]

namespace ContinuousLinearMap

/-- An injective continuous linear map with closed range between complete uniform additive groups
with countably generated neighbourhoods of zero, with a `T₀` target, induces a continuous linear
equivalence onto its range, when the scalar ring has a sequence of units tending to zero. -/
noncomputable def equivRangeOfHasZeroSequenceOfUnits (f : E →L[R] F)
    (hinj : Injective f) (hclosed : IsClosed (Set.range f)) : E ≃L[R] f.range :=
  -- The closed range is again complete, a uniform additive group and first countable at zero.
  have : CompleteSpace f.range := by
    have hclosed' : IsClosed (f.range : Set F) := by rwa [LinearMap.coe_range]
    exact hclosed'.completeSpace_coe
  have : (𝓝 (0 : f.range)).IsCountablyGenerated := by
    rw [nhds_induced]
    exact Filter.comap.isCountablyGenerated _ _
  LinearEquiv.toContinuousLinearEquivOfContinuousOfHasZeroSequenceOfUnits
    (LinearEquiv.ofInjective f.toLinearMap hinj) f.rangeRestrict.continuous

@[simp]
theorem coeFn_equivRangeOfHasZeroSequenceOfUnits (f : E →L[R] F)
    (hinj : Injective f) (hclosed : IsClosed (Set.range f)) :
    ⇑(f.equivRangeOfHasZeroSequenceOfUnits hinj hclosed) = f.rangeRestrict :=
  (rfl)

@[simp]
theorem coe_equivRangeOfHasZeroSequenceOfUnits (f : E →L[R] F)
    (hinj : Injective f) (hclosed : IsClosed (Set.range f)) :
    (f.equivRangeOfHasZeroSequenceOfUnits hinj hclosed : E →L[R] f.range) = f.rangeRestrict :=
  (rfl)

@[simp]
theorem equivRangeOfHasZeroSequenceOfUnits_apply (f : E →L[R] F)
    (hinj : Injective f) (hclosed : IsClosed (Set.range f)) (x : E) :
    f.equivRangeOfHasZeroSequenceOfUnits hinj hclosed x = f.rangeRestrict x :=
  (rfl)

@[simp]
theorem equivRangeOfHasZeroSequenceOfUnits_symm_apply_apply (f : E →L[R] F)
    (hinj : Injective f) (hclosed : IsClosed (Set.range f)) (x : E) :
    (f.equivRangeOfHasZeroSequenceOfUnits hinj hclosed).symm ⟨f x, f.mem_range_self x⟩ = x :=
  (f.equivRangeOfHasZeroSequenceOfUnits hinj hclosed).symm_apply_apply x

end ContinuousLinearMap

end RangeEquiv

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
  -- The graph is a closed subspace of `E × F`, hence again complete and first countable, and
  -- `x ↦ (x, f x)` is a linear equivalence `φ` from `E` onto it whose inverse is the continuous
  -- first projection. The bounded inverse theorem makes `φ` continuous, and `f` is `φ` followed
  -- by `Prod.snd`.
  have : CompleteSpace f.graph := hg.completeSpace_coe
  have : (𝓝 (0 : f.graph)).IsCountablyGenerated := by
    rw [nhds_induced, ZeroMemClass.coe_zero, Prod.zero_eq_mk, nhds_prod_eq]
    infer_instance
  let φ : E ≃ₗ[R] f.graph :=
    (LinearEquiv.ofLeftInverse (fun _ ↦ rfl : LeftInverse Prod.fst (LinearMap.id.prod f))).trans
      (LinearEquiv.ofEq _ _ f.graph_eq_range_prod.symm)
  exact (continuous_subtypeVal.comp
    (φ.symm.continuous_symm_of_hasZeroSequenceOfUnits continuous_subtypeVal.fst)).snd

/-- **Sequential closed graph theorem for F-spaces.** A linear map between complete uniform
additive groups with countably generated neighbourhoods of zero, with a `T₀` source, whose graph
is sequentially closed is continuous, when the scalar ring has a sequence of units tending to
zero. -/
theorem LinearMap.continuous_of_seq_closed_graph_of_hasZeroSequenceOfUnits (f : E →ₗ[R] F)
    (hg : ∀ (u : ℕ → E) (x : E) (y : F),
      Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 y) → y = f x) :
    Continuous f := by
  refine f.continuous_of_isClosed_graph_of_hasZeroSequenceOfUnits (IsSeqClosed.isClosed ?_)
  rintro φ ⟨x, y⟩ hφg hφ
  refine hg (Prod.fst ∘ φ) x y ((continuous_fst.tendsto _).comp hφ) ?_
  have hcomp : f ∘ Prod.fst ∘ φ = Prod.snd ∘ φ := by
    ext n
    exact (hφg n).symm
  rw [hcomp]
  exact (continuous_snd.tendsto _).comp hφ

/-- **Continuity through an injective continuous map, for F-spaces.** Let `e` be a linear map
between complete uniform additive groups with countably generated neighbourhoods of zero, with a
`T₀` source, and let `f : E → X` and `g : F → X` be continuous maps into a Hausdorff space with `g`
injective and `g ∘ e = f`. Then `e` is continuous, when the scalar ring has a sequence of units
tending to zero: its graph is the closed set of pairs `(x, y)` with `g y = f x`. The version for
Banach spaces is `LinearMap.continuous_of_injective_comp_eq`. -/
theorem LinearMap.continuous_of_injective_comp_eq_of_hasZeroSequenceOfUnits {X : Type*}
    [TopologicalSpace X] [T2Space X] (e : E →ₗ[R] F) {f : E → X} {g : F → X} (hf : Continuous f)
    (hg : Continuous g) (hg_inj : Injective g) (h : ∀ x, g (e x) = f x) : Continuous e := by
  refine e.continuous_of_isClosed_graph_of_hasZeroSequenceOfUnits ?_
  have : (e.graph : Set (E × F)) = {q | g q.2 = f q.1} := by
    ext q
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_ofPred_eq, ← h q.1, hg_inj.eq_iff]
  rw [this]
  exact isClosed_eq (hg.comp continuous_snd) (hf.comp continuous_fst)

namespace ContinuousLinearMap

variable {f : E →ₗ[R] F}

/-- Construct a bundled continuous linear map from a linear map with closed graph between
complete uniform additive groups with countably generated neighbourhoods of zero. -/
def ofIsClosedGraphOfHasZeroSequenceOfUnits (hg : IsClosed (f.graph : Set (E × F))) :
    E →L[R] F where
  toLinearMap := f
  cont := f.continuous_of_isClosed_graph_of_hasZeroSequenceOfUnits hg

@[simp]
theorem coeFn_ofIsClosedGraphOfHasZeroSequenceOfUnits (hg : IsClosed (f.graph : Set (E × F))) :
    ⇑(ofIsClosedGraphOfHasZeroSequenceOfUnits hg) = f :=
  (rfl)

@[simp]
theorem coe_ofIsClosedGraphOfHasZeroSequenceOfUnits (hg : IsClosed (f.graph : Set (E × F))) :
    (ofIsClosedGraphOfHasZeroSequenceOfUnits hg : E →ₗ[R] F) = f :=
  (rfl)

@[simp]
theorem ofIsClosedGraphOfHasZeroSequenceOfUnits_apply (hg : IsClosed (f.graph : Set (E × F)))
    (x : E) : ofIsClosedGraphOfHasZeroSequenceOfUnits hg x = f x :=
  (rfl)

/-- Construct a bundled continuous linear map from a linear map with sequentially closed graph
between complete uniform additive groups with countably generated neighbourhoods of zero. -/
def ofSeqClosedGraphOfHasZeroSequenceOfUnits
    (hg : ∀ (u : ℕ → E) (x : E) (y : F),
      Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 y) → y = f x) :
    E →L[R] F where
  toLinearMap := f
  cont := f.continuous_of_seq_closed_graph_of_hasZeroSequenceOfUnits hg

@[simp]
theorem coeFn_ofSeqClosedGraphOfHasZeroSequenceOfUnits
    (hg : ∀ (u : ℕ → E) (x : E) (y : F),
      Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 y) → y = f x) :
    ⇑(ofSeqClosedGraphOfHasZeroSequenceOfUnits hg) = f :=
  (rfl)

@[simp]
theorem coe_ofSeqClosedGraphOfHasZeroSequenceOfUnits
    (hg : ∀ (u : ℕ → E) (x : E) (y : F),
      Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 y) → y = f x) :
    (ofSeqClosedGraphOfHasZeroSequenceOfUnits hg : E →ₗ[R] F) = f :=
  (rfl)

@[simp]
theorem ofSeqClosedGraphOfHasZeroSequenceOfUnits_apply
    (hg : ∀ (u : ℕ → E) (x : E) (y : F),
      Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 y) → y = f x) (x : E) :
    ofSeqClosedGraphOfHasZeroSequenceOfUnits hg x = f x :=
  (rfl)

end ContinuousLinearMap

end ClosedGraph
