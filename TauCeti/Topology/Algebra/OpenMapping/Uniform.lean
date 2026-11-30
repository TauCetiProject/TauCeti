/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.OpenMapping.Henkel
public import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Sequences
import TauCeti.Topology.Algebra.Group.FirstCountable

/-!
# Continuous linear map open mapping and closed graph theorems

This module packages `TauCeti.HasZeroSequenceOfUnits.isOpenMap` from
`TauCeti/Topology/Algebra/OpenMapping/Henkel.lean` for `ContinuousLinearMap`, `LinearEquiv`,
`ContinuousLinearEquiv`, and the closed graph theorem over any topological semiring with a zero
sequence of units.

In particular, these results apply over every nontrivially normed field such as `ℝ` or `ℂ` via
`TauCeti.NormedRing.IsTate.hasZeroSequenceOfUnits` in
`TauCeti.Analysis.Normed.Ring.PseudoUniformizer`, as well as over Tate rings via
`TauCeti.Huber.IsTateRing.hasZeroSequenceOfUnits`. When the target is also complete, `T₀`, and has
a countably generated uniformity—that is, an F-space over `ℝ` or `ℂ`—Mathlib's
`IsCompletelyPseudoMetrizableSpace.of_completeSpace_pseudometrizable` and
`BaireSpace.of_completelyPseudoMetrizable` supply `BaireSpace` automatically.

## Main results

* `ContinuousLinearMap.isOpenMap_of_surjective`, `ContinuousLinearMap.isQuotientMap_of_surjective`,
  and `ContinuousLinearMap.isOpenQuotientMap_of_surjective`: the open mapping theorem for
  continuous semilinear maps.
* `LinearEquiv.continuous_symm_of_isUniformAddGroup`,
  `LinearEquiv.toContinuousLinearEquivOfContinuousOfIsUniformAddGroup`,
  `ContinuousLinearEquiv.ofBijectiveOfIsUniformAddGroup`,
  `ContinuousLinearMap.equivRangeOfIsUniformAddGroup`, and
  `ContinuousLinearMap.isUnit_iff_bijective_of_isUniformAddGroup`: inverse continuity and
  range equivalence.
* `LinearMap.continuous_of_isClosed_graph_of_isUniformAddGroup`,
  `LinearMap.continuous_of_seq_closed_graph_of_isUniformAddGroup`,
  `ContinuousLinearMap.ofIsClosedGraphOfIsUniformAddGroup`, and
  `ContinuousLinearMap.ofSeqClosedGraphOfIsUniformAddGroup`: the closed graph and sequential
  closed graph theorems.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill (1991), Theorems 2.11 and 2.15.
* L. Henkel, *An Open Mapping Theorem for rings which have a zero sequence of units*,
  [arXiv:1407.5647](https://arxiv.org/abs/1407.5647).
* `Mathlib/Analysis/Normed/Operator/Banach.lean` (`LinearEquiv.continuous_symm`,
  `LinearEquiv.toContinuousLinearEquivOfContinuous`, `ContinuousLinearEquiv.ofBijective`,
  `ContinuousLinearMap.equivRange`, `ContinuousLinearMap.isUnit_iff_bijective`,
  `LinearMap.continuous_of_isClosed_graph`, `LinearMap.continuous_of_seq_closed_graph`,
  `ContinuousLinearMap.ofIsClosedGraph`, `ContinuousLinearMap.ofSeqClosedGraph`).
* `TauCeti/Topology/Algebra/OpenMapping/Complete.lean` and
  `TauCeti/Topology/Algebra/OpenMapping/Henkel.lean`.
-/

public section

open Filter Function Topology
open scoped Uniformity

section OpenMapping

variable {R S E F : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
  [TopologicalSpace R] [TauCeti.HasZeroSequenceOfUnits R]
  [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [Module R E] [ContinuousSMul R E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [T0Space F] [BaireSpace F]
  [Module S F] [ContinuousConstSMul S F]

namespace ContinuousLinearMap

/-- **Open mapping theorem for F-spaces and complete uniform modules.** A continuous surjective
semilinear map from a complete first-countable uniform additive group with continuous scalar
multiplication onto a `T₀` Baire topological module over a semiring with a zero sequence of units
is open ([Rudin, *Functional Analysis*][rudin1991], Theorem 2.11).

When the target is a complete `T₀` uniform additive group with countably generated uniformity,
`BaireSpace` is inferred automatically; for nontrivially normed fields (such as `ℝ` or `ℂ`),
`TauCeti.NormedRing.IsTate.hasZeroSequenceOfUnits` supplies `TauCeti.HasZeroSequenceOfUnits`. -/
theorem isOpenMap_of_surjective (f : E →SL[σ] F) (hf : Surjective f) : IsOpenMap f := by
  let : Module R F := Module.compHom F σ
  have : ContinuousConstSMul R F := ⟨fun a ↦ continuous_const_smul (σ a)⟩
  let g : E →+[R] F :=
    { toFun := f
      map_zero' := map_zero f
      map_add' := map_add f
      map_smul' := fun r x ↦ f.map_smulₛₗ r x }
  exact TauCeti.HasZeroSequenceOfUnits.isOpenMap g hf f.continuous.continuousAt
    fun _ ↦ (continuous_id.smul continuous_const).continuousAt

/-- A continuous surjective semilinear map from a complete first-countable uniform module onto a
`T₀` Baire topological module over a semiring with a zero sequence of units is a quotient map. -/
theorem isQuotientMap_of_surjective (f : E →SL[σ] F) (hf : Surjective f) : IsQuotientMap f :=
  (f.isOpenMap_of_surjective hf).isQuotientMap f.continuous hf

/-- A continuous surjective semilinear map from a complete first-countable uniform module onto a
`T₀` Baire topological module over a semiring with a zero sequence of units is an open quotient
map. -/
theorem isOpenQuotientMap_of_surjective (f : E →SL[σ] F) (hf : Surjective f) :
    IsOpenQuotientMap f :=
  ⟨hf, f.continuous, f.isOpenMap_of_surjective hf⟩

end ContinuousLinearMap

namespace LinearEquiv

variable {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- **Inverse continuity theorem for F-spaces and complete uniform modules.** A continuous
semilinear equivalence from a complete first-countable uniform module onto a `T₀` Baire topological
module over a semiring with a zero sequence of units has a continuous inverse. -/
@[continuity]
theorem continuous_symm_of_isUniformAddGroup (e : E ≃ₛₗ[σ] F) (he : Continuous e) :
    Continuous e.symm :=
  continuous_def.mpr fun s hs ↦
    e.toEquiv.image_eq_preimage_symm s ▸
      ContinuousLinearMap.isOpenMap_of_surjective ⟨e.toLinearMap, he⟩ e.surjective s hs

/-- Promote a continuous semilinear equivalence `e : E ≃ₛₗ[σ] F` from a complete first-countable
uniform module onto a `T₀` Baire topological module to a bundled `ContinuousLinearEquiv`. -/
def toContinuousLinearEquivOfContinuousOfIsUniformAddGroup (e : E ≃ₛₗ[σ] F) (he : Continuous e) :
    E ≃SL[σ] F where
  toLinearEquiv := e
  continuous_toFun := he
  continuous_invFun := e.continuous_symm_of_isUniformAddGroup he

@[simp]
theorem toLinearEquiv_toContinuousLinearEquivOfContinuousOfIsUniformAddGroup (e : E ≃ₛₗ[σ] F)
    (he : Continuous e) :
    (e.toContinuousLinearEquivOfContinuousOfIsUniformAddGroup he).toLinearEquiv = e :=
  (rfl)

@[simp]
theorem coeFn_toContinuousLinearEquivOfContinuousOfIsUniformAddGroup (e : E ≃ₛₗ[σ] F)
    (he : Continuous e) :
    ⇑(e.toContinuousLinearEquivOfContinuousOfIsUniformAddGroup he) = e :=
  (rfl)

@[simp]
theorem coeFn_toContinuousLinearEquivOfContinuousOfIsUniformAddGroup_symm (e : E ≃ₛₗ[σ] F)
    (he : Continuous e) :
    ⇑(e.toContinuousLinearEquivOfContinuousOfIsUniformAddGroup he).symm = e.symm :=
  (rfl)

end LinearEquiv

namespace ContinuousLinearEquiv

variable {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- A bijective continuous semilinear map from a complete first-countable uniform module onto a
`T₀` Baire topological module over a semiring with a zero sequence of units is a continuous
semilinear equivalence. -/
noncomputable def ofBijectiveOfIsUniformAddGroup (f : E →SL[σ] F) (hf : Bijective f) :
    E ≃SL[σ] F :=
  (LinearEquiv.ofBijective f.toLinearMap hf).toContinuousLinearEquivOfContinuousOfIsUniformAddGroup
    f.continuous

@[simp]
theorem coeFn_ofBijectiveOfIsUniformAddGroup (f : E →SL[σ] F) (hf : Bijective f) :
    ⇑(ofBijectiveOfIsUniformAddGroup f hf) = f :=
  (rfl)

@[simp]
theorem coe_ofBijectiveOfIsUniformAddGroup (f : E →SL[σ] F) (hf : Bijective f) :
    (ofBijectiveOfIsUniformAddGroup f hf : E →SL[σ] F) = f := by
  ext
  rfl

@[simp]
theorem ofBijectiveOfIsUniformAddGroup_symm_apply_apply (f : E →SL[σ] F) (hf : Bijective f)
    (x : E) :
    (ofBijectiveOfIsUniformAddGroup f hf).symm (f x) = x :=
  (ofBijectiveOfIsUniformAddGroup f hf).symm_apply_apply x

@[simp]
theorem ofBijectiveOfIsUniformAddGroup_apply_symm_apply (f : E →SL[σ] F) (hf : Bijective f)
    (y : F) :
    f ((ofBijectiveOfIsUniformAddGroup f hf).symm y) = y :=
  (ofBijectiveOfIsUniformAddGroup f hf).apply_symm_apply y

end ContinuousLinearEquiv

end OpenMapping

namespace ContinuousLinearMap

open TopologicalSpace

variable {R E : Type*} [Semiring R] [TopologicalSpace R] [TauCeti.HasZeroSequenceOfUnits R]
  [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [Module R E] [ContinuousSMul R E]

section EquivRange

variable {S F : Type*} [Semiring S] {σ : R →+* S} {σ' : S →+* R}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [IsCompletelyPseudoMetrizableSpace F] [T0Space F] [Module S F] [ContinuousConstSMul S F]

/-- An injective continuous semilinear map with closed range from a complete first-countable
uniform module into a completely pseudometrisable `T₀` topological module over a semiring with a
zero sequence of units induces a continuous semilinear equivalence onto its range. -/
noncomputable def equivRangeOfIsUniformAddGroup
    (f : E →SL[σ] F) (hinj : Injective f) (hclo : IsClosed (Set.range f)) :
    E ≃SL[σ] f.range := by
  have hclo' : IsClosed (f.range : Set F) := by rwa [LinearMap.coe_range]
  have : IsCompletelyPseudoMetrizableSpace f.range := hclo'.isCompletelyPseudoMetrizableSpace
  have hneg : ∀ y ∈ f.range, -y ∈ f.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, map_neg f x⟩
  let neg : f.range → f.range := fun y ↦ ⟨-y.val, hneg y.val y.property⟩
  letI : AddCommGroup f.range :=
    { Submodule.addCommMonoid f.range with
      neg := neg
      neg_add_cancel := fun y ↦ Subtype.ext (_root_.neg_add_cancel y.val)
      zsmul := @zsmulRec f.range ⟨0⟩ ⟨(· + ·)⟩ ⟨neg⟩ nsmulRec
      zsmul_zero' := fun _ ↦ rfl
      zsmul_succ' := fun _ _ ↦ rfl
      zsmul_neg' := fun _ _ ↦ rfl }
  letI : IsTopologicalAddGroup f.range :=
    IsInducing.subtypeVal.isTopologicalAddGroup (AddMonoidHom.mk' Subtype.val fun _ _ ↦ rfl)
  exact ContinuousLinearEquiv.ofBijectiveOfIsUniformAddGroup f.rangeRestrict
    ⟨fun x y hxy ↦ hinj (congrArg Subtype.val hxy), f.toLinearMap.surjective_rangeRestrict⟩

@[simp]
theorem coeFn_equivRangeOfIsUniformAddGroup
    (f : E →SL[σ] F) (hinj : Injective f) (hclo : IsClosed (Set.range f)) :
    ⇑(f.equivRangeOfIsUniformAddGroup hinj hclo) = f.rangeRestrict :=
  (rfl)

@[simp]
theorem coe_equivRangeOfIsUniformAddGroup
    (f : E →SL[σ] F) (hinj : Injective f) (hclo : IsClosed (Set.range f)) :
    (f.equivRangeOfIsUniformAddGroup hinj hclo : E →SL[σ] f.range) = f.rangeRestrict := by
  ext
  rfl

@[simp]
theorem equivRangeOfIsUniformAddGroup_symm_apply_apply
    (f : E →SL[σ] F) (hinj : Injective f) (hclo : IsClosed (Set.range f)) (x : E) :
    (f.equivRangeOfIsUniformAddGroup hinj hclo).symm ⟨f x, f.mem_range_self x⟩ = x :=
  (f.equivRangeOfIsUniformAddGroup hinj hclo).symm_apply_apply x

end EquivRange

/-- A continuous linear endomorphism of a complete first-countable `T₀` uniform module over a
semiring with a zero sequence of units is a unit if and only if it is bijective. -/
theorem isUnit_iff_bijective_of_isUniformAddGroup [T0Space E] (f : E →L[R] E) :
    IsUnit f ↔ Bijective f := by
  have : (𝓤 E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (ContinuousLinearEquiv.ofUnit u).bijective,
    fun hf ↦ ⟨(ContinuousLinearEquiv.ofBijectiveOfIsUniformAddGroup f hf).toUnit,
      ContinuousLinearEquiv.coe_ofBijectiveOfIsUniformAddGroup f hf⟩⟩

end ContinuousLinearMap

section ClosedGraph

variable {R E F : Type*} [Semiring R] [TopologicalSpace R] [TauCeti.HasZeroSequenceOfUnits R]
  [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [Module R E] [ContinuousSMul R E]
  [AddCommGroup F] [UniformSpace F] [IsUniformAddGroup F] [CompleteSpace F]
  [(𝓝 (0 : F)).IsCountablyGenerated] [Module R F] [ContinuousSMul R F]

namespace LinearMap

private theorem continuous_of_isClosed_graph_of_t0 [T0Space E] (f : E →ₗ[R] F)
    (hg : IsClosed (f.graph : Set (E × F))) : Continuous f := by
  have : CompleteSpace f.graph := hg.completeSpace_coe
  have hneg : ∀ p ∈ f.graph, -p ∈ f.graph := by
    intro p hp
    simp only [LinearMap.mem_graph_iff, Prod.fst_neg, Prod.snd_neg, map_neg] at hp ⊢
    exact congrArg Neg.neg hp
  let neg : f.graph → f.graph := fun p ↦ ⟨-p.val, hneg p.val p.property⟩
  let : AddCommGroup f.graph :=
    { Submodule.addCommMonoid f.graph with
      neg := neg
      neg_add_cancel := fun p ↦ Subtype.ext (_root_.neg_add_cancel p.val)
      zsmul := @zsmulRec f.graph ⟨0⟩ ⟨(· + ·)⟩ ⟨neg⟩ nsmulRec
      zsmul_zero' := fun _ ↦ rfl
      zsmul_succ' := fun _ _ ↦ rfl
      zsmul_neg' := fun _ _ ↦ rfl }
  let : IsUniformAddGroup f.graph :=
    (⟨rfl⟩ : IsUniformInducing (Subtype.val : f.graph → E × F)).isUniformAddGroup
      (AddMonoidHom.mk' Subtype.val fun _ _ ↦ rfl)
  have : FirstCountableTopology f.graph :=
    Topology.IsEmbedding.subtypeVal.firstCountableTopology
  have : (𝓤 E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let φ₀ : E →ₗ[R] E × F := LinearMap.id.prod f
  have hleft : LeftInverse Prod.fst φ₀ := fun _ ↦ rfl
  let φ : E ≃ₗ[R] f.graph :=
    (LinearEquiv.ofLeftInverse hleft).trans (LinearEquiv.ofEq _ _ f.graph_eq_range_prod.symm)
  have hφ : Continuous φ :=
    φ.symm.continuous_symm_of_isUniformAddGroup continuous_subtypeVal.fst
  exact (continuous_subtypeVal.comp hφ).snd

-- Adapted from `LinearMap.continuous_of_isClosed_graph` in
-- `Mathlib/Analysis/Normed/Operator/Banach.lean`.
/-- **Closed graph theorem for F-spaces and complete uniform modules.** A linear map between
complete first-countable uniform modules over a semiring with a zero sequence of units whose graph
is closed is continuous ([Rudin, *Functional Analysis*][rudin1991], Theorem 2.15).

For nontrivially normed fields (such as `ℝ` or `ℂ`),
`TauCeti.NormedRing.IsTate.hasZeroSequenceOfUnits` supplies `TauCeti.HasZeroSequenceOfUnits`. -/
@[continuity]
theorem continuous_of_isClosed_graph_of_isUniformAddGroup (f : E →ₗ[R] F)
    (hg : IsClosed (f.graph : Set (E × F))) : Continuous f := by
  have hsep : ∀ x x' : E, Inseparable x x' → f x = f x' := by
    intro x x' hxx'
    have hmem : (x, f x') ∈ (f.graph : Set (E × F)) :=
      ((hxx'.prod .rfl).mem_closed_iff hg).mpr rfl
    exact hmem.symm
  let f' : SeparationQuotient E →ₗ[R] F :=
    { toFun := SeparationQuotient.lift f hsep
      map_add' := Quotient.ind₂ (map_add f)
      map_smul' := fun r ↦ Quotient.ind (map_smul f r) }
  have hg' : IsClosed (f'.graph : Set (SeparationQuotient E × F)) := by
    rw [← (SeparationQuotient.isOpenQuotientMap_mk.prodMap
      IsOpenQuotientMap.id).isQuotientMap.isClosed_preimage]
    convert hg using 1
    ext ⟨x, y⟩
    rfl
  have : (𝓝 (0 : SeparationQuotient E)).IsCountablyGenerated := by
    rw [← SeparationQuotient.mk_zero, ← SeparationQuotient.map_mk_nhds]
    infer_instance
  exact (f'.continuous_of_isClosed_graph_of_t0 hg').comp SeparationQuotient.continuous_mk

-- Adapted from `LinearMap.continuous_of_seq_closed_graph` in
-- `Mathlib/Analysis/Normed/Operator/Banach.lean`.
/-- **Sequential closed graph theorem for F-spaces and complete uniform modules.** A linear map
between complete first-countable uniform modules over a semiring with a zero sequence of units
whose graph is sequentially closed is continuous. -/
@[continuity]
theorem continuous_of_seq_closed_graph_of_isUniformAddGroup (f : E →ₗ[R] F)
    (hg : ∀ (u : ℕ → E) (x : E) (y : F),
      Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 y) → y = f x) :
    Continuous f := by
  refine f.continuous_of_isClosed_graph_of_isUniformAddGroup (IsSeqClosed.isClosed ?_)
  rintro φ ⟨x, y⟩ hφg hφ
  refine hg (Prod.fst ∘ φ) x y ((continuous_fst.tendsto _).comp hφ) ?_
  have hcomp : f ∘ Prod.fst ∘ φ = Prod.snd ∘ φ := by
    ext n
    exact (hφg n).symm
  rw [hcomp]
  exact (continuous_snd.tendsto _).comp hφ

end LinearMap

namespace ContinuousLinearMap

/-- Construct a bundled continuous linear map from a linear map with closed graph between
complete first-countable uniform modules over a semiring with a zero sequence of units. -/
def ofIsClosedGraphOfIsUniformAddGroup {f : E →ₗ[R] F}
    (hg : IsClosed (f.graph : Set (E × F))) : E →L[R] F where
  toLinearMap := f
  cont := f.continuous_of_isClosed_graph_of_isUniformAddGroup hg

@[simp]
theorem coeFn_ofIsClosedGraphOfIsUniformAddGroup {f : E →ₗ[R] F}
    (hg : IsClosed (f.graph : Set (E × F))) :
    ⇑(ofIsClosedGraphOfIsUniformAddGroup hg) = f :=
  (rfl)

@[simp]
theorem coe_ofIsClosedGraphOfIsUniformAddGroup {f : E →ₗ[R] F}
    (hg : IsClosed (f.graph : Set (E × F))) :
    (ofIsClosedGraphOfIsUniformAddGroup hg : E →ₗ[R] F) = f :=
  (rfl)

/-- Construct a bundled continuous linear map from a linear map with sequentially closed graph
between complete first-countable uniform modules over a semiring with a zero sequence of units. -/
def ofSeqClosedGraphOfIsUniformAddGroup
    {f : E →ₗ[R] F} (hg : ∀ (u : ℕ → E) (x : E) (y : F),
      Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 y) → y = f x) : E →L[R] F where
  toLinearMap := f
  cont := f.continuous_of_seq_closed_graph_of_isUniformAddGroup hg

@[simp]
theorem coeFn_ofSeqClosedGraphOfIsUniformAddGroup {f : E →ₗ[R] F}
    (hg : ∀ (u : ℕ → E) (x : E) (y : F),
      Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 y) → y = f x) :
    ⇑(ofSeqClosedGraphOfIsUniformAddGroup hg) = f :=
  (rfl)

@[simp]
theorem coe_ofSeqClosedGraphOfIsUniformAddGroup {f : E →ₗ[R] F}
    (hg : ∀ (u : ℕ → E) (x : E) (y : F),
      Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 y) → y = f x) :
    (ofSeqClosedGraphOfIsUniformAddGroup hg : E →ₗ[R] F) = f :=
  (rfl)

end ContinuousLinearMap

end ClosedGraph

end
