/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.OpenMapping.Sequence
public import Mathlib.Topology.Maps.Strict.Module
public import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Sequences
import TauCeti.Topology.Algebra.Group.FirstCountable

/-!
# Open mapping and closed graph theorems for uniform additive groups and F-spaces

The Baire step of Henkel's open mapping theorem
(`TauCeti.HasZeroSequenceOfUnits.closure_image_mem_nhds_zero`) and the approximating-sequence
construction (`TauCeti.exists_seq_mem_and_sub_sum_mem`) already work without any nonarchimedean
assumption. Only the final closure-removal step in
`TauCeti/Topology/Algebra/OpenMapping/Complete.lean` assumed `NonarchimedeanAddGroup`, using a
decreasing basis of open subgroups to sum the error sequence.

For an arbitrary complete first-countable uniform additive group `M`, Mathlib's
`IsTopologicalAddGroup.exists_antitone_basis_nhds_zero` replaces the basis of open subgroups by a
decreasing basis `V : ℕ → Set M` of neighbourhoods of zero satisfying `V (n + 1) + V (n + 1) ⊆ V n`.
Down such a basis, the partial sums of the approximating sequence form a Cauchy sequence whose
limit lies in `closure (V 0 + V 0)`. Since `M` is complete, the partial sums converge, and
regularity of the target identifies the image of the limit with the approximated point. No local
convexity and no nonarchimedean assumption enter anywhere in this argument.

Combining this closure-removal step with
`TauCeti.HasZeroSequenceOfUnits.closure_image_mem_nhds_zero` yields the open mapping theorem over
any ring with a zero sequence of units—in particular over every nontrivially normed field such as
`ℝ` or `ℂ` via `TauCeti.NormedRing.IsTate.hasZeroSequenceOfUnits` in
`TauCeti.Analysis.Normed.Ring.PseudoUniformizer`, as well as over Tate rings via
`TauCeti.Huber.IsTateRing.hasZeroSequenceOfUnits`. When the target is also complete, Hausdorff
(or `T₀`), and has a countably generated uniformity—that is, an F-space over `ℝ` or `ℂ`—Mathlib's
`IsCompletelyPseudoMetrizableSpace.of_completeSpace_pseudometrizable` and
`BaireSpace.of_completelyPseudoMetrizable` supply `BaireSpace` automatically. From the open
mapping theorem follow the bounded inverse theorem and the closed graph theorem, proved by
applying the open mapping theorem to the first projection of the graph.

## Main results

* `TauCeti.mem_image_closure_add_of_mem_closure_image` and
  `TauCeti.isOpenMap_of_closure_image_mem_nhds_of_isUniformAddGroup`: the uniform-group
  closure-removal step without nonarchimedeanness.
* `TauCeti.HasZeroSequenceOfUnits.isOpenMap_of_isUniformAddGroup` and
  `TauCeti.HasZeroSequenceOfUnits.isQuotientMap_of_isUniformAddGroup`: the open mapping and
  quotient-map theorems for complete first-countable uniform groups and modules over a monoid with
  a zero sequence of units.
* `LinearMap.isStrictMap_of_isClosed_range_of_isUniformAddGroup`: strictness of linear maps with
  closed range into completely pseudometrisable `T₀` modules.
* `ContinuousLinearMap.isOpenMap_of_surjective`, `ContinuousLinearMap.isQuotientMap_of_surjective`,
  and `ContinuousLinearMap.isOpenQuotientMap_of_surjective`: the open mapping theorem for
  continuous linear maps.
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
* `Mathlib/Topology/Algebra/IsUniformGroup/Basic.lean` (`QuotientGroup.completeSpace_right'`, for
  the decreasing induction on partial sums along an `exists_antitone_basis_nhds_zero` basis).
* `TauCeti/Topology/Algebra/OpenMapping/Complete.lean` and
  `TauCeti/Topology/Algebra/OpenMapping/Henkel.lean`.
-/

public section

open Filter Function Pointwise Topology
open scoped Uniformity

namespace TauCeti

section ClosureRemoval

variable {M N : Type*} [AddCommGroup M] [UniformSpace M] [IsUniformAddGroup M] [CompleteSpace M]
  [AddGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] [T0Space N]

/-- **Uniform closure-removal step.** Let `V : ℕ → Set M` be a decreasing neighbourhood basis of
zero in a complete uniform additive group `M` satisfying `V (n + 1) + V (n + 1) ⊆ V n`. If `f` is
an additive map continuous at zero and each `closure (f '' V (n + 1))` is a neighbourhood of zero,
then every point of `closure (f '' V 0)` is already the image of a point of `closure (V 0 + V 0)`.

No nonarchimedeanness is assumed on `M`; separation of `N` is used only to identify the limits of
the partial sums. -/
theorem mem_image_closure_add_of_mem_closure_image {F : Type*} [FunLike F M N]
    [AddMonoidHomClass F M N] (f : F) (hf : ContinuousAt (f : M → N) 0) {V : ℕ → Set M}
    (hV : (𝓝 (0 : M)).HasAntitoneBasis V) (hVadd : ∀ n, V (n + 1) + V (n + 1) ⊆ V n)
    (hVN : ∀ n, closure ((f : M → N) '' V (n + 1)) ∈ 𝓝 (0 : N))
    {y : N} (hy : y ∈ closure ((f : M → N) '' V 0)) :
    y ∈ (f : M → N) '' closure (V 0 + V 0) := by
  have hf' : Continuous (f : M → N) := continuous_of_continuousAt_zero f hf
  obtain ⟨x, hxV, hxres⟩ := exists_seq_mem_and_sub_sum_mem f V hVN hy
  let s : ℕ → M := fun n ↦ ∑ i ∈ Finset.range n, x i
  have hsub : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → s n - s m ∈ V (m - 1) := by
    intro m n hm hmn
    refine Nat.decreasingInduction' (fun k _ hmk hk ↦ ?_) hmn ?_
    · have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel (hm.trans hmk)
      have hdecomp : s n - s k = (s n - s (k + 1)) + x k := by
        simp [s, Finset.sum_range_succ]
        abel
      rw [hdecomp, ← hk1]
      exact hVadd (k - 1) ⟨_, by simpa [hk1] using hk, _, by simpa [hk1] using hxV k, rfl⟩
    · simpa using mem_of_mem_nhds (hV.mem _)
  have hmem0 : ∀ n : ℕ, s n ∈ V 0 + V 0 := by
    rintro (_ | n)
    · simpa [s] using ⟨0, mem_of_mem_nhds (hV.mem 0), 0, mem_of_mem_nhds (hV.mem 0), add_zero 0⟩
    · have hs1 : s (n + 1) = x 0 + (s (n + 1) - s 1) := by simp [s]
      rw [hs1]
      exact ⟨x 0, hxV 0, s (n + 1) - s 1, hsub le_rfl (Nat.succ_le_succ (Nat.zero_le n)), rfl⟩
  have h𝓤M : (𝓤 M).HasBasis (fun _ ↦ True) fun i ↦ (fun p : M × M ↦ p.1 - p.2) ⁻¹' V i :=
    uniformity_eq_comap_nhds_zero_swapped M ▸ hV.toHasBasis.comap _
  have hcauchy : CauchySeq s :=
    h𝓤M.cauchySeq_iff'.mpr fun i _ ↦
      ⟨i + 1, fun n hn ↦ hsub (Nat.succ_pos i) hn⟩
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x₀, mem_closure_of_tendsto hx₀ (Eventually.of_forall hmem0), ?_⟩
  have hpart : Tendsto (fun n ↦ (f : M → N) (s (n + 1))) atTop (𝓝 ((f : M → N) x₀)) :=
    (hf'.tendsto _).comp (hx₀.comp (tendsto_add_atTop_nat 1))
  refine tendsto_nhds_unique hpart ?_
  have hres : Tendsto (fun n ↦ y - (f : M → N) (s (n + 1))) atTop (𝓝 (0 : N)) := by
    refine (hasBasis_nhds_closure (0 : N)).tendsto_right_iff.mpr fun U hU ↦ ?_
    have hpre : (f : M → N) ⁻¹' U ∈ 𝓝 (0 : M) := hf (by rw [map_zero]; exact hU)
    obtain ⟨n₀, -, hn₀⟩ := hV.toHasBasis.mem_iff.mp hpre
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact closure_mono ((Set.image_mono ((hV.antitone (hn.trans (Nat.le_succ n))).trans hn₀)).trans
      (Set.image_preimage_subset _ _)) (hxres n)
  simpa [s] using hres.neg.add_const y

/-- **Openness from the closure step in a uniform group.** Let `f : M → N` be an additive map,
continuous at zero, out of a complete first-countable uniform additive group. If the closure of the
image of every neighbourhood of zero is a neighbourhood of zero, then `f` is open. -/
theorem isOpenMap_of_closure_image_mem_nhds_of_isUniformAddGroup
    [(𝓝 (0 : M)).IsCountablyGenerated] {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (f : F) (hfc : ContinuousAt (f : M → N) 0)
    (h : ∀ U ∈ 𝓝 (0 : M), closure ((f : M → N) '' U) ∈ 𝓝 (0 : N)) :
    IsOpenMap (f : M → N) := by
  refine IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr fun S hS ↦ ?_
  rw [Filter.mem_map] at hS
  obtain ⟨S₀, hS₀, hS₀cl⟩ := (hasBasis_nhds_closure (0 : M)).mem_iff.mp hS
  obtain ⟨V, hV, hVadd⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero M
  obtain ⟨n₀, -, hn₀⟩ := hV.toHasBasis.mem_iff.mp hS₀
  have hW : (𝓝 (0 : M)).HasAntitoneBasis fun n ↦ V (n₀ + 1 + n) :=
    hV.comp_mono (fun _ _ hab ↦ Nat.add_le_add_left hab _)
      ((tendsto_add_atTop_nat (n₀ + 1)).congr fun n ↦ Nat.add_comm n (n₀ + 1))
  have hWadd : ∀ n, V (n₀ + 1 + (n + 1)) + V (n₀ + 1 + (n + 1)) ⊆ V (n₀ + 1 + n) :=
    fun n ↦ hVadd (n₀ + 1 + n)
  have hnhds : ∀ n, closure ((f : M → N) '' V (n₀ + 1 + n)) ∈ 𝓝 (0 : N) :=
    fun n ↦ h _ (hW.toHasBasis.mem_of_mem (i := n) trivial)
  refine Filter.mem_of_superset (hnhds 0) fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_image_closure_add_of_mem_closure_image f hfc hW hWadd
    (fun n ↦ hnhds (n + 1)) hy
  exact hS₀cl (closure_mono ((hVadd n₀).trans hn₀) hx)

end ClosureRemoval

section UniformOpenMapping

variable {A M N : Type*} [MonoidWithZero A] [TopologicalSpace A] [HasZeroSequenceOfUnits A]
  [AddCommGroup M] [UniformSpace M] [IsUniformAddGroup M] [CompleteSpace M]
  [(𝓝 (0 : M)).IsCountablyGenerated] [MulActionWithZero A M]
  [AddGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] [T0Space N] [BaireSpace N]
  [MulAction A N] [ContinuousConstSMul A N]

/-- **Uniform open mapping theorem.** A surjective `A`-equivariant additive map from a complete
first-countable uniform additive group to a `T₀` Baire topological additive group is open when `A`
admits a zero sequence of units.

Only continuity at zero is asked of `f`, and only continuity in the scalar at zero is asked of the
action. -/
theorem HasZeroSequenceOfUnits.isOpenMap_of_isUniformAddGroup {F : Type*} [FunLike F M N]
    [MulActionHomClass F A M N] [AddMonoidHomClass F M N] (f : F) (hf : Function.Surjective f)
    (hfc : ContinuousAt (f : M → N) 0) (hc : ∀ x : M, ContinuousAt (fun a : A ↦ a • x) 0) :
    IsOpenMap (f : M → N) :=
  isOpenMap_of_closure_image_mem_nhds_of_isUniformAddGroup f hfc fun _ hU ↦
    HasZeroSequenceOfUnits.closure_image_mem_nhds_zero f hf hc hU

/-- **Uniform open mapping theorem in quotient form.** Under the hypotheses of
`TauCeti.HasZeroSequenceOfUnits.isOpenMap_of_isUniformAddGroup`, the map is a quotient map. -/
theorem HasZeroSequenceOfUnits.isQuotientMap_of_isUniformAddGroup {F : Type*} [FunLike F M N]
    [MulActionHomClass F A M N] [AddMonoidHomClass F M N] (f : F) (hf : Function.Surjective f)
    (hfc : ContinuousAt (f : M → N) 0) (hc : ∀ x : M, ContinuousAt (fun a : A ↦ a • x) 0) :
    IsQuotientMap (f : M → N) :=
  (HasZeroSequenceOfUnits.isOpenMap_of_isUniformAddGroup f hf hfc hc).isQuotientMap
    (continuous_of_continuousAt_zero f hfc) hf

end UniformOpenMapping

end TauCeti

namespace LinearMap

open TopologicalSpace

variable {R E F : Type*} [Ring R] [TopologicalSpace R] [TauCeti.HasZeroSequenceOfUnits R]
  [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [Module R E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [IsCompletelyPseudoMetrizableSpace F] [T0Space F] [Module R F] [ContinuousConstSMul R F]

/-- A linear map with closed range from a complete first-countable uniform module into a
completely pseudometrisable `T₀` module over a ring with a zero sequence of units is strict. Only
continuity at zero is needed for the map and for scalar multiplication on the source. -/
theorem isStrictMap_of_isClosed_range_of_isUniformAddGroup (f : E →ₗ[R] F)
    (hfc : ContinuousAt (f : E → F) 0)
    (hc : ∀ x : E, ContinuousAt (fun a : R ↦ a • x) 0)
    (hr : IsClosed (f.range : Set F)) : Topology.IsStrictMap (f : E → F) := by
  have : IsCompletelyPseudoMetrizableSpace f.range := hr.isCompletelyPseudoMetrizableSpace
  have hcont : Continuous (f.rangeRestrict : E → f.range) :=
    (continuous_of_continuousAt_zero f hfc).subtype_mk _
  exact LinearMap.isStrictMap_iff_isOpenQuotientMap_rangeRestrict.mpr
    ⟨f.surjective_rangeRestrict, hcont,
      TauCeti.HasZeroSequenceOfUnits.isOpenMap_of_isUniformAddGroup f.rangeRestrict
        f.surjective_rangeRestrict hcont.continuousAt hc⟩

end LinearMap

section OpenMapping

variable {R E F : Type*} [Ring R] [TopologicalSpace R] [TauCeti.HasZeroSequenceOfUnits R]
  [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [Module R E] [ContinuousSMul R E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [T0Space F] [BaireSpace F]
  [Module R F] [ContinuousConstSMul R F]

namespace ContinuousLinearMap

/-- **Open mapping theorem for F-spaces and complete uniform modules.** A continuous surjective
linear map from a complete first-countable uniform additive group with continuous scalar
multiplication onto a `T₀` Baire topological module over a ring with a zero sequence of units is
open ([Rudin, *Functional Analysis*][rudin1991], Theorem 2.11).

When the target is a complete `T₀` uniform additive group with countably generated uniformity,
`BaireSpace` is inferred automatically; for nontrivially normed fields (such as `ℝ` or `ℂ`),
`TauCeti.NormedRing.IsTate.hasZeroSequenceOfUnits` supplies `TauCeti.HasZeroSequenceOfUnits`. -/
theorem isOpenMap_of_surjective (f : E →L[R] F) (hf : Surjective f) : IsOpenMap f :=
  TauCeti.HasZeroSequenceOfUnits.isOpenMap_of_isUniformAddGroup f hf f.continuous.continuousAt
    fun _ ↦ (continuous_id.smul continuous_const).continuousAt

/-- A continuous surjective linear map from a complete first-countable uniform module onto a `T₀`
Baire topological module over a ring with a zero sequence of units is a quotient map. -/
theorem isQuotientMap_of_surjective (f : E →L[R] F) (hf : Surjective f) : IsQuotientMap f :=
  (f.isOpenMap_of_surjective hf).isQuotientMap f.continuous hf

/-- A continuous surjective linear map from a complete first-countable uniform module onto a `T₀`
Baire topological module over a ring with a zero sequence of units is an open quotient map. -/
theorem isOpenQuotientMap_of_surjective (f : E →L[R] F) (hf : Surjective f) :
    IsOpenQuotientMap f :=
  ⟨hf, f.continuous, f.isOpenMap_of_surjective hf⟩

end ContinuousLinearMap

namespace LinearEquiv

/-- **Inverse continuity theorem for F-spaces and complete uniform modules.** A continuous linear
equivalence from a complete first-countable uniform module onto a `T₀` Baire topological module
over a ring with a zero sequence of units has a continuous inverse. -/
@[continuity]
theorem continuous_symm_of_isUniformAddGroup (e : E ≃ₗ[R] F) (he : Continuous e) :
    Continuous e.symm :=
  continuous_def.mpr fun s hs ↦
    e.toEquiv.image_eq_preimage_symm s ▸
      ContinuousLinearMap.isOpenMap_of_surjective ⟨e.toLinearMap, he⟩ e.surjective s hs

/-- Promote a continuous linear equivalence `e : E ≃ₗ[R] F` from a complete first-countable
uniform module onto a `T₀` Baire topological module to a bundled `ContinuousLinearEquiv`. -/
def toContinuousLinearEquivOfContinuousOfIsUniformAddGroup (e : E ≃ₗ[R] F) (he : Continuous e) :
    E ≃L[R] F where
  toLinearEquiv := e
  continuous_toFun := he
  continuous_invFun := e.continuous_symm_of_isUniformAddGroup he

@[simp]
theorem toLinearEquiv_toContinuousLinearEquivOfContinuousOfIsUniformAddGroup (e : E ≃ₗ[R] F)
    (he : Continuous e) :
    (e.toContinuousLinearEquivOfContinuousOfIsUniformAddGroup he).toLinearEquiv = e :=
  (rfl)

@[simp]
theorem coeFn_toContinuousLinearEquivOfContinuousOfIsUniformAddGroup (e : E ≃ₗ[R] F)
    (he : Continuous e) :
    ⇑(e.toContinuousLinearEquivOfContinuousOfIsUniformAddGroup he) = e :=
  (rfl)

@[simp]
theorem coeFn_toContinuousLinearEquivOfContinuousOfIsUniformAddGroup_symm (e : E ≃ₗ[R] F)
    (he : Continuous e) :
    ⇑(e.toContinuousLinearEquivOfContinuousOfIsUniformAddGroup he).symm = e.symm :=
  (rfl)

@[simp]
theorem toContinuousLinearEquivOfContinuousOfIsUniformAddGroup_apply (e : E ≃ₗ[R] F)
    (he : Continuous e) (x : E) :
    e.toContinuousLinearEquivOfContinuousOfIsUniformAddGroup he x = e x :=
  (rfl)

@[simp]
theorem toContinuousLinearEquivOfContinuousOfIsUniformAddGroup_symm_apply (e : E ≃ₗ[R] F)
    (he : Continuous e) (y : F) :
    (e.toContinuousLinearEquivOfContinuousOfIsUniformAddGroup he).symm y = e.symm y :=
  (rfl)

end LinearEquiv

namespace ContinuousLinearEquiv

/-- A bijective continuous linear map from a complete first-countable uniform module onto a `T₀`
Baire topological module over a ring with a zero sequence of units is a continuous linear
equivalence. -/
noncomputable def ofBijectiveOfIsUniformAddGroup (f : E →L[R] F) (hf : Bijective f) :
    E ≃L[R] F :=
  (LinearEquiv.ofBijective f.toLinearMap hf).toContinuousLinearEquivOfContinuousOfIsUniformAddGroup
    f.continuous

@[simp]
theorem coeFn_ofBijectiveOfIsUniformAddGroup (f : E →L[R] F) (hf : Bijective f) :
    ⇑(ofBijectiveOfIsUniformAddGroup f hf) = f :=
  (rfl)

@[simp]
theorem coe_ofBijectiveOfIsUniformAddGroup (f : E →L[R] F) (hf : Bijective f) :
    (ofBijectiveOfIsUniformAddGroup f hf : E →L[R] F) = f := by
  ext
  rfl

@[simp]
theorem ofBijectiveOfIsUniformAddGroup_apply (f : E →L[R] F) (hf : Bijective f) (x : E) :
    ofBijectiveOfIsUniformAddGroup f hf x = f x :=
  (rfl)

@[simp]
theorem ofBijectiveOfIsUniformAddGroup_symm_apply_apply (f : E →L[R] F) (hf : Bijective f)
    (x : E) :
    (ofBijectiveOfIsUniformAddGroup f hf).symm (f x) = x :=
  (ofBijectiveOfIsUniformAddGroup f hf).symm_apply_apply x

@[simp]
theorem ofBijectiveOfIsUniformAddGroup_apply_symm_apply (f : E →L[R] F) (hf : Bijective f)
    (y : F) :
    f ((ofBijectiveOfIsUniformAddGroup f hf).symm y) = y :=
  (ofBijectiveOfIsUniformAddGroup f hf).apply_symm_apply y

end ContinuousLinearEquiv

end OpenMapping

namespace ContinuousLinearMap

open TopologicalSpace

variable {R E F : Type*} [Ring R] [TopologicalSpace R] [TauCeti.HasZeroSequenceOfUnits R]
  [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [Module R E] [ContinuousSMul R E]

/-- An injective continuous linear map with closed range from a complete first-countable uniform
module into a completely pseudometrisable `T₀` topological module over a ring with a zero sequence
of units induces a continuous linear equivalence onto its range. -/
noncomputable def equivRangeOfIsUniformAddGroup
    [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [IsCompletelyPseudoMetrizableSpace F] [T0Space F] [Module R F] [ContinuousConstSMul R F]
    (f : E →L[R] F) (hinj : Injective f) (hclo : IsClosed (Set.range f)) :
    E ≃L[R] f.range := by
  have hclo' : IsClosed (f.range : Set F) := by rwa [LinearMap.coe_range]
  have : IsCompletelyPseudoMetrizableSpace f.range := hclo'.isCompletelyPseudoMetrizableSpace
  exact ContinuousLinearEquiv.ofBijectiveOfIsUniformAddGroup f.rangeRestrict
    ⟨fun x y hxy ↦ hinj (congrArg Subtype.val hxy), f.toLinearMap.surjective_rangeRestrict⟩

@[simp]
theorem coeFn_equivRangeOfIsUniformAddGroup
    [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [IsCompletelyPseudoMetrizableSpace F] [T0Space F] [Module R F] [ContinuousConstSMul R F]
    (f : E →L[R] F) (hinj : Injective f) (hclo : IsClosed (Set.range f)) :
    ⇑(f.equivRangeOfIsUniformAddGroup hinj hclo) = f.rangeRestrict :=
  (rfl)

@[simp]
theorem coe_equivRangeOfIsUniformAddGroup
    [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [IsCompletelyPseudoMetrizableSpace F] [T0Space F] [Module R F] [ContinuousConstSMul R F]
    (f : E →L[R] F) (hinj : Injective f) (hclo : IsClosed (Set.range f)) :
    (f.equivRangeOfIsUniformAddGroup hinj hclo : E →L[R] f.range) = f.rangeRestrict := by
  ext
  rfl

@[simp]
theorem equivRangeOfIsUniformAddGroup_apply
    [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [IsCompletelyPseudoMetrizableSpace F] [T0Space F] [Module R F] [ContinuousConstSMul R F]
    (f : E →L[R] F) (hinj : Injective f) (hclo : IsClosed (Set.range f)) (x : E) :
    f.equivRangeOfIsUniformAddGroup hinj hclo x = f.rangeRestrict x :=
  (rfl)

@[simp]
theorem equivRangeOfIsUniformAddGroup_symm_apply_apply
    [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [IsCompletelyPseudoMetrizableSpace F] [T0Space F] [Module R F] [ContinuousConstSMul R F]
    (f : E →L[R] F) (hinj : Injective f) (hclo : IsClosed (Set.range f)) (x : E) :
    (f.equivRangeOfIsUniformAddGroup hinj hclo).symm ⟨f x, f.mem_range_self x⟩ = x :=
  (f.equivRangeOfIsUniformAddGroup hinj hclo).symm_apply_apply x

/-- A continuous linear endomorphism of a complete first-countable `T₀` uniform module over a ring
with a zero sequence of units is a unit if and only if it is bijective. -/
theorem isUnit_iff_bijective_of_isUniformAddGroup [T0Space E] (f : E →L[R] E) :
    IsUnit f ↔ Bijective f := by
  have : (𝓤 E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (ContinuousLinearEquiv.ofUnit u).bijective,
    fun hf ↦ ⟨(ContinuousLinearEquiv.ofBijectiveOfIsUniformAddGroup f hf).toUnit,
      ContinuousLinearEquiv.coe_ofBijectiveOfIsUniformAddGroup f hf⟩⟩

end ContinuousLinearMap

section ClosedGraph

variable {R E F : Type*} [Ring R] [TopologicalSpace R] [TauCeti.HasZeroSequenceOfUnits R]
  [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [T0Space E] [Module R E] [ContinuousSMul R E]
  [AddCommGroup F] [UniformSpace F] [IsUniformAddGroup F] [CompleteSpace F]
  [(𝓝 (0 : F)).IsCountablyGenerated] [Module R F] [ContinuousSMul R F]

namespace LinearMap

-- Adapted from `LinearMap.continuous_of_isClosed_graph` in
-- `Mathlib/Analysis/Normed/Operator/Banach.lean`.
/-- **Closed graph theorem for F-spaces and complete uniform modules.** A linear map between
complete first-countable uniform modules (with `T₀` domain) over a ring with a zero sequence of
units whose graph is closed is continuous ([Rudin, *Functional Analysis*][rudin1991], Theorem 2.15).

For nontrivially normed fields (such as `ℝ` or `ℂ`),
`TauCeti.NormedRing.IsTate.hasZeroSequenceOfUnits` supplies `TauCeti.HasZeroSequenceOfUnits`. -/
@[continuity]
theorem continuous_of_isClosed_graph_of_isUniformAddGroup (f : E →ₗ[R] F)
    (hg : IsClosed (f.graph : Set (E × F))) : Continuous f := by
  have : CompleteSpace f.graph := hg.completeSpace_coe
  have : IsUniformAddGroup f.graph := f.graph.toAddSubgroup.isUniformAddGroup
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

-- Adapted from `LinearMap.continuous_of_seq_closed_graph` in
-- `Mathlib/Analysis/Normed/Operator/Banach.lean`.
/-- **Sequential closed graph theorem for F-spaces and complete uniform modules.** A linear map
between complete first-countable uniform modules (with `T₀` domain) over a ring with a zero
sequence of units whose graph is sequentially closed is continuous. -/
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
complete first-countable uniform modules (with `T₀` domain) over a ring with a zero sequence of
units. -/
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

@[simp]
theorem ofIsClosedGraphOfIsUniformAddGroup_apply {f : E →ₗ[R] F}
    (hg : IsClosed (f.graph : Set (E × F))) (x : E) :
    ofIsClosedGraphOfIsUniformAddGroup hg x = f x :=
  (rfl)

/-- Construct a bundled continuous linear map from a linear map with sequentially closed graph
between complete first-countable uniform modules (with `T₀` domain) over a ring with a zero
sequence of units. -/
def ofSeqClosedGraphOfIsUniformAddGroup {f : E →ₗ[R] F}
    (hg : ∀ (u : ℕ → E) (x : E) (y : F),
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

@[simp]
theorem ofSeqClosedGraphOfIsUniformAddGroup_apply {f : E →ₗ[R] F}
    (hg : ∀ (u : ℕ → E) (x : E) (y : F),
      Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 y) → y = f x) (x : E) :
    ofSeqClosedGraphOfIsUniformAddGroup hg x = f x :=
  (rfl)

end ContinuousLinearMap

end ClosedGraph

end
