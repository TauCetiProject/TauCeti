/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Valued` supplies the valuation topology on `K`, `Matrix m m K`, and `GL m K`.
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
-- `Matrix.GeneralLinearGroup` topology and `Continuous.generalLinearGroup_map`.
public import Mathlib.Topology.Algebra.Group.Matrix
-- `TauCeti.mem_map_iwahoriOne_iff` characterizes membership in `I₁` by entry valuations.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation

import Mathlib.Topology.Algebra.Valued.ValuedField
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Topology of pro-`p` Iwahori subgroups of `GL_m` over a valued field

Let `K` be a valued field with valuation `v : Valuation K Γ₀` and valuation subring `𝒪`, and let
`m` be a finite linearly ordered index type. This file characterizes membership in the image
`I₁ ⊆ GL_m(K)` of `TauCeti.iwahoriOne m 𝒪` directly in terms of `Valued.v`, and establishes its
openness and compactness:

* `TauCeti.mem_map_iwahoriOne_iff_valued`: membership in `I₁` expressed via `Valued.v`.
* `TauCeti.map_mem_map_iwahoriOne_iff_of_isEquiv`: valuation-equivalent ring homs preserve and
  reflect membership in `I₁`.
* `TauCeti.map_mem_map_iwahoriOne_of_forall_valuation_eq`: valuation-preserving endomorphisms
  preserve membership in `I₁`.
* `TauCeti.isOpen_map_iwahoriOne`: `I₁` is an open (hence closed) subgroup of `GL_m(K)`.
* `TauCeti.isCompact_map_iwahoriOne`: when `𝒪` is compact, `I₁` is compact in `GL_m(K)`.
* `TauCeti.finite_residueField_of_compactSpace_map_iwahoriOne`: compactness of `I₁`
  implies finiteness of the residue field of `𝒪` whenever `m` has `a < b`.
-/

public section

namespace TauCeti

open Matrix

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
variable {m : Type*} [Fintype m] [LinearOrder m]

/-- Membership in the image of the pro-`p` Iwahori subgroup `iwahoriOne m 𝒪` inside `GL m K`,
expressed directly in terms of `Valued.v`. -/
theorem mem_map_iwahoriOne_iff_valued {g : GL m K} :
    g ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)) ↔
      (∀ i j, Valued.v (g i j) ≤ 1) ∧ (∀ ⦃i j⦄, j < i → Valued.v (g i j) < 1) ∧
        ∀ i, Valued.v (g i i - 1) < 1 := by
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  simp only [mem_map_iwahoriOne_iff, heq.le_one_iff_le_one.symm, heq.lt_one_iff_lt_one.symm]

/-- A ring homomorphism `ι : K' →+* K` along which `Valued.v` restricts to an equivalent valuation
preserves and reflects membership in the pro-`p` Iwahori subgroup `I₁`. -/
theorem map_mem_map_iwahoriOne_iff_of_isEquiv {K' Γ₀' : Type*} [Field K']
    [LinearOrderedCommGroupWithZero Γ₀'] [Valued K' Γ₀']
    {ι : K' →+* K} (h_val : (Valued.v.comap ι).IsEquiv Valued.v) {g : GL m K'} :
    GeneralLinearGroup.map ι g ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)) ↔
      g ∈ (iwahoriOne m (Valued.v (R := K')).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K')) := by
  simp only [mem_map_iwahoriOne_iff_valued, GeneralLinearGroup.map_apply]
  refine and_congr (forall₂_congr fun i j ↦ h_val.le_one_iff_le_one)
    (and_congr (forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ h_val.lt_one_iff_lt_one)
      (forall_congr' fun i ↦ ?_))
  rw [← map_one ι, ← map_sub]
  exact h_val.lt_one_iff_lt_one

/-- A valuation-preserving ring endomorphism `σ : K →+* K` maps the pro-`p` Iwahori subgroup `I₁`
into itself. -/
theorem map_mem_map_iwahoriOne_of_forall_valuation_eq {σ : K →+* K}
    (hv : ∀ x : K, Valued.v (σ x) = Valued.v x) {g : GL m K}
    (hg : g ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) :
    GeneralLinearGroup.map σ g ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)) :=
  (map_mem_map_iwahoriOne_iff_of_isEquiv (.of_eq (Valuation.ext hv))).mpr hg

/-- The pro-`p` Iwahori subgroup `I₁` is an open subgroup of `GL m K`. -/
theorem isOpen_map_iwahoriOne :
    IsOpen ((iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)) : Set (GL m K)) := by
  have hopen_le : IsOpen {x : K | Valued.v x ≤ (1 : Γ₀)} := Valued.isOpen_integer K
  have hopen_lt : IsOpen {x : K | Valued.v x < (1 : Γ₀)} := by
    have hball : IsOpen {x : K | (Valued.v (R := K)).restrict x < 1} := Valued.isOpen_ball K 1
    simpa [Valuation.restrict_lt_iff] using hball
  have hset : ((iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)) : Set (GL m K)) =
      (⋂ i : m, ⋂ j : m, {g : GL m K | Valued.v (g i j) ≤ 1}) ∩
      (⋂ i : m, ⋂ j : m, ⋂ (_ : j < i), {g : GL m K | Valued.v (g i j) < 1}) ∩
      (⋂ i : m, {g : GL m K | Valued.v (g i i - 1) < 1}) := by
    ext g
    simp only [SetLike.mem_coe, mem_map_iwahoriOne_iff_valued, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, and_assoc]
  rw [hset]
  have hcont (i j : m) : Continuous fun g : GL m K ↦ (g : Matrix m m K) i j := by fun_prop
  refine (IsOpen.inter ?_ ?_).inter ?_
  · exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      hopen_le.preimage (hcont i j)
  · exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ hopen_lt.preimage (hcont i j)
  · exact isOpen_iInter_of_finite fun i ↦
      hopen_lt.preimage ((hcont i i).sub continuous_const)

/-- When the valuation subring of `K` is compact, the pro-`p` Iwahori subgroup `I₁` is compact in
`GL m K`. -/
theorem isCompact_map_iwahoriOne [CompactSpace (Valued.v (R := K)).valuationSubring] :
    IsCompact ((iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)) : Set (GL m K)) := by
  let A := (Valued.v (R := K)).valuationSubring
  have : IsTopologicalRing A := Subring.instIsTopologicalRing A.toSubring
  have : CompactSpace (Matrix m m A) := Pi.compactSpace
  have : CompactSpace (GL m A) := Units.isClosedEmbedding_embedProduct.compactSpace
  let f := GeneralLinearGroup.map (n := m) (algebraMap A K)
  have hf_cont : Continuous f := Continuous.generalLinearGroup_map continuous_subtypeVal
  have hf_inj : Function.Injective f := GeneralLinearGroup.map_injective Subtype.val_injective
  have hpre : (iwahoriOne m A : Set (GL m A)) =
      f ⁻¹' (((iwahoriOne m A).map f : Subgroup _) : Set _) := by
    rw [Subgroup.coe_map, Set.preimage_image_eq _ hf_inj]
  have hclosed_I1 : IsClosed (iwahoriOne m A : Set (GL m A)) := by
    rw [hpre]
    exact (((iwahoriOne m A).map f).isClosed_of_isOpen isOpen_map_iwahoriOne).preimage hf_cont
  simpa [Subgroup.coe_map] using hclosed_I1.isCompact.image hf_cont

/-- When the pro-`p` Iwahori subgroup `I₁ ⊆ GL m K` is compact and `m` has a strict pair `a < b`,
the residue field of the valuation subring is finite: reduction modulo the maximal ideal on the
`(a, b)` entry defines a continuous surjection from `I₁` onto the discrete residue field. -/
theorem finite_residueField_of_compactSpace_map_iwahoriOne
    [CompactSpace ((iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    {a b : m} (hab : a < b) :
    Finite (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let k := IsLocalRing.ResidueField 𝒪
  let I₁ : Subgroup (GL m K) :=
    (iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  let ψ : I₁ → k := fun g ↦
    IsLocalRing.residue 𝒪 ⟨(g.val : Matrix m m K) a b,
      (𝒪.valuation_le_one_iff _).mp
        (((mem_map_iwahoriOne_iff (A := 𝒪)).mp g.prop).left a b)⟩
  have hcont : Continuous ψ := by
    refine continuous_discrete_rng.mpr fun r ↦ isOpen_iff_mem_nhds.mpr fun g₀ hg₀ ↦ ?_
    have hball : {x : K | Valued.v (x - (g₀.val : Matrix m m K) a b) < 1} ∈
        nhds ((g₀.val : Matrix m m K) a b) :=
      Valued.mem_nhds.mpr ⟨1, fun _ hx ↦ by simpa [Valuation.restrict_lt_iff_lt_embedding] using hx⟩
    have hentry : Continuous fun g : I₁ ↦ (g.val : Matrix m m K) a b :=
      (Units.continuous_val.comp continuous_subtypeVal).matrix_elem a b
    filter_upwards [hentry.continuousAt.preimage_mem_nhds hball] with g hg
    refine Eq.trans ?_ hg₀
    exact (Valuation.residue_eq_residue_iff_sub_lt_one (Valued.v (R := K))).mpr hg
  have hsurj : Function.Surjective ψ := fun r ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪) r
    refine ⟨⟨transvectionUnit hab.ne (x : K),
      transvectionUnit_mem_map_iwahoriOne (A := 𝒪) hab.ne
        (.inr ⟨𝒪.valuation_le_one x, hab⟩)⟩, ?_⟩
    exact congrArg (IsLocalRing.residue 𝒪) <| Subtype.ext <| by simp
  exact Set.finite_univ_iff.mp (hsurj.range_eq ▸ (isCompact_range hcont).finite_of_discrete)

end TauCeti
