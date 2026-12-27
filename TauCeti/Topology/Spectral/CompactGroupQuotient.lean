/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.Topology.Spectral.Quotient
import Mathlib.Topology.WithTopology
import TauCeti.Topology.Spectral.Limits.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Spectral.ConstructibleTopology

/-!
# Orbit spaces of spectral spaces under compact groups

Let a compact topological group `G` act jointly continuously on a spectral space `X`. Then the orbit
space is spectral, and the orbit map is an open, spectral and generalizing map. Its compact open
subsets are the `G`-stable compact open subsets of `X`. This applies in particular to profinite `G`.

The main point is that the orbit relation is pro-constructible. Stabilizers of compact open sets are
open, so the action stays continuous for the constructible topology of `X`, which is compact and
Hausdorff.

## Main results

* `IsCompact.isOpen_stabilizer_of_continuousSMul`: the stabilizer of a compact open set is open.
* `TauCeti.isProConstructible_orbitRel`: the orbit relation is pro-constructible.
* `TauCeti.spectralSpace_quotient_orbitRel`: the orbit space is spectral.
* `TauCeti.isSpectralMap_quotientMk_orbitRel`, `TauCeti.generalizingMap_quotientMk_orbitRel`: the
  orbit map is spectral and generalizing.
* `TauCeti.exists_isOpen_isCompact_preimage_quotientMk_eq`: a `G`-stable compact open set is the
  inverse image of a compact open set of the orbit space.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, §2, Lemmas 2.9 and 2.10.
-/

public section

open Set Topology TopologicalSpace
open scoped Pointwise

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

/-- For a jointly continuous action of a topological group, the stabilizer of a compact open set is
open. -/
theorem IsCompact.isOpen_stabilizer_of_continuousSMul [IsTopologicalGroup G] {C : Set X}
    (hC : IsCompact C) (hCo : IsOpen C) : IsOpen (MulAction.stabilizer G C : Set G) := by
  have hmaps : ∀ᶠ g in 𝓝 (1 : G), ∀ x ∈ C, g • x ∈ C := by
    refine hC.eventually_forall_of_forall_eventually fun x hx ↦ ?_
    exact continuous_smul.tendsto ((1 : G), x) (hCo.mem_nhds (by rwa [one_smul]))
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [hmaps, inv_mem_nhds_one G hmaps] with g hg hg'
  refine MulAction.mem_stabilizer_iff.2
    ((smul_set_subset_iff.2 hg).antisymm fun x hx ↦ ?_)
  exact ⟨g⁻¹ • x, hg' x hx, smul_inv_smul g x⟩

namespace TauCeti

variable [CompactSpace G]

/-- For a compact group action, the saturation of a compact set is compact. -/
theorem isCompact_preimage_image_quotientMk_orbitRel {C : Set X} (hC : IsCompact C) :
    IsCompact (Quotient.mk (MulAction.orbitRel G X) ⁻¹'
      (Quotient.mk (MulAction.orbitRel G X) '' C)) := by
  have h : Quotient.mk (MulAction.orbitRel G X) ⁻¹'
      (Quotient.mk (MulAction.orbitRel G X) '' C) =
        (fun p : G × X ↦ p.1 • p.2) '' (univ ×ˢ C) := by
    rw [image_prod, image2_smul, ← iUnion_smul_set, biUnion_univ]
    exact MulAction.quotient_preimage_image_eq_union_mul C
  rw [h]
  exact (isCompact_univ.prod hC).image continuous_smul

variable [IsTopologicalGroup G] [SpectralSpace X]

variable (G X) in
/-- The orbit relation of a compact group acting jointly continuously on a spectral space is
pro-constructible. -/
theorem isProConstructible_orbitRel :
    IsProConstructible {q : X × X | MulAction.orbitRel G X q.1 q.2} := by
  -- `Y` is `X` with its constructible topology, which is compact and Hausdorff.
  let Y := WithConstructibleTopology X
  -- membership of `g • y` in a compact open set is a clopen condition on `(g, y)`
  have hclopen (U : Set X) (hUo : IsOpen U) (hUc : IsCompact U) :
      IsClopen {p : G × Y | p.1 • p.2.ofTopology ∈ U} := by
    have key (p : G × Y) : ∃ O : Set (G × Y), IsOpen O ∧ p ∈ O ∧ ∀ q ∈ O,
        (q.1 • q.2.ofTopology ∈ U ↔ p.1 • p.2.ofTopology ∈ U) := by
      have hV : IsClopen {y : Y | p.1 • y.ofTopology ∈ U} :=
        ((Homeomorph.smul p.1).isCompact_preimage.2 hUc).isClopen_preimage_ofTopology_of_isOpen
          (hUo.preimage (continuous_const_smul p.1))
      have hN : IsOpen {g : G | g * p.1⁻¹ ∈ MulAction.stabilizer G U} :=
        (hUc.isOpen_stabilizer_of_continuousSMul hUo).preimage (continuous_mul_const _)
      have hmem (q : G × Y) (hq : q.1 * p.1⁻¹ ∈ MulAction.stabilizer G U) :
          q.1 • q.2.ofTopology ∈ U ↔ p.1 • q.2.ofTopology ∈ U := by
        conv_lhs => rw [← MulAction.mem_stabilizer_iff.1 hq]
        rw [← inv_mul_cancel_right q.1 p.1, mul_smul, smul_mem_smul_set_iff]
        exact Set.mem_inv_smul_set_iff
      have hp : p.1 * p.1⁻¹ ∈ MulAction.stabilizer G U := by simp [one_mem]
      by_cases h : p.1 • p.2.ofTopology ∈ U
      · refine ⟨_, hN.prod hV.isOpen, ⟨hp, h⟩, fun q hq ↦ ?_⟩
        exact iff_of_true ((hmem q hq.1).2 hq.2) h
      · refine ⟨_, hN.prod hV.compl.isOpen, ⟨hp, h⟩, fun q hq ↦ ?_⟩
        exact iff_of_false (fun hqU ↦ hq.2 ((hmem q hq.1).1 hqU)) h
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun p hp ↦ ?_),
      isOpen_iff_forall_mem_open.2 fun p hp ↦ ?_⟩
    · obtain ⟨O, hO, hpO, hOU⟩ := key p
      exact ⟨O, fun q hq hqU ↦ hp ((hOU q hq).1 hqU), hO, hpO⟩
    · obtain ⟨O, hO, hpO, hOU⟩ := key p
      exact ⟨O, fun q hq ↦ (hOU q hq).2 hp, hO, hpO⟩
  have hact : Continuous fun p : G × Y ↦
      WithTopology.toTopology (constructibleTopology X) (p.1 • p.2.ofTopology) := by
    refine @Continuous.comp _ X _ _ (constructibleTopology X) _ _ _
      (WithTopology.continuous_toTopology _) ?_
    refine continuous_generateFrom_iff.2 fun U hU ↦ ?_
    obtain ⟨hUo, hUc⟩ | ⟨hUcl, hUc⟩ := hU
    · exact (hclopen U hUo hUc).isOpen
    · convert (hclopen Uᶜ hUcl.isOpen_compl hUc).compl.isOpen using 1
      ext p
      exact not_not.symm
  have hclosed : IsClosed (range fun p : G × Y ↦
      (WithTopology.toTopology (constructibleTopology X) (p.1 • p.2.ofTopology), p.2)) :=
    (isCompact_range (hact.prodMk continuous_snd)).isClosed
  have hfst : IsSpectralMap (Prod.fst : X × X → X) := by
    refine ⟨continuous_fst, fun U _ hUc ↦ ?_⟩
    rw [← prod_univ]
    exact hUc.prod isCompact_univ
  have hsnd : IsSpectralMap (Prod.snd : X × X → X) := by
    refine ⟨continuous_snd, fun U _ hUc ↦ ?_⟩
    rw [← univ_prod]
    exact isCompact_univ.prod hUc
  have h := hclosed.preimage
    (hfst.continuous_withConstructibleTopology.prodMk hsnd.continuous_withConstructibleTopology)
  refine isProConstructible_iff_isClosed.2 ((WithConstructibleTopology.isClosed_iff
    (s := WithTopology.ofTopology ⁻¹' {q : X × X | MulAction.orbitRel G X q.1 q.2})).1 ?_)
  convert h using 1
  ext z
  simp only [mem_preimage, mem_range, Function.comp_apply, mem_ofPred_eq,
    MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Prod.ext_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨(g, WithTopology.toTopology _ z.ofTopology.2),
      congrArg (WithTopology.toTopology _) hg, rfl⟩
  · rintro ⟨⟨g, y⟩, h₁, h₂⟩
    refine ⟨g, ?_⟩
    have h₁' := congrArg WithTopology.ofTopology h₁
    have h₂' := congrArg WithTopology.ofTopology h₂
    simp only at h₁' h₂'
    rw [← h₂']
    exact h₁'

variable (G X) in
/-- The orbit space of a spectral space under a jointly continuous action of a compact group is
spectral. -/
theorem spectralSpace_quotient_orbitRel :
    SpectralSpace (Quotient (MulAction.orbitRel G X)) :=
  spectralSpace_quotient_of_isOpenMap (isProConstructible_orbitRel G X)
    ((MulAction.orbitRel G X).isOpenMap_quotientMk_iff.mp
      MulAction.isOpenQuotientMap_quotientMk.isOpenMap)

variable (G X) in
/-- The orbit map of a spectral space under a compact group action is spectral. -/
theorem isSpectralMap_quotientMk_orbitRel :
    IsSpectralMap (Quotient.mk (MulAction.orbitRel G X)) :=
  (isProConstructible_orbitRel G X).isSpectralMap_fst.isSpectralMap_quotientMk_of_isOpenMap
    ((MulAction.orbitRel G X).isOpenMap_quotientMk_iff.mp
      MulAction.isOpenQuotientMap_quotientMk.isOpenMap)

variable (G X) in
/-- The orbit map of a spectral space under a compact group action is generalizing. -/
theorem generalizingMap_quotientMk_orbitRel :
    GeneralizingMap (Quotient.mk (MulAction.orbitRel G X)) := by
  have hX : IsLocallySpectralSpace X := SpectralSpace.isLocallySpectralSpace
  have hR := (isProConstructible_orbitRel G X).isLocallyProConstructible
  exact generalizingMap_quotientMk hX hR (generalizingMap_fst_of_isOpenMap hX hR
    ((MulAction.orbitRel G X).isOpenMap_quotientMk_iff.mp
      MulAction.isOpenQuotientMap_quotientMk.isOpenMap))

omit [CompactSpace G] [IsTopologicalGroup G] [SpectralSpace X] in
/-- A compact open set `U` of a spectral space which is stable under a compact group is the inverse
image of a unique set of the orbit space, and that set is compact open. -/
theorem exists_isOpen_isCompact_preimage_quotientMk_eq {U : Set X} (hUo : IsOpen U)
    (hUc : IsCompact U) (hU : ∀ g : G, g • U = U) :
    ∃! V : Set (Quotient (MulAction.orbitRel G X)), IsOpen V ∧ IsCompact V ∧
      Quotient.mk (MulAction.orbitRel G X) ⁻¹' V = U := by
  have hsat : Quotient.mk (MulAction.orbitRel G X) ⁻¹'
      (Quotient.mk (MulAction.orbitRel G X) '' U) = U := by
    refine (MulAction.quotient_preimage_image_eq_union_mul U).trans ?_
    simp only [image_smul, hU, iUnion_const]
  refine ⟨_, ⟨MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ hUo,
    hUc.image continuous_quotient_mk', hsat⟩, fun V ⟨_, _, hV⟩ ↦ ?_⟩
  exact Quotient.mk_surjective.preimage_injective (hV.trans hsat.symm)

end TauCeti
