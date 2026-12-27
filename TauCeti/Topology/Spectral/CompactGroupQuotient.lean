/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.Topology.Spectral.ConstructibleTopology
public import TauCeti.Topology.Spectral.Quotient
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.WithTopology
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Spectral.Limits.Basic

/-!
# Orbit spaces of spectral spaces under compact groups

Let a compact group `G` with a topology act jointly continuously on a spectral space `X`. Then the
orbit space is spectral. More generally, if `X` is locally spectral and quasiseparated, then so is
the orbit space. This applies in particular to profinite `G`. The multiplication and the inversion
of `G` need not be continuous.

The main point is that the action stays jointly continuous for the constructible topology of `X`,
because for every compact open `U ⊆ X` the set `g⁻¹ • U` is locally constant in `g`. For `g` near
`g₀` it contains `g₀⁻¹ • U`, since `g₀⁻¹ • U` is compact. If inversion is continuous, the other
inclusion holds near `g₀` too, since `U` is compact. If `G` is compact, finitely many of the sets
`g⁻¹ • U` are such that each set contains one of them. So there is a minimal one, and since `G`
permutes these sets transitively, no two of them are properly contained in each other.

When `X` is spectral, the constructible topology is compact and Hausdorff, so the orbit relation is
pro-constructible. The locally spectral case follows, since every compact open set lies in a
`G`-stable one.

For any continuous action of a compact group the orbit map is proper
(`MulAction.isProperMap_quotientMk_of_compactSpace`), hence spectral (`IsProperMap.isSpectralMap`),
and generalizing (`TauCeti.MulAction.generalizingMap_quotientMk_of_compactSpace`).
The `G`-stable compact open subsets of `X` are the inverse images of compact open subsets of the
orbit space (`IsOpen.existsUnique_isOpen_isCompact_preimage_quotientMk_orbitRel_eq`).

## Main results

* `TauCeti.continuous_smul_withConstructibleTopology`,
  `TauCeti.continuous_smul_withConstructibleTopology_of_compactSpace`: a jointly continuous action
  on any space is jointly continuous for the constructible topology, if the group has a continuous
  inversion or is compact.
* `TauCeti.isProConstructible_orbitRel`, `TauCeti.spectralSpace_quotient_orbitRel`: for compact `G`
  and spectral `X`, the orbit relation is pro-constructible and the orbit space is spectral.
* `TauCeti.isLocallyProConstructible_orbitRel_of_compactSpace`,
  `TauCeti.isLocallySpectralSpace_quotient_orbitRel_of_compactSpace`: the versions for a
  quasiseparated locally spectral space `X`.
* `TauCeti.quasiSeparatedSpace_quotient_orbitRel_of_compactSpace`: the orbit space of any
  quasiseparated space under a compact group is quasiseparated.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, §2, Lemmas 2.9 and 2.10.
-/

public section

open Set Topology TopologicalSpace
open scoped Pointwise

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

/-- For `g` near `g₀`, the inverse image of a compact open set under `g` contains the inverse image
under `g₀`. -/
private theorem eventually_preimage_smul_subset {U : Set X} (hUo : IsOpen U) (hUc : IsCompact U)
    (g₀ : G) : ∀ᶠ g in 𝓝 g₀, (g₀ • ·) ⁻¹' U ⊆ (g • ·) ⁻¹' U :=
  ((Homeomorph.smul g₀).isCompact_preimage.2 hUc).eventually_forall_of_forall_eventually
    fun _ hy ↦ continuous_smul.continuousAt.preimage_mem_nhds (hUo.mem_nhds hy)

/-- For a group with continuous inversion, the inverse image of a compact open set under `g` is
locally constant in `g`. -/
private theorem isLocallyConstant_preimage_smul [ContinuousInv G] {U : Set X} (hUo : IsOpen U)
    (hUc : IsCompact U) : IsLocallyConstant fun g : G ↦ (g • ·) ⁻¹' U := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g₀ ↦ ?_
  have hinv : ∀ᶠ g in 𝓝 g₀, ∀ x ∈ U, g₀ • g⁻¹ • x ∈ U :=
    hUc.eventually_forall_of_forall_eventually fun x hx ↦
      ((continuous_fst.inv.smul continuous_snd).const_smul g₀).continuousAt.preimage_mem_nhds
        (hUo.mem_nhds (by simpa using hx))
  filter_upwards [hinv, eventually_preimage_smul_subset hUo hUc g₀] with g h₁ h₂
  exact Subset.antisymm (fun y hy ↦ by simpa using h₁ _ hy) h₂

/-- For a compact group, the inverse image of a compact open set under `g` is locally constant in
`g`. -/
private theorem isLocallyConstant_preimage_smul_of_compactSpace [CompactSpace G] {U : Set X}
    (hUo : IsOpen U) (hUc : IsCompact U) : IsLocallyConstant fun g : G ↦ (g • ·) ⁻¹' U := by
  let V (g : G) : Set X := (g • ·) ⁻¹' U
  have hsub (g₀ : G) : ∀ᶠ g in 𝓝 g₀, V g₀ ⊆ V g := eventually_preimage_smul_subset hUo hUc g₀
  -- each `V g` contains one of finitely many, so there is a minimal `V m`
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun g₀ ↦ {g | V g₀ ⊆ V g}) hsub
  have hcov (g : G) : ∃ h ∈ t, V h ⊆ V g := by
    simpa using ht.ge (mem_univ g)
  obtain ⟨m, -, hm⟩ := t.exists_minimalFor V ((hcov 1).imp fun _ h ↦ h.1)
  have hmin {g : G} (hg : V g ⊆ V m) : V m ⊆ V g := by
    obtain ⟨j, hj, hjg⟩ := hcov g
    exact (hm hj (hjg.trans hg)).trans hjg
  -- right translation by `g⁻¹ * m` moves `V g` to `V m`, so every `V g` is minimal
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g₀ ↦ (hsub g₀).mono fun g hg ↦ ?_
  refine Subset.antisymm (fun y hy ↦ ?_) hg
  have h : V m ⊆ V (g₀ * (g⁻¹ * m)) := hmin fun x hx ↦ by
    simpa [V, mul_smul] using hg (show (g⁻¹ * m) • x ∈ V g₀ by simpa [V, mul_smul] using hx)
  simpa [V, mul_smul] using h (show m⁻¹ • g • y ∈ V m by simpa [V] using hy)

/-- If the inverse images of compact open sets under `g` are locally constant in `g`, then the
action is jointly continuous for the constructible topology. -/
private theorem continuous_smul_withConstructibleTopology_of_isLocallyConstant
    (h : ∀ U : Set X, IsOpen U → IsCompact U → IsLocallyConstant fun g : G ↦ (g • ·) ⁻¹' U) :
    Continuous fun p : G × WithConstructibleTopology X ↦
      (WithTopology.toTopology _ (p.1 • p.2.ofTopology) : WithConstructibleTopology X) := by
  have hclopen {U : Set X} (hUo : IsOpen U) (hUc : IsCompact U) :
      IsClopen {p : G × WithConstructibleTopology X | p.1 • p.2.ofTopology ∈ U} := by
    have hV (g : G) : IsClopen {y : WithConstructibleTopology X | g • y.ofTopology ∈ U} :=
      ((Homeomorph.smul g).isCompact_preimage.2 hUc).isClopen_preimage_ofTopology_of_isOpen
        (hUo.preimage (continuous_const_smul g))
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp ↦ ?_),
      isOpen_iff_mem_nhds.2 fun p hp ↦ ?_⟩
    · filter_upwards [prod_mem_nhds ((h U hUo hUc).eventually_eq p.1)
        ((hV p.1).compl.isOpen.mem_nhds hp)] with q hq hqU
      exact hq.2 (hq.1.subset hqU)
    · filter_upwards [prod_mem_nhds ((h U hUo hUc).eventually_eq p.1)
        ((hV p.1).isOpen.mem_nhds hp)] with q hq
      exact hq.1.symm.subset hq.2
  refine @Continuous.comp _ X _ _ (constructibleTopology X) _ _ _
    (WithTopology.continuous_toTopology _) (continuous_generateFrom_iff.2 fun U hU ↦ ?_)
  obtain ⟨hUo, hUc⟩ | ⟨hUcl, hUc⟩ := hU
  · exact (hclopen hUo hUc).isOpen
  · exact isClosed_compl_iff.1 (hclopen hUcl.isOpen_compl hUc).isClosed

variable (G X) in
/-- A jointly continuous action of a group with continuous inversion stays jointly continuous when
the space carries its constructible topology. -/
theorem continuous_smul_withConstructibleTopology [ContinuousInv G] :
    Continuous fun p : G × WithConstructibleTopology X ↦
      (WithTopology.toTopology _ (p.1 • p.2.ofTopology) : WithConstructibleTopology X) :=
  continuous_smul_withConstructibleTopology_of_isLocallyConstant fun _ ↦
    isLocallyConstant_preimage_smul

variable [CompactSpace G]

variable (G X) in
/-- A jointly continuous action of a compact group stays jointly continuous when the space carries
its constructible topology. The inversion of the group need not be continuous. -/
theorem continuous_smul_withConstructibleTopology_of_compactSpace :
    Continuous fun p : G × WithConstructibleTopology X ↦
      (WithTopology.toTopology _ (p.1 • p.2.ofTopology) : WithConstructibleTopology X) :=
  continuous_smul_withConstructibleTopology_of_isLocallyConstant fun _ ↦
    isLocallyConstant_preimage_smul_of_compactSpace

section SpectralSpace

variable (G X) [SpectralSpace X]

/-- The orbit relation of a compact group acting jointly continuously on a spectral space is
pro-constructible. -/
theorem isProConstructible_orbitRel :
    IsProConstructible {q : X × X | MulAction.orbitRel G X q.1 q.2} := by
  -- the graph of the relation is the range of a compact space in the constructible topology
  have hclosed : IsClosed (range fun p : G × WithConstructibleTopology X ↦
      ((WithTopology.toTopology _ (p.1 • p.2.ofTopology) : WithConstructibleTopology X), p.2)) :=
    (isCompact_range
      ((continuous_smul_withConstructibleTopology_of_compactSpace G X).prodMk
        continuous_snd)).isClosed
  have hfst : IsSpectralMap (Prod.fst : X × X → X) := isProperMap_fst_of_compactSpace.isSpectralMap
  have hsnd : IsSpectralMap (Prod.snd : X × X → X) := isProperMap_snd_of_compactSpace.isSpectralMap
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
  · rintro ⟨⟨g, y⟩, h₁, rfl⟩
    exact ⟨g, congrArg WithTopology.ofTopology h₁⟩

/-- The orbit space of a spectral space under a jointly continuous action of a compact group is
spectral. -/
theorem spectralSpace_quotient_orbitRel :
    SpectralSpace (Quotient (MulAction.orbitRel G X)) :=
  spectralSpace_quotient_of_isOpenMap (isProConstructible_orbitRel G X)
    (MulAction.isOpenMap_fst_orbitRel G X)

end SpectralSpace

section QuasiSeparatedSpace

variable (G) [QuasiSeparatedSpace X]

/-- The orbit relation of a compact group acting jointly continuously on a quasiseparated locally
spectral space is locally pro-constructible. -/
theorem isLocallyProConstructible_orbitRel_of_compactSpace (hX : IsLocallySpectralSpace X) :
    IsLocallyProConstructible {q : X × X | MulAction.orbitRel G X q.1 q.2} := by
  refine .of_forall fun W hWo hWs ↦ ?_
  have hWc : IsCompact W := isCompact_iff_compactSpace.mpr hWs.toCompactSpace
  have : CompactSpace W := hWs.toCompactSpace
  -- `S` is the saturation of the two projections of `W`; it is open and compact, hence spectral
  let K : Set X := Prod.fst '' W ∪ Prod.snd '' W
  have hKo : IsOpen K := (isOpenMap_fst W hWo).union (isOpenMap_snd W hWo)
  have hKc : IsCompact K := (hWc.image continuous_fst).union (hWc.image continuous_snd)
  let S : SubMulAction G X := SubMulAction.closure G K
  have hSo : IsOpen (S : Set X) := SubMulAction.isOpen_closure hKo
  have hSc : IsCompact (S : Set X) := by
    rw [SubMulAction.coe_closure_eq_iUnion_smul]
    simpa [← Set.iUnion_smul_set] using (isCompact_univ (X := G)).smul_set hKc
  have hSs : SpectralSpace S := spectralSpace_iff_isLocallySpectralSpace.2
    ⟨hSo.isOpenEmbedding_subtypeVal.isLocallySpectralSpace hX, isCompact_iff_compactSpace.1 hSc,
      hSo.isOpenEmbedding_subtypeVal.quasiSeparatedSpace⟩
  have hKS : K ⊆ S := SubMulAction.subset_closure
  let j : W → S × S := fun w ↦ (⟨w.val.1, hKS (.inl (mem_image_of_mem _ w.property))⟩,
    ⟨w.val.2, hKS (.inr (mem_image_of_mem _ w.property))⟩)
  have hj : IsOpenEmbedding j :=
    .of_comp j (hSo.isOpenEmbedding_subtypeVal.prodMap hSo.isOpenEmbedding_subtypeVal)
      hWo.isOpenEmbedding_subtypeVal
  have h := (isProConstructible_orbitRel G S).preimage hj.isSpectralMap
  rw [SubMulAction.orbitRel_of_subMul] at h
  exact h

/-- The orbit space of a quasiseparated locally spectral space under a jointly continuous action of
a compact group is locally spectral. -/
theorem isLocallySpectralSpace_quotient_orbitRel_of_compactSpace (hX : IsLocallySpectralSpace X) :
    IsLocallySpectralSpace (Quotient (MulAction.orbitRel G X)) :=
  isLocallySpectralSpace_quotient_of_isOpenMap hX
    (isLocallyProConstructible_orbitRel_of_compactSpace G hX) (MulAction.isOpenMap_fst_orbitRel G X)

variable (X) in
/-- The orbit space of a quasiseparated space under a jointly continuous action of a compact group
is quasiseparated. -/
theorem quasiSeparatedSpace_quotient_orbitRel_of_compactSpace :
    QuasiSeparatedSpace (Quotient (MulAction.orbitRel G X)) := by
  have hq : IsSpectralMap (Quotient.mk (MulAction.orbitRel G X)) :=
    MulAction.isProperMap_quotientMk_of_compactSpace.isSpectralMap
  refine ⟨fun U V hUo hUc hVo hVc ↦ ?_⟩
  rw [← image_preimage_eq (U ∩ V) Quotient.mk_surjective, preimage_inter]
  exact (QuasiSeparatedSpace.inter_isCompact _ _ (hUo.preimage hq.continuous)
    (hUc.preimage_of_isOpen hq hUo) (hVo.preimage hq.continuous)
    (hVc.preimage_of_isOpen hq hVo)).image hq.continuous

end QuasiSeparatedSpace

end TauCeti
