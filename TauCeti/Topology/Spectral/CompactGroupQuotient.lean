/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.Topology.Spectral.ConstructibleTopology
public import TauCeti.Topology.Spectral.Quotient
import Mathlib.Topology.WithTopology
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Spectral.Limits.Basic

/-!
# Orbit spaces of spectral spaces under compact groups

Let a compact topological group `G` act jointly continuously on a spectral space `X`. Then the orbit
space is spectral, and the orbit map is generalizing. More generally, if `X` is locally spectral and
quasiseparated, then so is the orbit space. This applies in particular to profinite `G`.

The main point is that the action stays jointly continuous for the constructible topology of `X`,
because by compactness `g⁻¹ • U` stays inside `g₀⁻¹ • U` for `g` near `g₀`, for every compact open
`U ⊆ X`. When `X` is
spectral, this topology is compact and Hausdorff, so the orbit relation is pro-constructible. The
locally spectral case follows, since every compact open set lies in a `G`-stable one.

For any continuous action of a compact group the orbit map is proper
(`MulAction.isProperMap_quotientMk_of_compactSpace`), hence spectral (`IsProperMap.isSpectralMap`).
The `G`-stable compact open subsets of `X` are the inverse images of compact open subsets of the
orbit space (`IsOpen.existsUnique_isOpen_isCompact_preimage_quotientMk_orbitRel_eq`).

## Main results

* `TauCeti.continuous_smul_withConstructibleTopology`: a jointly continuous action of a
  group on a prespectral space is jointly continuous for the constructible topology.
* `TauCeti.isProConstructible_orbitRel`, `TauCeti.spectralSpace_quotient_orbitRel`: for compact `G`
  and spectral `X`, the orbit relation is pro-constructible and the orbit space is spectral.
* `TauCeti.isLocallyProConstructible_orbitRel_of_compactSpace`,
  `TauCeti.isLocallySpectralSpace_quotient_orbitRel_of_compactSpace`,
  `TauCeti.quasiSeparatedSpace_quotient_orbitRel_of_compactSpace`: the versions for a
  quasiseparated locally spectral space `X`.
* `TauCeti.generalizingMap_quotientMk_orbitRel_of_compactSpace`: the orbit map is generalizing.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, §2, Lemmas 2.9 and 2.10.
-/

public section

open Set Topology TopologicalSpace
open scoped Pointwise

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- For a jointly continuous action on a prespectral space, membership of `g • y` in a compact open
set is a clopen condition on `(g, y)`, where `y` varies in the constructible topology. -/
private theorem isClopen_setOf_smul_ofTopology_mem [PrespectralSpace X] {U : Set X}
    (hUo : IsOpen U) (hUc : IsCompact U) :
    IsClopen {p : G × WithConstructibleTopology X | p.1 • p.2.ofTopology ∈ U} := by
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp ↦ ?_), hUo.preimage
    (continuous_fst.smul ((continuous_ofTopology_withConstructibleTopology X).comp continuous_snd))⟩
  -- for `g` near `p.1`, the translate `g⁻¹ • U` stays inside the open set `p.1⁻¹ • U`
  have hN : ∀ᶠ g in 𝓝 p.1, ∀ x ∈ U, p.1 • g⁻¹ • x ∈ U :=
    hUc.eventually_forall_of_forall_eventually fun x hx ↦
      ((continuous_fst.inv.smul continuous_snd).const_smul p.1).continuousAt.preimage_mem_nhds
        (hUo.mem_nhds (by simpa using hx))
  have hV : IsClopen {y : WithConstructibleTopology X | p.1 • y.ofTopology ∈ U} :=
    ((Homeomorph.smul p.1).isCompact_preimage.2 hUc).isClopen_preimage_ofTopology_of_isOpen
      (hUo.preimage (continuous_const_smul p.1))
  filter_upwards [prod_mem_nhds hN (hV.compl.isOpen.mem_nhds hp)] with q hq hqU
  exact hq.2 (by simpa using hq.1 _ hqU)

variable (G X) in
/-- A jointly continuous action of a group with continuous inversion on a prespectral space
stays jointly continuous when the space carries its constructible topology. -/
theorem continuous_smul_withConstructibleTopology [PrespectralSpace X] :
    Continuous fun p : G × WithConstructibleTopology X ↦
      (WithTopology.toTopology _ (p.1 • p.2.ofTopology) : WithConstructibleTopology X) := by
  refine @Continuous.comp _ X _ _ (constructibleTopology X) _ _ _
    (WithTopology.continuous_toTopology _) (continuous_generateFrom_iff.2 fun U hU ↦ ?_)
  obtain ⟨hUo, hUc⟩ | ⟨hUcl, hUc⟩ := hU
  · exact (isClopen_setOf_smul_ofTopology_mem hUo hUc).isOpen
  · exact isClosed_compl_iff.1 (isClopen_setOf_smul_ofTopology_mem hUcl.isOpen_compl hUc).isClosed

variable (G X) in
omit [TopologicalSpace G] [ContinuousInv G] [ContinuousSMul G X] in
/-- The first projection from the graph of the orbit relation is open. -/
private theorem isOpenMap_fst_orbitRel [ContinuousConstSMul G X] :
    IsOpenMap fun q : {q : X × X // MulAction.orbitRel G X q.1 q.2} ↦ q.val.1 :=
  (MulAction.orbitRel G X).isOpenMap_quotientMk_iff.mp
    MulAction.isOpenQuotientMap_quotientMk.isOpenMap

variable [CompactSpace G]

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
      ((continuous_smul_withConstructibleTopology G X).prodMk continuous_snd)).isClosed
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
  spectralSpace_quotient_of_isOpenMap (isProConstructible_orbitRel G X) (isOpenMap_fst_orbitRel G X)

end SpectralSpace

section IsLocallySpectralSpace

variable (G) [QuasiSeparatedSpace X]

/-- The orbit relation of a compact group acting jointly continuously on a quasiseparated locally
spectral space is locally pro-constructible. -/
theorem isLocallyProConstructible_orbitRel_of_compactSpace (hX : IsLocallySpectralSpace X) :
    IsLocallyProConstructible {q : X × X | MulAction.orbitRel G X q.1 q.2} := by
  refine .of_forall fun W hWo hWs ↦ ?_
  have hWc : IsCompact W := isCompact_iff_compactSpace.mpr hWs.toCompactSpace
  -- `S` is the saturation of the two projections of `W`; it is open and compact, hence spectral
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk _
  let K : Set X := Prod.fst '' W ∪ Prod.snd '' W
  have hKo : IsOpen K := (isOpenMap_fst W hWo).union (isOpenMap_snd W hWo)
  have hKc : IsCompact K := (hWc.image continuous_fst).union (hWc.image continuous_snd)
  let S : SubMulAction G X :=
    { carrier := π ⁻¹' (π '' K)
      smul_mem' := fun g x hx ↦ by
        have hgx : π (g • x) = π x := Quotient.sound (MulAction.mem_orbit x g)
        rwa [mem_preimage, hgx] }
  have hSo : IsOpen (S : Set X) :=
    (MulAction.isOpenQuotientMap_quotientMk.isOpenMap K hKo).preimage continuous_quotient_mk'
  have hSc : IsCompact (S : Set X) :=
    MulAction.isProperMap_quotientMk_of_compactSpace.isCompact_preimage
      (hKc.image continuous_quotient_mk')
  have hSs : SpectralSpace S := spectralSpace_iff_isLocallySpectralSpace.2
    ⟨hSo.isOpenEmbedding_subtypeVal.isLocallySpectralSpace hX, isCompact_iff_compactSpace.1 hSc,
      hSo.isOpenEmbedding_subtypeVal.quasiSeparatedSpace⟩
  have hKS : K ⊆ S := subset_preimage_image π K
  let j : W → S × S := fun w ↦ (⟨w.val.1, hKS (.inl (mem_image_of_mem _ w.property))⟩,
    ⟨w.val.2, hKS (.inr (mem_image_of_mem _ w.property))⟩)
  have hj : IsOpenEmbedding j :=
    .of_comp j (hSo.isOpenEmbedding_subtypeVal.prodMap hSo.isOpenEmbedding_subtypeVal)
      hWo.isOpenEmbedding_subtypeVal
  have h := (isProConstructible_orbitRel G S).isLocallyProConstructible.preimage_of_isOpenEmbedding
    hj
  rw [SubMulAction.orbitRel_of_subMul] at h
  exact isLocallyProConstructible_iff_isProConstructible.1 h

/-- The orbit space of a quasiseparated locally spectral space under a jointly continuous action of
a compact group is locally spectral. -/
theorem isLocallySpectralSpace_quotient_orbitRel_of_compactSpace (hX : IsLocallySpectralSpace X) :
    IsLocallySpectralSpace (Quotient (MulAction.orbitRel G X)) :=
  isLocallySpectralSpace_quotient_of_isOpenMap hX
    (isLocallyProConstructible_orbitRel_of_compactSpace G hX) (isOpenMap_fst_orbitRel G X)

/-- The orbit space of a quasiseparated locally spectral space under a jointly continuous action of
a compact group is quasiseparated. -/
theorem quasiSeparatedSpace_quotient_orbitRel_of_compactSpace (hX : IsLocallySpectralSpace X) :
    QuasiSeparatedSpace (Quotient (MulAction.orbitRel G X)) :=
  quasiSeparatedSpace_quotient_of_isOpenMap hX
    (isLocallyProConstructible_orbitRel_of_compactSpace G hX) (isOpenMap_fst_orbitRel G X)

/-- The orbit map of a quasiseparated locally spectral space under a jointly continuous action of a
compact group is generalizing. -/
theorem generalizingMap_quotientMk_orbitRel_of_compactSpace (hX : IsLocallySpectralSpace X) :
    GeneralizingMap (Quotient.mk (MulAction.orbitRel G X)) :=
  have hR := isLocallyProConstructible_orbitRel_of_compactSpace G hX
  generalizingMap_quotientMk hX hR
    (generalizingMap_fst_of_isOpenMap hX hR (isOpenMap_fst_orbitRel G X))

end IsLocallySpectralSpace

end TauCeti
