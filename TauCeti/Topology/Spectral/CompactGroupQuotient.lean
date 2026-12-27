/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.ConstructibleTopology
public import TauCeti.Topology.Spectral.Quotient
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
because for every compact open `U ⊆ X` the set `g⁻¹ • U` is locally constant in `g`
(`IsOpen.isLocallyConstant_preimage_smul_of_compactSpace`); this is
`TauCeti.continuous_smul_withConstructibleTopology_of_compactSpace`.

When `X` is spectral, the constructible topology is compact and Hausdorff, so the orbit relation is
pro-constructible. The locally spectral case follows, since every compact open set lies in a
`G`-stable one.

For any continuous action of a compact group the orbit map is proper
(`MulAction.isProperMap_quotientMk_of_compactSpace`), hence spectral (`IsProperMap.isSpectralMap`),
and generalizing (`TauCeti.MulAction.generalizingMap_quotientMk_of_compactSpace`). In particular,
the orbit space of a quasiseparated space is quasiseparated
(`MulAction.quasiSeparatedSpace_quotient_orbitRel_of_compactSpace`).
The `G`-stable compact open subsets of `X` are the inverse images of compact open subsets of the
orbit space (`IsOpen.existsUnique_isOpen_isCompact_preimage_quotientMk_orbitRel_eq`).

## Main results

* `TauCeti.isProConstructible_orbitRel`, `TauCeti.spectralSpace_quotient_orbitRel`: for compact `G`
  and spectral `X`, the orbit relation is pro-constructible and the orbit space is spectral.
* `TauCeti.isLocallyProConstructible_orbitRel_of_compactSpace`,
  `TauCeti.isLocallySpectralSpace_quotient_orbitRel_of_compactSpace`: the versions for a
  quasiseparated locally spectral space `X`.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, §2, Lemmas 2.9 and 2.10.
-/

public section

open Set Topology TopologicalSpace
open scoped Pointwise

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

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

end QuasiSeparatedSpace

end TauCeti
