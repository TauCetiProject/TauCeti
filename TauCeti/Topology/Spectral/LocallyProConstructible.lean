/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Maps.LiftsSpecializationPairs
public import TauCeti.Topology.Spectral.LocallySpectral
public import TauCeti.Topology.Spectral.ProConstructible
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.Topology.Spectral.Limits.Basic

/-!
# Locally pro-constructible subsets

On a locally spectral space, pro-constructibility is tested on spectral open subspaces.
This local condition agrees with pro-constructibility on spectral spaces, but does not impose
compactness on a subset of a noncompact space.

Local pro-constructibility can be tested on an open cover. Singletons are locally
pro-constructible, locally pro-constructible subspaces of locally spectral spaces are again
locally spectral, and locally pro-constructible subsets pull back along locally spectral maps into
locally spectral spaces. For a locally pro-constructible subset of a product, coordinate slices at
points of a locally spectral factor remain locally pro-constructible, and each projection is
locally spectral as soon as the complementary factor is locally spectral. On a locally spectral
space, the closure of a locally pro-constructible subset is its set of specializations; in
particular, such a subset is closed exactly when it is stable under specialization. A discrete
locally pro-constructible subset of a quasi-compact subset of a locally spectral space is finite;
this is how the discrete fibres of a quasi-compact locally spectral map are seen to be finite.

The diagonal of a quasiseparated locally spectral space is locally pro-constructible, and two points
of such a space have disjoint neighbourhoods exactly when they have no common generalization.

A quasi-compact locally spectral map out of a locally spectral space carries locally
pro-constructible subsets to locally pro-constructible subsets. Here quasi-compactness is
expressed by Mathlib's `IsSpectralMap`: inverse images of compact opens are compact. Between
locally spectral spaces, such a map is closed exactly when it is a `SpecializingMap`. These are
the topological image and closedness criteria used in properness arguments in adic geometry.

## References

* R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*, (1.1.13).
* P. Scholze, *Étale cohomology of diamonds*, §2.
-/

public section

namespace TauCeti

open Set Topology TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s t : Set X}

/-- A subset is locally pro-constructible if its trace on every spectral open subspace is
pro-constructible. On locally spectral spaces these opens cover the space. -/
def IsLocallyProConstructible (s : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → SpectralSpace U →
    IsProConstructible ((Subtype.val : U → X) ⁻¹' s)

/-- Pro-constructible traces on every spectral open imply local pro-constructibility. -/
theorem IsLocallyProConstructible.of_forall
    (hs : ∀ U : Set X, IsOpen U → SpectralSpace U →
      IsProConstructible ((Subtype.val : U → X) ⁻¹' s)) :
    IsLocallyProConstructible s :=
  hs

/-- The trace of a locally pro-constructible subset on a spectral open is pro-constructible. -/
theorem IsLocallyProConstructible.isProConstructible_preimage
    (hs : IsLocallyProConstructible s) {U : Set X} (hU : IsOpen U) [SpectralSpace U] :
    IsProConstructible ((Subtype.val : U → X) ⁻¹' s) :=
  hs U hU inferInstance

/-- Pullback along an open embedding preserves local pro-constructibility. -/
theorem IsLocallyProConstructible.preimage_of_isOpenEmbedding {f : X → Y} {s : Set Y}
    (hs : IsLocallyProConstructible s) (hf : IsOpenEmbedding f) :
    IsLocallyProConstructible (f ⁻¹' s) := by
  intro U hU hUs
  have := hUs
  let g : U → Y := f ∘ Subtype.val
  have hg : IsOpenEmbedding g := hf.comp hU.isOpenEmbedding_subtypeVal
  let h := hg.isEmbedding.toHomeomorph
  have : CompactSpace (range g) := h.compactSpace
  have : SpectralSpace (range g) := h.symm.isOpenEmbedding.spectralSpace
  have htrace := hs.isProConstructible_preimage hg.isOpen_range
  convert htrace.preimage h.isOpenEmbedding.isSpectralMap using 1
  ext x
  simp [h, g]

/-- On a quasiseparated space, a pro-constructible subset is locally pro-constructible. -/
theorem IsProConstructible.isLocallyProConstructible [QuasiSeparatedSpace X]
    (hs : IsProConstructible s) : IsLocallyProConstructible s := by
  intro U hU hUs
  have := hUs
  exact hs.preimage hU.isOpenEmbedding_subtypeVal.isSpectralMap

/-- On a spectral space the local and global notions of pro-constructibility agree. -/
@[simp]
theorem isLocallyProConstructible_iff_isProConstructible [SpectralSpace X] :
    IsLocallyProConstructible s ↔ IsProConstructible s := by
  refine ⟨fun hs ↦ ?_, IsProConstructible.isLocallyProConstructible⟩
  have := spectralSpace_univ (X := X)
  have h := hs.isProConstructible_preimage (U := univ) isOpen_univ
  simpa using h.image (isOpen_univ.isOpenEmbedding_subtypeVal.isSpectralMap)

@[simp]
theorem isLocallyProConstructible_empty : IsLocallyProConstructible (∅ : Set X) := by
  intro U _ _
  simp

@[simp]
theorem isLocallyProConstructible_univ : IsLocallyProConstructible (univ : Set X) := by
  intro U _ _
  simp

/-- Every singleton is locally pro-constructible, without any ambient hypothesis. -/
@[simp]
theorem isLocallyProConstructible_singleton (x : X) : IsLocallyProConstructible ({x} : Set X) := by
  intro U _ hUs
  have := hUs
  exact (Set.subsingleton_singleton.preimage Subtype.val_injective).induction_on
    isProConstructible_empty isProConstructible_singleton

/-- Finite unions preserve local pro-constructibility. -/
theorem IsLocallyProConstructible.union (hs : IsLocallyProConstructible s)
    (ht : IsLocallyProConstructible t) : IsLocallyProConstructible (s ∪ t) := by
  intro U hU hUs
  exact (hs U hU hUs).union (ht U hU hUs)

/-- Intersections preserve local pro-constructibility. -/
theorem IsLocallyProConstructible.inter (hs : IsLocallyProConstructible s)
    (ht : IsLocallyProConstructible t) : IsLocallyProConstructible (s ∩ t) := by
  intro U hU hUs
  exact (hs U hU hUs).inter (ht U hU hUs)

/-- Arbitrary indexed intersections preserve local pro-constructibility. -/
theorem IsLocallyProConstructible.iInter {ι : Sort*} {f : ι → Set X}
    (hf : ∀ i, IsLocallyProConstructible (f i)) : IsLocallyProConstructible (⋂ i, f i) := by
  intro U hU hUs
  rw [preimage_iInter]
  exact IsProConstructible.iInter fun i ↦ hf i U hU hUs

/-- Bounded intersections preserve local pro-constructibility. -/
theorem IsLocallyProConstructible.biInter {ι : Sort*} {p : ι → Prop} {f : ∀ i, p i → Set X}
    (hf : ∀ i hi, IsLocallyProConstructible (f i hi)) :
    IsLocallyProConstructible (⋂ i, ⋂ hi, f i hi) :=
  .iInter fun i ↦ .iInter (hf i)

/-- Arbitrary intersections of a set of locally pro-constructible subsets are locally
pro-constructible. -/
theorem IsLocallyProConstructible.sInter {S : Set (Set X)}
    (hS : ∀ s ∈ S, IsLocallyProConstructible s) : IsLocallyProConstructible (⋂₀ S) := by
  rw [sInter_eq_iInter]
  exact .iInter fun s ↦ hS s.val s.property

/-- Finite indexed unions preserve local pro-constructibility. -/
theorem IsLocallyProConstructible.iUnion {ι : Type*} [Finite ι] {f : ι → Set X}
    (hf : ∀ i, IsLocallyProConstructible (f i)) : IsLocallyProConstructible (⋃ i, f i) := by
  intro U hU hUs
  rw [preimage_iUnion]
  exact IsProConstructible.iUnion fun i ↦ hf i U hU hUs

/-- Unions over a finite set preserve local pro-constructibility. -/
theorem _root_.Set.Finite.isLocallyProConstructible_biUnion {ι : Type*} {I : Set ι}
    {f : ι → Set X} (hI : I.Finite) (hf : ∀ i ∈ I, IsLocallyProConstructible (f i)) :
    IsLocallyProConstructible (⋃ i ∈ I, f i) := by
  intro U hU hUs
  simp only [preimage_iUnion]
  exact hI.isProConstructible_biUnion fun i hi ↦ hf i hi U hU hUs

/-- Local pro-constructibility can be tested on any open cover. -/
theorem IsLocallyProConstructible.of_isOpenCover {ι : Type*} {U : ι → Opens X}
    (hU : IsOpenCover U)
    (hs : ∀ i, IsLocallyProConstructible ((Subtype.val : U i → X) ⁻¹' s)) :
    IsLocallyProConstructible s := by
  intro V hVo hVs
  have := hVs
  have hcharts (x : V) : ∃ (i : ι) (W : Set X), W ⊆ V ∩ U i ∧ IsOpen W ∧
      x.val ∈ W ∧ SpectralSpace W := by
    obtain ⟨i, hxi⟩ := hU.exists_mem x.val
    obtain ⟨W, hWsub, hWo, hxW, -, hWs⟩ :=
      hVo.exists_spectralSpace_subset_inter hVs (U i).isOpen x.property hxi
    exact ⟨i, W, hWsub, hWo, hxW, hWs⟩
  choose i W hWsub hWo hxW hWs using hcharts
  let g (x : V) : W x → U (i x) := inclusion ((hWsub x).trans inter_subset_right)
  let e (x : V) : W x → V := inclusion ((hWsub x).trans inter_subset_left)
  have himage (x : V) : IsProConstructible (e x '' (Subtype.val ⁻¹' s)) := by
    have := hWs x
    have hg : IsOpenEmbedding (g x) :=
      .inclusion _ ((hWo x).preimage continuous_subtypeVal)
    have he : IsOpenEmbedding (e x) :=
      .inclusion _ ((hWo x).preimage continuous_subtypeVal)
    have hW : IsProConstructible ((Subtype.val : W x → X) ⁻¹' s) := by
      convert isLocallyProConstructible_iff_isProConstructible.mp
        ((hs (i x)).preimage_of_isOpenEmbedding hg) using 1
      ext y
      simp [g]
    exact hW.image he.isSpectralMap
  obtain ⟨T, hT⟩ := (isCompact_iff_compactSpace.mpr hVs.toCompactSpace).elim_finite_subcover
    W hWo (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩)
  have heq : (Subtype.val : V → X) ⁻¹' s =
      ⋃ x ∈ T, e x '' (Subtype.val ⁻¹' s) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hxT, hyW⟩ := mem_iUnion₂.mp (hT y.property)
      exact mem_iUnion₂.mpr ⟨x, hxT, ⟨⟨y.val, hyW⟩, hy, Subtype.ext rfl⟩⟩
    · intro hy
      obtain ⟨x, -, z, hz, rfl⟩ := mem_iUnion₂.mp hy
      simpa [e] using hz
  rw [heq]
  exact T.finite_toSet.isProConstructible_biUnion fun x _ ↦ himage x

/-- Local pro-constructibility is equivalent to local pro-constructibility on an open cover. -/
theorem IsLocallyProConstructible.iff_of_isOpenCover {ι : Type*} {U : ι → Opens X}
    (hU : IsOpenCover U) :
    IsLocallyProConstructible s ↔
      ∀ i, IsLocallyProConstructible ((Subtype.val : U i → X) ⁻¹' s) :=
  ⟨fun hs i ↦ hs.preimage_of_isOpenEmbedding (U i).isOpen.isOpenEmbedding_subtypeVal,
    of_isOpenCover hU⟩

/-- Pro-constructible traces on a quasiseparated open cover imply local pro-constructibility. -/
theorem IsLocallyProConstructible.of_isOpenCover_of_isProConstructible
    {ι : Type*} {U : ι → Opens X} (hU : IsOpenCover U) [∀ i, QuasiSeparatedSpace (U i)]
    (hs : ∀ i, IsProConstructible ((Subtype.val : U i → X) ⁻¹' s)) :
    IsLocallyProConstructible s :=
  .of_isOpenCover hU fun i ↦ (hs i).isLocallyProConstructible

/-- Closed subsets are locally pro-constructible, without any ambient separation hypothesis. -/
theorem _root_.IsClosed.isLocallyProConstructible (hs : IsClosed s) :
    IsLocallyProConstructible s := by
  intro U _ hUs
  have := hUs
  exact (hs.preimage continuous_subtypeVal).isProConstructible

/-- A locally pro-constructible subspace of a locally spectral space is locally spectral. -/
theorem IsLocallyProConstructible.isLocallySpectralSpace (hs : IsLocallyProConstructible s)
    (hX : IsLocallySpectralSpace X) : IsLocallySpectralSpace s := by
  refine isLocallySpectralSpace_iff.mpr fun x ↦ ?_
  obtain ⟨U, hUo, hxU, hUs⟩ := isLocallySpectralSpace_iff.mp hX x.val
  have := hUs
  refine ⟨Subtype.val ⁻¹' U, hUo.preimage continuous_subtypeVal, hxU, ?_⟩
  have hspec : SpectralSpace ((Subtype.val : U → X) ⁻¹' s) :=
    (hs.isProConstructible_preimage hUo).spectralSpace
  have hSU : SpectralSpace (s ∩ U : Set X) := by
    have hsub : s ∩ U ⊆ range (Subtype.val : U → X) := Subtype.range_coe.symm ▸ inter_subset_right
    have heq : (Subtype.val : U → X) ⁻¹' (s ∩ U) = (Subtype.val : U → X) ⁻¹' s := by
      ext y
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, y.property⟩⟩
    exact (IsEmbedding.subtypeVal.spectralSpace_preimage_iff hsub).mp (heq ▸ hspec)
  have hsub' : s ∩ U ⊆ range (Subtype.val : s → X) := Subtype.range_coe.symm ▸ inter_subset_left
  have heq' : (Subtype.val : s → X) ⁻¹' (s ∩ U) = (Subtype.val : s → X) ⁻¹' U := by
    ext y
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨y.property, h⟩⟩
  exact heq' ▸ (IsEmbedding.subtypeVal.spectralSpace_preimage_iff hsub').mpr hSU

/-- Locally pro-constructible subsets pull back along locally spectral maps into locally spectral
spaces. -/
theorem IsLocallyProConstructible.preimage {u : Set Y} (hu : IsLocallyProConstructible u)
    (hY : IsLocallySpectralSpace Y) {f : X → Y} (hf : IsLocallySpectralMap f) :
    IsLocallyProConstructible (f ⁻¹' u) := by
  intro U hUo hUs
  have := hUs
  have hcharts (x : U) : ∃ (V : Set Y) (W : Set X), IsOpen V ∧ SpectralSpace V ∧
      W ⊆ U ∩ f ⁻¹' V ∧ IsOpen W ∧ x.val ∈ W ∧ SpectralSpace W := by
    obtain ⟨V, hVo, hfxV, hVs⟩ := isLocallySpectralSpace_iff.mp hY (f x.val)
    obtain ⟨W, hWsub, hWo, hxW, -, hWs⟩ :=
      hUo.exists_spectralSpace_subset_inter hUs (hVo.preimage hf.continuous) x.property hfxV
    exact ⟨V, W, hVo, hVs, hWsub, hWo, hxW, hWs⟩
  choose V W hVo hVs hWsub hWo hxW hWs using hcharts
  let e (x : U) : W x → U := inclusion ((hWsub x).trans inter_subset_left)
  have himage (x : U) : IsProConstructible (e x '' (Subtype.val ⁻¹' (f ⁻¹' u))) := by
    have := hWs x
    have := hVs x
    have hWV : MapsTo f (W x) (V x) := fun y hy ↦ (hWsub x hy).2
    have hg : IsSpectralMap (hWV.restrict f (W x) (V x)) :=
      hf.isSpectralMap_restrict hWV (hWo x) (hVo x)
    have hW : IsProConstructible ((Subtype.val : W x → X) ⁻¹' (f ⁻¹' u)) := by
      convert (hu.isProConstructible_preimage (hVo x)).preimage hg using 1
      ext y
      simp
    have he : IsOpenEmbedding (e x) := .inclusion _ ((hWo x).preimage continuous_subtypeVal)
    exact hW.image he.isSpectralMap
  obtain ⟨T, hT⟩ := (isCompact_iff_compactSpace.mpr hUs.toCompactSpace).elim_finite_subcover
    W hWo (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩)
  have heq : (Subtype.val : U → X) ⁻¹' (f ⁻¹' u) =
      ⋃ x ∈ T, e x '' (Subtype.val ⁻¹' (f ⁻¹' u)) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hxT, hyW⟩ := mem_iUnion₂.mp (hT y.property)
      exact mem_iUnion₂.mpr ⟨x, hxT, ⟨⟨y.val, hyW⟩, hy, Subtype.ext rfl⟩⟩
    · intro hy
      obtain ⟨x, -, z, hz, rfl⟩ := mem_iUnion₂.mp hy
      simpa [e] using hz
  rw [heq]
  exact T.finite_toSet.isProConstructible_biUnion fun x _ ↦ himage x

/-- For a locally pro-constructible subset of `X × Y` with `Y` locally spectral, the first
projection is locally spectral. -/
theorem IsLocallyProConstructible.isLocallySpectralMap_fst {R : Set (X × Y)}
    (hR : IsLocallyProConstructible R) (hY : IsLocallySpectralSpace Y) :
    IsLocallySpectralMap (fun q : R ↦ q.val.1) := by
  have hcont : Continuous (fun q : R ↦ q.val.1) := continuous_fst.comp continuous_subtypeVal
  refine .of_isSpectralMap_restrict hcont fun U V hUV hUo hVo hUs hVs ↦ ?_
  rw [hUV.isSpectralMap_restrict_iff hcont.continuousOn hVo]
  intro K hKV hKo hKc
  refine (isCompact_iff_compactSpace.mpr hUs.toCompactSpace).inter_of_forall_exists fun q hqU ↦ ?_
  obtain ⟨W, hWo, hqW, hWs⟩ := isLocallySpectralSpace_iff.mp hY q.val.2
  have := hVs
  have := hWs
  let eVW := Homeomorph.Set.prod V W
  have : SpectralSpace (V ×ˢ W : Set (X × Y)) := spectralSpace_set_prod
  let P : Set (V ×ˢ W : Set (X × Y)) := Subtype.val ⁻¹' R
  have hP : IsProConstructible P := hR.isProConstructible_preimage (hVo.prod hWo)
  have : SpectralSpace P := hP.spectralSpace
  let O : Set R := Subtype.val ⁻¹' (V ×ˢ W)
  have hOo : IsOpen O := (hVo.prod hWo).preimage continuous_subtypeVal
  have hqO : q ∈ O := ⟨hUV hqU, hqW⟩
  let eOP : O ≃ₜ P := Homeomorph.Set.preimageValComm R (V ×ˢ W)
  have : SpectralSpace O := by
    have : CompactSpace O := eOP.symm.compactSpace
    exact eOP.isOpenEmbedding.spectralSpace
  obtain ⟨U', hU'sub, hU'o, hqU', hU'c, -⟩ :=
    hUo.exists_spectralSpace_subset_inter hUs hOo hqU hqO
  refine ⟨U', hU'sub.trans inter_subset_left, hU'o, hqU', ?_⟩
  have hOV : MapsTo (fun p : R ↦ p.val.1) O V := fun _ hp ↦ hp.1
  have hg : IsSpectralMap (hOV.restrict (fun p : R ↦ p.val.1) O V) := by
    have heOP (p : O) : ((eOP p : V ×ˢ W) : X × Y) = p.val.val :=
      congrArg (fun r ↦ r.val.val) (Homeomorph.Set.preimageValComm_apply R (V ×ˢ W) p)
    have hfactor : hOV.restrict (fun p : R ↦ p.val.1) O V =
        (Prod.fst : V × W → V) ∘ eVW ∘ (Subtype.val : P → V ×ˢ W) ∘ eOP := by
      funext p
      apply Subtype.ext
      simp only [MapsTo.val_restrict_apply, Function.comp_apply, eVW,
        Homeomorph.Set.prod_apply V W (eOP p).val, heOP]
    rw [hfactor]
    exact isProperMap_fst_of_compactSpace.isSpectralMap.comp
      (eVW.isProperMap.isSpectralMap.comp
        (hP.isSpectralMap_subtypeVal.comp eOP.isProperMap.isSpectralMap))
  have hOK : IsCompact (O ∩ (fun p : R ↦ p.val.1) ⁻¹' K) :=
    (hOV.isSpectralMap_restrict_iff hcont.continuousOn hVo).mp hg K hKV hKo hKc
  have heq : U' ∩ (fun p : R ↦ p.val.1) ⁻¹' K = U' ∩ (O ∩ (fun p : R ↦ p.val.1) ⁻¹' K) :=
    Set.ext fun p ↦ ⟨fun ⟨hpU', hpK⟩ ↦ ⟨hpU', (hU'sub hpU').2, hpK⟩,
      fun ⟨hpU', _, hpK⟩ ↦ ⟨hpU', hpK⟩⟩
  rw [heq]
  exact (isQuasiSeparated_iff_quasiSeparatedSpace O hOo).mpr inferInstance U' _
    (hU'sub.trans inter_subset_right) hU'o hU'c inter_subset_left (hOo.inter (hKo.preimage hcont))
    hOK

/-- For a locally pro-constructible subset of `X × Y` with `X` locally spectral, the second
projection is locally spectral. -/
theorem IsLocallyProConstructible.isLocallySpectralMap_snd {R : Set (X × Y)}
    (hR : IsLocallyProConstructible R) (hX : IsLocallySpectralSpace X) :
    IsLocallySpectralMap (fun q : R ↦ q.val.2) := by
  let R' : Set (Y × X) := Prod.swap ⁻¹' R
  have hR' : IsLocallyProConstructible R' :=
    hR.preimage_of_isOpenEmbedding (Homeomorph.prodComm Y X).isOpenEmbedding
  let e : R ≃ₜ R' := (Homeomorph.prodComm X Y).subtype fun _ ↦ by simp [R']
  have heq : (fun q : R ↦ q.val.2) = (fun q : R' ↦ q.val.1) ∘ e :=
    funext fun q ↦ by simp [e]
  rw [heq, e.isLocallySpectralMap_comp_iff]
  exact hR'.isLocallySpectralMap_fst hX

/-- The first projection from a product is locally spectral when the second factor is. -/
theorem isLocallySpectralMap_fst (hY : IsLocallySpectralSpace Y) :
    IsLocallySpectralMap (Prod.fst : X × Y → X) :=
  (Homeomorph.Set.univ (X × Y)).isLocallySpectralMap_comp_iff.mp
    (isLocallyProConstructible_univ.isLocallySpectralMap_fst hY)

/-- The second projection from a product is locally spectral when the first factor is. -/
theorem isLocallySpectralMap_snd (hX : IsLocallySpectralSpace X) :
    IsLocallySpectralMap (Prod.snd : X × Y → Y) :=
  (Homeomorph.Set.univ (X × Y)).isLocallySpectralMap_comp_iff.mp
    (isLocallyProConstructible_univ.isLocallySpectralMap_snd hX)

/-- The diagonal of a quasiseparated locally spectral space is locally pro-constructible. -/
theorem isLocallyProConstructible_diagonal [QuasiSeparatedSpace X]
    (hX : IsLocallySpectralSpace X) : IsLocallyProConstructible (diagonal X) := by
  have := hX.t0Space
  have := hX.prespectralSpace
  -- two points agree exactly when they lie in the same compact open subsets
  have heq : diagonal X = ⋂ (U : Set X) (_ : IsOpen U ∧ IsCompact U),
      (Prod.fst ⁻¹' U ∩ Prod.snd ⁻¹' U) ∪ (Prod.fst ⁻¹' Uᶜ ∩ Prod.snd ⁻¹' Uᶜ) := by
    ext ⟨x, y⟩
    simp only [mem_diagonal_iff, PrespectralSpace.isTopologicalBasis.eq_iff, mem_ofPred_eq,
      mem_iInter, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff, iff_iff_and_or_not_and_not]
  rw [heq]
  refine .biInter fun U ⟨hUo, hUc⟩ ↦ ?_
  have hU := (hUc.isProConstructible hUo).isLocallyProConstructible
  have hU' := hUo.isClosed_compl.isLocallyProConstructible
  have hfst := isLocallySpectralMap_fst (X := X) hX
  have hsnd := isLocallySpectralMap_snd (Y := X) hX
  exact ((hU.preimage hX hfst).inter (hU.preimage hX hsnd)).union
    ((hU'.preimage hX hfst).inter (hU'.preimage hX hsnd))

/-- Slicing a locally pro-constructible subset `R ⊆ X × Y` at a point `x : X` of a locally spectral
space `X` yields a locally pro-constructible subset `{y : Y | (x, y) ∈ R}` of `Y`, with no ambient
hypothesis on `Y`. -/
theorem IsLocallyProConstructible.preimage_prodMk_right {R : Set (X × Y)}
    (hR : IsLocallyProConstructible R) (hX : IsLocallySpectralSpace X) (x : X) :
    IsLocallyProConstructible ((fun y : Y ↦ (x, y)) ⁻¹' R) := by
  intro V hVo hVs
  obtain ⟨U, hUo, hxU, hUs⟩ := isLocallySpectralSpace_iff.mp hX x
  have := hUs
  have := hVs
  let eUV := Homeomorph.Set.prod U V
  have : SpectralSpace (U ×ˢ V : Set (X × Y)) := spectralSpace_set_prod
  have hg : IsSpectralMap (eUV.symm ∘ fun v : V ↦ ((⟨x, hxU⟩ : U), v)) :=
    eUV.symm.isProperMap.isSpectralMap.comp (isSpectralMap_prodMk_right (Y := V) (⟨x, hxU⟩ : U))
  convert (hR.isProConstructible_preimage (hUo.prod hVo)).preimage hg using 1
  ext v
  simp [eUV]

/-- Slicing a locally pro-constructible subset `R ⊆ X × Y` at a point `y : Y` of a locally spectral
space `Y` yields a locally pro-constructible subset `{x : X | (x, y) ∈ R}` of `X`, with no ambient
hypothesis on `X`. -/
theorem IsLocallyProConstructible.preimage_prodMk_left {R : Set (X × Y)}
    (hR : IsLocallyProConstructible R) (hY : IsLocallySpectralSpace Y) (y : Y) :
    IsLocallyProConstructible ((fun x : X ↦ (x, y)) ⁻¹' R) := by
  let R' : Set (Y × X) := Prod.swap ⁻¹' R
  have hR' : IsLocallyProConstructible R' :=
    hR.preimage_of_isOpenEmbedding (Homeomorph.prodComm Y X).isOpenEmbedding
  exact hR'.preimage_prodMk_right hY y

/-- The closure of a locally pro-constructible subset of a locally spectral space consists of
its specializations. -/
theorem IsLocallyProConstructible.closure_eq_setOfPred_specializes
    (hs : IsLocallyProConstructible s) (hX : IsLocallySpectralSpace X) :
    closure s = {y | ∃ x ∈ s, x ⤳ y} := by
  refine Subset.antisymm (fun y hy ↦ ?_) ?_
  · obtain ⟨U, hUo, hyU, hUs⟩ := isLocallySpectralSpace_iff.mp hX y
    have := hUs
    have hy' : (⟨y, hyU⟩ : U) ∈ closure ((Subtype.val : U → X) ⁻¹' s) := by
      rw [← hUo.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_eq_closure_preimage
        continuous_subtypeVal]
      exact hy
    rw [(hs.isProConstructible_preimage hUo).closure_eq_setOfPred_specializes] at hy'
    obtain ⟨x, hx, hxy⟩ := hy'
    exact ⟨x.val, hx, hxy.map continuous_subtypeVal⟩
  · rintro y ⟨x, hx, hxy⟩
    exact closure_mono (singleton_subset_iff.mpr hx) hxy.mem_closure

/-- Two points of a quasiseparated locally spectral space have disjoint neighbourhoods if and only
if they have no common generalization. -/
theorem IsLocallySpectralSpace.disjoint_nhds_nhds_iff [QuasiSeparatedSpace X]
    (hX : IsLocallySpectralSpace X) {x y : X} :
    Disjoint (𝓝 x) (𝓝 y) ↔ ∀ z, z ⤳ x → ¬ z ⤳ y := by
  refine ⟨fun h z hx hy ↦ (nhds_neBot (x := z)).ne (disjoint_self.1 (h.mono hx hy)), fun h ↦ ?_⟩
  have := hX.prespectralSpace
  have hy : y ∈ (closure {z | z ⤳ x})ᶜ := by
    rw [(isProConstructible_setOfPred_specializes x).isLocallyProConstructible
      |>.closure_eq_setOfPred_specializes hX]
    exact fun ⟨z, hx, hy⟩ ↦ h z hx hy
  obtain ⟨V, ⟨hVo, hVc⟩, hyV, hV⟩ := PrespectralSpace.isTopologicalBasis
    |>.exists_subset_of_mem_open hy isClosed_closure.isOpen_compl
  -- a point of the compact open `V` specializing to `x` would lie in the closure just avoided
  have hx : x ∉ closure V := by
    rw [(hVc.isProConstructible hVo).isLocallyProConstructible
      |>.closure_eq_setOfPred_specializes hX]
    exact fun ⟨z, hz, hx⟩ ↦ hV hz (subset_closure hx)
  exact Filter.disjoint_of_disjoint_of_mem (disjoint_compl_left.mono_right subset_closure)
    (isClosed_closure.isOpen_compl.mem_nhds hx) (hVo.mem_nhds hyV)

/-- A locally pro-constructible subset of a locally spectral space is closed exactly when it
is stable under specialization. -/
theorem IsLocallyProConstructible.isClosed_iff_stableUnderSpecialization
    (hs : IsLocallyProConstructible s) (hX : IsLocallySpectralSpace X) :
    IsClosed s ↔ StableUnderSpecialization s := by
  refine ⟨IsClosed.stableUnderSpecialization, fun hstable ↦ ?_⟩
  rw [← closure_subset_iff_isClosed, hs.closure_eq_setOfPred_specializes hX]
  rintro y ⟨x, hx, hxy⟩
  exact hstable hxy hx

/-- **A discrete locally pro-constructible subset of a quasi-compact subset is finite.** In a
locally spectral space, a locally pro-constructible subset `s` contained in a quasi-compact set
`K` and discrete in its subspace topology is finite: `K` is covered by finitely many spectral
opens, and the trace of `s` on each of them is a discrete pro-constructible subset of a spectral
space. -/
theorem IsLocallyProConstructible.finite (hs : IsLocallyProConstructible s)
    (hX : IsLocallySpectralSpace X) (hd : IsDiscrete s) {K : Set X} (hK : IsCompact K)
    (hsK : s ⊆ K) : s.Finite := by
  choose W hWo hxW hWs using isLocallySpectralSpace_iff.mp hX
  obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover W fun x _ ↦ (hWo x).mem_nhds (hxW x)
  refine (T.finite_toSet.biUnion (t := fun x ↦ W x ∩ s) fun x _ ↦ ?_).subset fun y hy ↦ ?_
  · -- the trace of `s` on the spectral open `W x`
    have := hWs x
    have hfin := (hs.isProConstructible_preimage (hWo x)).finite
      (hd.preimage continuous_subtypeVal.continuousOn Subtype.val_injective)
    rw [← Subtype.image_preimage_coe]
    exact hfin.image Subtype.val
  · obtain ⟨x, hxT, hyW⟩ := mem_iUnion₂.mp (hT (hsK hy))
    exact mem_iUnion₂.mpr ⟨x, hxT, hyW, hy⟩

/-- A quasi-compact locally spectral map out of a locally spectral space `X` carries locally
pro-constructible subsets to locally pro-constructible subsets. Quasi-compactness is expressed by
Mathlib's `IsSpectralMap`: compact open subsets have compact inverse images. No global compactness
or quasiseparatedness of `X`, or ambient hypothesis on `Y`, is assumed. -/
theorem IsLocallyProConstructible.image (hs : IsLocallyProConstructible s)
    (hX : IsLocallySpectralSpace X) {f : X → Y} (hf : IsLocallySpectralMap f)
    (hqc : IsSpectralMap f) : IsLocallyProConstructible (f '' s) := by
  intro V hVo hVs
  have := hVs
  let C : Set (Set X) := {U | IsOpen U ∧ SpectralSpace U ∧ U ⊆ f ⁻¹' V}
  have hcover : f ⁻¹' V ⊆ ⋃ U ∈ C, U := by
    intro x hx
    obtain ⟨U, ⟨hUo, hUs⟩, hxU, hUV⟩ := hX.isTopologicalBasis.exists_subset_of_mem_open
      hx (hVo.preimage hf.continuous)
    exact mem_iUnion₂.mpr ⟨U, ⟨hUo, hUs, hUV⟩, hxU⟩
  have hVc : IsCompact V := isCompact_iff_compactSpace.mpr hVs.toCompactSpace
  obtain ⟨T, hTC, hTf, hT⟩ :=
    (hqc.isCompact_preimage_of_isOpen hVo hVc).elim_finite_subcover_image (b := C) (c := id)
      (fun U hU ↦ hU.1) hcover
  let g (U : T) : U.val → V := MapsTo.restrict f U.val V (hTC U.property).2.2
  have himage (U : T) : IsProConstructible (g U '' (Subtype.val ⁻¹' s)) := by
    have := (hTC U.property).2.1
    exact (hs.isProConstructible_preimage (hTC U.property).1).image
      (hf.isSpectralMap_restrict (hTC U.property).2.2 (hTC U.property).1 hVo)
  have heq : (Subtype.val : V → Y) ⁻¹' (f '' s) =
      ⋃ U : T, g U '' (Subtype.val ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨x, hxs, hxy⟩
      obtain ⟨U, hUT, hxU⟩ := mem_iUnion₂.mp (hT (hxy ▸ y.property))
      exact mem_iUnion.mpr ⟨⟨U, hUT⟩, ⟨x, hxU⟩, hxs, Subtype.ext hxy⟩
    · intro hy
      obtain ⟨U, x, hxs, hxy⟩ := mem_iUnion.mp hy
      exact ⟨x, hxs, congrArg Subtype.val hxy⟩
  rw [heq]
  have := hTf.to_subtype
  exact IsProConstructible.iUnion himage

/-- A quasi-compact locally spectral map between locally spectral spaces is closed if and only
if it lifts specializations. This is the topological closedness criterion used in properness. -/
theorem IsLocallySpectralMap.isClosedMap_iff_specializingMap {f : X → Y}
    (hf : IsLocallySpectralMap f) (hX : IsLocallySpectralSpace X)
    (hY : IsLocallySpectralSpace Y) (hqc : IsSpectralMap f) :
    IsClosedMap f ↔ SpecializingMap f := by
  refine ⟨IsClosedMap.specializingMap, fun hspec s hs ↦ ?_⟩
  have himage := hs.isLocallyProConstructible.image hX hf hqc
  exact (himage.isClosed_iff_stableUnderSpecialization hY).mpr
    (hs.stableUnderSpecialization.image hspec)

/-- A quasi-compact locally spectral map between locally spectral spaces that lifts
specialization pairs is a quotient map. -/
theorem LiftsSpecializationPairs.isQuotientMap {f : X → Y} (h : LiftsSpecializationPairs f)
    (hX : IsLocallySpectralSpace X) (hY : IsLocallySpectralSpace Y)
    (hf : IsLocallySpectralMap f) (hqc : IsSpectralMap f) : IsQuotientMap f := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨h.surjective, fun s ↦ ⟨fun hs ↦ hs.preimage hf.continuous, fun hs ↦ ?_⟩⟩
  have himage := hs.isLocallyProConstructible.image hX hf hqc
  rw [image_preimage_eq s h.surjective] at himage
  refine (himage.isClosed_iff_stableUnderSpecialization hY).mpr ?_
  intro y y' hy hy'
  obtain ⟨x, x', hx, rfl, rfl⟩ := liftsSpecializationPairs_iff.mp h hy
  exact hs.stableUnderSpecialization hx hy'

end TauCeti
