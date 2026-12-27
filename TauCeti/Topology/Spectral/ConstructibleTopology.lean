/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.WithTopology
import TauCeti.Topology.Algebra.MulAction.CompactOpen
import TauCeti.Topology.Spectral.PatchCriterion

/-!
# Maps, generic points and separation for the constructible topology

The constructible topology refines the given topology on a prespectral space. Spectral maps
are continuous for the constructible topologies, and every generic point of the closure of a
subset lies in its constructible closure. These facts let pro-constructible subspaces inherit
compactness and quasi-sobriety under their respective ambient hypotheses. On a spectral space the
constructible subsets are exactly the clopens of the constructible topology, and they form a
basis of it. On a T₀ prespectral space the constructible topology is totally separated, which
makes compact subsets of it closed.

## Main results

* `IsOpen.isOpen_constructibleTopology`: an open subset of a prespectral space is open for
  the constructible topology.
* `TauCeti.continuous_ofTopology_withConstructibleTopology`: the map from the constructible
  topology to the given topology of a prespectral space is continuous.
* `TopCat.ofConstructibleTopology`: the same map as a morphism of `TopCat`; it is bijective
  (`TopCat.ofConstructibleTopology_bijective`).
* `TauCeti.compactSpace_constructibleTopology`: on a compact, quasi-sober, quasi-separated
  prespectral space the constructible topology is compact.
* `IsSpectralMap.continuous_constructibleTopology`: a spectral map is continuous for the
  constructible topologies; `IsSpectralMap.continuous_withConstructibleTopology` is the same
  statement for the induced map between the `WithConstructibleTopology` type synonyms.
* `IsGenericPoint.mem_closure_constructibleTopology`: a generic point of the closure of a
  subset lies in its constructible closure, in any topological space.
* `TauCeti.isTopologicalBasis_constructibleTopology`: on a compact quasi-separated space the
  constructible subsets form a basis of the constructible topology.
* `TauCeti.isClopen_constructibleTopology_iff_isConstructible`: on a spectral space the clopen
  subsets of the constructible topology are exactly the constructible subsets.
* `Topology.IsConstructible.exists_finset_iUnion_eq_univ`: a cover of a spectral space by
  constructible subsets has a finite subcover.
* `PrespectralSpace.not_specializes_iff_exists_isOpen_isCompact`: `x` does not specialize to `y`
  if and only if some quasi-compact open subset contains `y` but not `x`.
* `IsCompact.eq_sInter_of_stableUnderGeneralization`: in a prespectral space, a quasi-compact
  subset stable under generalization is the intersection of the quasi-compact opens containing it.
* `IsCompact.isClopen_preimage_ofTopology_of_isOpen`: a quasi-compact open subset is clopen
  in `WithConstructibleTopology X`.
* `Ultrafilter.exists_forall_isOpen_isCompact_mem_iff_mem`: for an ultrafilter `F` on a spectral
  space there is a point which lies in a quasi-compact open subset exactly when that subset
  belongs to `F`; `Ultrafilter.exists_mem_forall_isOpen_isCompact_mem_iff_mem` is the version for
  an ultrafilter that contains a subset which is a spectral space.
* `TauCeti.isClosed_setOfPred_specializes_withConstructibleTopology`: on a prespectral space the
  specialization relation is closed in the square of the constructible topology.
* `WithConstructibleTopology.instTotallySeparatedSpace`: the constructible topology of a T₀
  prespectral space is totally separated, hence Hausdorff and totally disconnected. On a spectral
  space it is also compact (`compactSpace_withConstructibleTopology`), so it is profinite
  and hence spectral (`WithConstructibleTopology.instSpectralSpace`).
* `TauCeti.continuous_smul_withConstructibleTopology`,
  `TauCeti.continuous_smul_withConstructibleTopology_of_compactSpace`: a jointly continuous action
  on any space is jointly continuous for the constructible topology, if the group has a continuous
  inversion or is compact.

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, §3.
* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, §2 (the paragraph after
  Theorem 2.2).
-/

public section

open CategoryTheory Set Topology TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### The constructible topology refines the given topology -/

/-- On a prespectral space every open subset is open for the constructible topology: an open set
is a union of quasi-compact opens, and those belong to the defining subbasis. -/
theorem IsOpen.isOpen_constructibleTopology [PrespectralSpace X] {s : Set X} (hs : IsOpen s) :
    IsOpen[constructibleTopology X] s := by
  rw [(PrespectralSpace.isTopologicalBasis (X := X)).open_eq_sUnion' hs]
  refine @isOpen_sUnion X (constructibleTopology X) _ ?_
  rintro U ⟨⟨hUo, hUc⟩, -⟩
  exact hUc.isOpen_constructibleTopology_of_isOpen hUo

variable (X) in
/-- On a prespectral space the identity map from the constructible topology to the given topology
is continuous. -/
theorem TauCeti.continuous_ofTopology_withConstructibleTopology [PrespectralSpace X] :
    Continuous (WithTopology.ofTopology : WithConstructibleTopology X → X) :=
  continuous_def.2 fun _ hs ↦
    WithConstructibleTopology.isOpen_iff.2 hs.isOpen_constructibleTopology

/-- The identity map from the constructible topology to the given topology of a prespectral space,
as a morphism of `TopCat`. -/
def TopCat.ofConstructibleTopology (X : TopCat) [PrespectralSpace X] :
    TopCat.of (WithConstructibleTopology X) ⟶ X :=
  TopCat.ofHom ⟨WithTopology.ofTopology, TauCeti.continuous_ofTopology_withConstructibleTopology X⟩

/-- The underlying map of `TopCat.ofConstructibleTopology X` is `WithTopology.ofTopology`. -/
@[simp]
theorem TopCat.coe_ofConstructibleTopology (X : TopCat) [PrespectralSpace X] :
    ⇑X.ofConstructibleTopology = WithTopology.ofTopology :=
  (rfl)

/-- The map from the constructible topology to the given topology is bijective. -/
theorem TopCat.ofConstructibleTopology_bijective (X : TopCat) [PrespectralSpace X] :
    Function.Bijective X.ofConstructibleTopology := by
  rw [coe_ofConstructibleTopology]
  exact ⟨WithTopology.ofTopology_injective _, WithTopology.ofTopology_surjective _⟩

variable (X) in
/-- On a compact, quasi-sober, quasi-separated prespectral space (for instance a spectral space) the
constructible topology is compact. This is Mathlib's `compactSpace_withConstructibleTopology` for
the topology itself rather than for the type synonym `WithConstructibleTopology X`. -/
theorem TauCeti.compactSpace_constructibleTopology [CompactSpace X] [QuasiSober X]
    [PrespectralSpace X] [QuasiSeparatedSpace X] : @CompactSpace X (constructibleTopology X) :=
  @Function.Surjective.compactSpace _ _ _ (constructibleTopology X) _
    (WithTopology.continuous_ofTopology _) _ (WithTopology.ofTopology_surjective _)

/-- A spectral map is continuous for the constructible topologies: it pulls the defining subbasis
back into itself. -/
theorem IsSpectralMap.continuous_constructibleTopology {f : X → Y} (hf : IsSpectralMap f) :
    Continuous[constructibleTopology X, constructibleTopology Y] f := by
  refine continuous_generateFrom_iff.2 fun U hU ↦ ?_
  obtain ⟨hUo, hUc⟩ | ⟨hUcl, hUcc⟩ := hU
  · exact (hUc.preimage_of_isOpen hf hUo).isOpen_constructibleTopology_of_isOpen
      (hUo.preimage hf.continuous)
  · refine IsCompact.isOpen_constructibleTopology_of_isClosed ?_ (hUcl.preimage hf.continuous)
    rw [← Set.preimage_compl]
    exact hUcc.preimage_of_isOpen hf hUcl.isOpen_compl

/-- A spectral map induces a continuous map between the `WithConstructibleTopology` type
synonyms. -/
theorem IsSpectralMap.continuous_withConstructibleTopology {f : X → Y} (hf : IsSpectralMap f) :
    Continuous (WithTopology.toTopology (constructibleTopology Y) ∘ f ∘ WithTopology.ofTopology :
      WithConstructibleTopology X → WithConstructibleTopology Y) :=
  @Continuous.comp _ Y _ _ (constructibleTopology Y) _ _ _
    (WithTopology.continuous_toTopology _) <|
    @Continuous.comp _ X Y _ (constructibleTopology X) (constructibleTopology Y) _ _
      hf.continuous_constructibleTopology (WithTopology.continuous_ofTopology _)

/-- A spectral map from a Hausdorff space is continuous even when only the target
is given its constructible topology. -/
theorem IsSpectralMap.continuous_toTopology_constructibleTopology [T2Space X]
    {f : X → Y} (hf : IsSpectralMap f) :
    Continuous (WithTopology.toTopology (constructibleTopology Y) ∘ f) := by
  refine @Continuous.comp _ Y _ _ (constructibleTopology Y) _ _ _
    (WithTopology.continuous_toTopology _) ?_
  refine continuous_generateFrom_iff.2 fun U hU ↦ ?_
  obtain ⟨hUo, -⟩ | ⟨hUcl, hUc⟩ := hU
  · exact hUo.preimage hf.continuous
  · simpa only [preimage_compl, compl_compl] using
      (hUc.preimage_of_isOpen hf hUcl.isOpen_compl).isClosed.isOpen_compl

/-- Every generic point of the closure of a subset lies in its closure for the constructible
topology. -/
theorem IsGenericPoint.mem_closure_constructibleTopology {s : Set X} {η : X}
    (hη : IsGenericPoint η (closure s)) : η ∈ closure[constructibleTopology X] s := by
  -- A constructible basic neighborhood is a finite intersection of subbasic sets. The closed
  -- factors contain all of `closure s`; the intersection of the open factors must meet `s`.
  have hb := @isTopologicalBasis_of_subbasis X (constructibleTopology X)
    (constructibleTopologySubbasis X) rfl
  refine (@IsTopologicalBasis.mem_closure_iff X (constructibleTopology X) _ hb s η).2 ?_
  rintro _ ⟨F, ⟨hFfin, hFsub⟩, rfl⟩ hηF
  let O := {U ∈ F | IsOpen U}
  have hOfin : O.Finite := hFfin.subset fun _ hU ↦ hU.1
  have hOopen : IsOpen (⋂₀ O) := hOfin.isOpen_sInter fun _ hU ↦ hU.2
  have hηO : η ∈ ⋂₀ O := mem_sInter.2 fun U hU ↦ mem_sInter.1 hηF U hU.1
  obtain ⟨x, hxO, hxs⟩ := mem_closure_iff.1 hη.mem _ hOopen hηO
  refine ⟨x, mem_sInter.2 fun U hUF ↦ ?_, hxs⟩
  obtain ⟨hUopen, _⟩ | ⟨hUclosed, _⟩ := hFsub hUF
  · exact mem_sInter.1 hxO U ⟨hUF, hUopen⟩
  · exact (hη.mem_closed_set_iff hUclosed).1 (mem_sInter.1 hηF U hUF)
      (subset_closure hxs)

/-! ### Constructible subsets as clopens of the constructible topology -/

variable (X) in
/-- On a compact quasi-separated space the constructible subsets form a basis of the
constructible topology: they generate it and are stable under finite intersections. -/
theorem TauCeti.isTopologicalBasis_constructibleTopology [CompactSpace X]
    [QuasiSeparatedSpace X] :
    @IsTopologicalBasis X (constructibleTopology X) {s : Set X | IsConstructible s} :=
  @isTopologicalBasis_of_subbasis_of_finiteInter X (constructibleTopology X) _
    (constructibleTopology_eq_generateFrom_isConstructible X)
    ⟨IsConstructible.univ, fun _ hs _ ht ↦ hs.inter ht⟩

/-- On a compact quasi-separated space a constructible subset is clopen for the constructible
topology. -/
theorem Topology.IsConstructible.isClopen_constructibleTopology [CompactSpace X]
    [QuasiSeparatedSpace X] {s : Set X} (hs : IsConstructible s) :
    IsClopen[constructibleTopology X] s := by
  have hb := TauCeti.isTopologicalBasis_constructibleTopology X
  exact ⟨@IsClosed.mk X (constructibleTopology X) s
      (@IsTopologicalBasis.isOpen X (constructibleTopology X) _ _ hb hs.compl),
    @IsTopologicalBasis.isOpen X (constructibleTopology X) _ _ hb hs⟩

/-- On a compact, quasi-sober, quasi-separated prespectral space (for instance a spectral space)
the subsets that are clopen for the constructible topology are exactly the constructible subsets.
-/
theorem TauCeti.isClopen_constructibleTopology_iff_isConstructible [CompactSpace X]
    [QuasiSober X] [PrespectralSpace X] [QuasiSeparatedSpace X] {s : Set X} :
    IsClopen[constructibleTopology X] s ↔ IsConstructible s := by
  refine ⟨fun hs ↦ ?_, IsConstructible.isClopen_constructibleTopology⟩
  have hb : @IsTopologicalBasis X (constructibleTopology X)
      (range (Subtype.val : {s : Set X // IsConstructible s} → Set X)) := by
    simpa using TauCeti.isTopologicalBasis_constructibleTopology X
  have := TauCeti.compactSpace_constructibleTopology X
  obtain ⟨t, ht, rfl⟩ := @eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open X _
    (constructibleTopology X) Subtype.val hb s
    (@IsClosed.isCompact X (constructibleTopology X) s this hs.1) hs.2
  exact IsConstructible.biUnion ht fun i _ ↦ i.property

/-- **Finite subcovers by constructible sets.** A quasi-compact, quasi-separated, quasi-sober and
prespectral space, for instance a spectral space, which is covered by constructible subsets is
covered by finitely many of them. -/
theorem Topology.IsConstructible.exists_finset_iUnion_eq_univ [CompactSpace X]
    [QuasiSeparatedSpace X] [QuasiSober X] [PrespectralSpace X] {ι : Type*}
    {T : ι → Set X} (hT : ∀ i, IsConstructible (T i)) (h : ⋃ i, T i = univ) :
    ∃ t : Finset ι, ⋃ i ∈ t, T i = univ := by
  have := TauCeti.compactSpace_constructibleTopology X
  obtain ⟨t, ht⟩ := @IsCompact.elim_finite_subcover X (constructibleTopology X) _ _
    (@isCompact_univ X (constructibleTopology X) this) T
    (fun i ↦ (hT i).isClopen_constructibleTopology.2) h.ge
  exact ⟨t, univ_subset_iff.1 ht⟩

/-! ### Separation of the constructible topology -/

/-- In a prespectral space, `x` does not specialize to `y` if and only if some quasi-compact open
subset contains `y` but not `x`. -/
theorem PrespectralSpace.not_specializes_iff_exists_isOpen_isCompact [PrespectralSpace X]
    {x y : X} : ¬ x ⤳ y ↔ ∃ U : Set X, IsOpen U ∧ IsCompact U ∧ y ∈ U ∧ x ∉ U := by
  simp [PrespectralSpace.isTopologicalBasis.nhds_hasBasis.specializes_iff, and_assoc]

/-- In a prespectral space, a quasi-compact subset that is stable under generalization is the
intersection of the quasi-compact open subsets containing it. -/
theorem IsCompact.eq_sInter_of_stableUnderGeneralization [PrespectralSpace X] {s : Set X}
    (hs : IsCompact s) (hg : StableUnderGeneralization s) :
    s = ⋂₀ {U | IsOpen U ∧ IsCompact U ∧ s ⊆ U} := by
  refine Set.Subset.antisymm (subset_sInter fun _ hU ↦ hU.2.2) fun x hx ↦ ?_
  by_contra hxs
  -- Since `x ∉ s` and `s` is stable under generalization, `s` misses the closure of `{x}`. A
  -- quasi-compact open subset between `s` and the complement of that closure misses `x`.
  obtain ⟨U, hUc, hUo, hsU, hUx⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between hs
    isClosed_closure.isOpen_compl fun z hz hzx ↦ hxs (hg (specializes_iff_mem_closure.2 hzx) hz)
  exact hUx (mem_sInter.1 hx U ⟨hUo, hUc, hsU⟩) (subset_closure rfl)

/-- The preimage in `WithConstructibleTopology X` of a quasi-compact open subset of `X` is
clopen. -/
theorem IsCompact.isClopen_preimage_ofTopology_of_isOpen {s : Set X} (hs : IsCompact s)
    (ho : IsOpen s) :
    IsClopen (WithTopology.ofTopology ⁻¹' s : Set (WithConstructibleTopology X)) :=
  @IsClopen.preimage _ _ _ (constructibleTopology X) _
    (hs.isClopen_constructibleTopology_of_isOpen ho) _ (WithTopology.continuous_ofTopology _)

/-- **Ultrafilters converge in the constructible topology.** For an ultrafilter `F` on a compact,
quasi-sober, quasi-separated prespectral space (for instance a spectral space) there is a point `x`
which lies in a quasi-compact open subset `W` exactly when `W` belongs to `F`. -/
theorem Ultrafilter.exists_forall_isOpen_isCompact_mem_iff_mem [CompactSpace X] [QuasiSober X]
    [PrespectralSpace X] [QuasiSeparatedSpace X] (F : Ultrafilter X) :
    ∃ x, ∀ W : Set X, IsOpen W → IsCompact W → (x ∈ W ↔ W ∈ F) := by
  obtain ⟨x, -, hx⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_univ (X := WithConstructibleTopology X)) (F.map (WithTopology.toTopology _))
    (by simp)
  refine ⟨x.ofTopology, fun W hWo hWc ↦ ?_⟩
  have hW := hWc.isClopen_preimage_ofTopology_of_isOpen hWo
  refine ⟨fun h ↦ hx (hW.isOpen.mem_nhds h), fun h ↦ by_contra fun hxW ↦ ?_⟩
  exact Ultrafilter.compl_notMem_iff.mpr h (hx (hW.compl.isOpen.mem_nhds hxW))

/-- Let `V` be a subset of a topological space whose subspace topology is compact, quasi-sober,
quasi-separated and prespectral (for instance spectral). If an ultrafilter `F` contains `V`, there
is a point `x ∈ V` which lies in a quasi-compact open subset `W ⊆ V` of the ambient space exactly
when `W` belongs to `F`. -/
theorem Ultrafilter.exists_mem_forall_isOpen_isCompact_mem_iff_mem {V : Set X} [CompactSpace V]
    [QuasiSober V] [PrespectralSpace V] [QuasiSeparatedSpace V] (F : Ultrafilter X) (hF : V ∈ F) :
    ∃ x ∈ V, ∀ W ⊆ V, IsOpen W → IsCompact W → (x ∈ W ↔ W ∈ F) := by
  have hrange : Set.range (Subtype.val : V → X) ∈ F := by rwa [Subtype.range_coe]
  obtain ⟨x, hx⟩ := (F.comap Subtype.val_injective
    hrange).exists_forall_isOpen_isCompact_mem_iff_mem
  refine ⟨x, x.property, fun W hWV hWo hWc ↦ ?_⟩
  refine (hx _ (hWo.preimage continuous_subtypeVal)
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (by rwa [Subtype.range_coe]) |>.mpr hWc)).trans ?_
  rw [Ultrafilter.mem_comap, Subtype.image_preimage_coe, Set.inter_eq_right.mpr hWV]

variable (X) in
/-- On a prespectral space the specialization relation is closed in the square of the
constructible topology: `x` specializes to `y` exactly when every quasi-compact open set containing
`y` contains `x`, and quasi-compact open sets are clopen in the constructible topology. -/
theorem TauCeti.isClosed_setOfPred_specializes_withConstructibleTopology [PrespectralSpace X] :
    IsClosed {p : WithConstructibleTopology X × WithConstructibleTopology X |
      p.1.ofTopology ⤳ p.2.ofTopology} := by
  have : {p : WithConstructibleTopology X × WithConstructibleTopology X |
      p.1.ofTopology ⤳ p.2.ofTopology} =
      ⋂ U ∈ {U : Set X | IsOpen U ∧ IsCompact U},
        Prod.snd ⁻¹' (WithTopology.ofTopology ⁻¹' U)ᶜ ∪
          Prod.fst ⁻¹' (WithTopology.ofTopology ⁻¹' U) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_preimage,
      Set.mem_compl_iff]
    refine ⟨fun h U hU ↦ or_iff_not_imp_left.2 fun hp ↦ h.mem_open hU.1 (not_not.1 hp),
      fun h ↦ not_not.1 fun hn ↦ ?_⟩
    obtain ⟨U, hUo, hUc, hy, hx⟩ :=
      PrespectralSpace.not_specializes_iff_exists_isOpen_isCompact.1 hn
    exact (h U ⟨hUo, hUc⟩).elim (· hy) hx
  rw [this]
  refine isClosed_biInter fun U hU ↦ ?_
  have hU' := hU.2.isClopen_preimage_ofTopology_of_isOpen hU.1
  exact (hU'.compl.isClosed.preimage continuous_snd).union (hU'.isClosed.preimage continuous_fst)

/-- The constructible topology of a T₀ prespectral space is totally separated. Hence it is
Hausdorff (`TotallySeparatedSpace.t2Space`) and totally disconnected; on a spectral space it is
moreover compact (`compactSpace_withConstructibleTopology`), that is, profinite. -/
instance WithConstructibleTopology.instTotallySeparatedSpace [PrespectralSpace X] [T0Space X] :
    TotallySeparatedSpace (WithConstructibleTopology X) := by
  -- Distinct points are separated by a quasi-compact open subset, which is clopen for the
  -- constructible topology.
  refine totallySeparatedSpace_iff_exists_isClopen.2 fun x y hxy ↦ ?_
  obtain ⟨U, hUo, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ :=
    exists_isOpen_xor_mem ((WithTopology.ofTopology_injective _).ne hxy)
  · obtain ⟨V, hVo, hVc, hxV, hyV⟩ :=
      PrespectralSpace.not_specializes_iff_exists_isOpen_isCompact.1 (hUo.not_specializes hy hx)
    exact ⟨_, hVc.isClopen_preimage_ofTopology_of_isOpen hVo, hxV, hyV⟩
  · obtain ⟨V, hVo, hVc, hyV, hxV⟩ :=
      PrespectralSpace.not_specializes_iff_exists_isOpen_isCompact.1 (hUo.not_specializes hx hy)
    exact ⟨_, (hVc.isClopen_preimage_ofTopology_of_isOpen hVo).compl, hxV, fun h ↦ h hyV⟩

/-- The constructible topology of a spectral space is spectral. -/
instance WithConstructibleTopology.instSpectralSpace [SpectralSpace X] :
    SpectralSpace (WithConstructibleTopology X) :=
  TauCeti.spectralSpace_of_zeroDimensionalSpace _

namespace TauCeti

section ContinuousSMul

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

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
    IsOpen.isLocallyConstant_preimage_smul

variable (G X) in
/-- A jointly continuous action of a compact group stays jointly continuous when the space carries
its constructible topology. The inversion of the group need not be continuous. -/
theorem continuous_smul_withConstructibleTopology_of_compactSpace [CompactSpace G] :
    Continuous fun p : G × WithConstructibleTopology X ↦
      (WithTopology.toTopology _ (p.1 • p.2.ofTopology) : WithConstructibleTopology X) :=
  continuous_smul_withConstructibleTopology_of_isLocallyConstant fun _ ↦
    IsOpen.isLocallyConstant_preimage_smul_of_compactSpace

end ContinuousSMul

end TauCeti
