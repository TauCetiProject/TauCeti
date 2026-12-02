/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homeomorph.PreservingSet
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.DenseEmbedding
import TauCeti.Topology.Continuum

/-!
# Extension across finite punctures

A puncture with a basis of connected deleted neighbourhoods has a unique limiting image
under a homeomorphism of the complement. The argument applies uniformly to families with
compact connected parameter space.

Restriction identifies the marked-set stabilizer with the homeomorphisms of the complement.
This lets a homeomorphism of the complement induce a permutation of the punctures.

In a connected space the complement of such a finite set of punctures is connected
(`TauCeti.HasConnectedPunctureBasis.isConnected_compl`).
-/

public section

open Filter Set Topology
open scoped Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {P : Set X}

/-- A basis of compact neighbourhoods with nonempty connected deleted neighbourhoods. -/
def HasConnectedPunctureBasis (P : Set X) : Prop :=
  ∀ p ∈ P, (𝓝 p).HasBasis
    (fun U : Set X ↦ U ∈ 𝓝 p ∧ IsCompact U ∧ IsConnected (U \ {p})) id

/-- Characterization of a connected puncture basis by the neighbourhood bases at its points. -/
theorem hasConnectedPunctureBasis_iff :
    HasConnectedPunctureBasis P ↔ ∀ p ∈ P, (𝓝 p).HasBasis
      (fun U : Set X ↦ U ∈ 𝓝 p ∧ IsCompact U ∧ IsConnected (U \ {p})) id :=
  Iff.rfl

/-- The neighbourhood basis supplied at a marked point. -/
theorem HasConnectedPunctureBasis.hasBasis (hloc : HasConnectedPunctureBasis P)
    {p : X} (hp : p ∈ P) :
    (𝓝 p).HasBasis (fun U : Set X ↦ U ∈ 𝓝 p ∧ IsCompact U ∧ IsConnected (U \ {p})) id :=
  hasConnectedPunctureBasis_iff.1 hloc p hp

private theorem hasBasis_compl_punctures [T1Space X] (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) {p : X} (hp : p ∈ P) :
    (𝓝 p).HasBasis (fun U : Set X ↦ U ∈ 𝓝 p ∧ IsConnected (U ∩ Pᶜ)) id := by
  obtain ⟨V, hV, hVp⟩ := nhds_inter_eq_singleton_of_mem_discrete hP.isDiscrete hp
  refine ((hloc.hasBasis hp).restrict_subset hV).to_hasBasis ?_ ?_
  · intro U hU
    refine ⟨U, ⟨hU.1.1, ?_⟩, Subset.rfl⟩
    convert hU.1.2.2 using 1
    ext x
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, mem_singleton_iff]
    refine and_congr_right fun hx ↦ not_congr ?_
    rw [← mem_singleton_iff, ← hVp]
    exact ⟨fun h ↦ ⟨hU.2 hx, h⟩, And.right⟩
  · intro U hU
    exact (((hloc.hasBasis hp).restrict_subset hV).mem_iff.1 hU.1)

private theorem isConnected_puncture_domain {A : Type*} [TopologicalSpace A] [ConnectedSpace A]
    {U : Set X} (hU : IsConnected (U ∩ Pᶜ)) :
    IsConnected (univ ×ˢ ((Subtype.val : (Pᶜ : Set X) → X) ⁻¹' U) : Set (A × (Pᶜ : Set X))) := by
  apply isConnected_univ.prod
  have himage : (Subtype.val : (Pᶜ : Set X) → X) '' (Subtype.val ⁻¹' U) = U ∩ Pᶜ := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe]
  exact ⟨image_nonempty.1 (himage ▸ hU.nonempty),
    IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 (himage ▸ hU.isPreconnected)⟩

/-- The complement of a finite puncture set with connected deleted neighbourhoods is dense. -/
theorem HasConnectedPunctureBasis.dense_compl [T1Space X]
    (hloc : HasConnectedPunctureBasis P) (hP : P.Finite) : Dense Pᶜ := by
  intro p
  by_cases hp : p ∈ P
  · refine mem_closure_iff.2 fun U hU hpU ↦ ?_
    obtain ⟨V, hV, hVU⟩ := (hasBasis_compl_punctures hP hloc hp).mem_iff.1 (hU.mem_nhds hpU)
    exact hV.2.nonempty.mono (inter_subset_inter_left _ hVU)
  · exact subset_closure hp

/-- **The complement of finitely many punctures is preconnected.** In a preconnected space, a
finite set `P` whose points have connected deleted neighbourhoods has preconnected complement:
near each puncture the complement is connected, so a separation of `Pᶜ` extends across the
punctures to a separation of the whole space. -/
theorem HasConnectedPunctureBasis.isPreconnected_compl [T1Space X] [PreconnectedSpace X]
    (hloc : HasConnectedPunctureBasis P) (hP : P.Finite) : IsPreconnected Pᶜ := by
  have hU : ∀ p ∈ P, ∃ U ∈ 𝓝 p, U ∩ P ⊆ {p} ∧ IsConnected (U ∩ Pᶜ) := by
    intro p hp
    obtain ⟨V, hV, hVp⟩ := nhds_inter_eq_singleton_of_mem_discrete hP.isDiscrete hp
    obtain ⟨U, ⟨hUn, hUc⟩, hUV⟩ := (hasBasis_compl_punctures hP hloc hp).mem_iff.1 hV
    exact ⟨U, hUn, hVp ▸ inter_subset_inter_left _ hUV, hUc⟩
  choose! U hUn hUP hUc using hU
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hsuv huv
  -- Each connected trace `U p ∩ Pᶜ` lies on one side of the separation.
  have hside (p : X) (hp : p ∈ P) : U p ∩ Pᶜ ⊆ u ∨ U p ∩ Pᶜ ⊆ v :=
    isPreconnected_iff_subset_of_disjoint.1 (hUc p hp).isPreconnected u v hu hv
      (inter_subset_right.trans hsuv)
      (subset_empty_iff.1 (huv ▸ inter_subset_inter_left _ inter_subset_right))
  -- Extend each side across the punctures whose traces it contains.
  let ext (w : Set X) : Set X := (w \ P) ∪ ⋃ p ∈ {p ∈ P | U p ∩ Pᶜ ⊆ w}, interior (U p)
  have hext_open (w : Set X) (hw : IsOpen w) : IsOpen (ext w) :=
    (hw.sdiff hP.isClosed).union (isOpen_biUnion fun _ _ ↦ isOpen_interior)
  have hext_compl (w : Set X) : ext w ∩ Pᶜ ⊆ w := by
    rintro y ⟨hy | hy, hyP⟩
    · exact hy.1
    · simp only [mem_iUnion, exists_prop, mem_ofPred_eq] at hy
      obtain ⟨p, ⟨-, hpw⟩, hyp⟩ := hy
      exact hpw ⟨interior_subset hyp, hyP⟩
  have hext_mem (w : Set X) {y : X} (hyP : y ∈ P) (hy : y ∈ ext w) : U y ∩ Pᶜ ⊆ w := by
    rcases hy with hy | hy
    · exact absurd hyP hy.2
    · simp only [mem_iUnion, exists_prop, mem_ofPred_eq] at hy
      obtain ⟨p, ⟨hp, hpw⟩, hyp⟩ := hy
      obtain rfl : y = p := hUP p hp ⟨interior_subset hyp, hyP⟩
      exact hpw
  have hcover : (univ : Set X) ⊆ ext u ∪ ext v := by
    intro y _
    by_cases hyP : y ∈ P
    · have hy : y ∈ interior (U y) := mem_interior_iff_mem_nhds.2 (hUn y hyP)
      rcases hside y hyP with h | h
      · exact Or.inl (Or.inr (mem_biUnion (x := y) ⟨hyP, h⟩ hy))
      · exact Or.inr (Or.inr (mem_biUnion (x := y) ⟨hyP, h⟩ hy))
    · rcases hsuv hyP with h | h
      · exact Or.inl (Or.inl ⟨h, hyP⟩)
      · exact Or.inr (Or.inl ⟨h, hyP⟩)
  have hdisj : (univ : Set X) ∩ (ext u ∩ ext v) = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy ↦ ?_
    obtain ⟨-, hyu, hyv⟩ := hy
    by_cases hyP : y ∈ P
    · obtain ⟨z, hz⟩ := (hUc y hyP).nonempty
      exact (eq_empty_iff_forall_notMem.1 huv) z
        ⟨hz.2, hext_mem u hyP hyu hz, hext_mem v hyP hyv hz⟩
    · exact (eq_empty_iff_forall_notMem.1 huv) y
        ⟨hyP, hext_compl u ⟨hyu, hyP⟩, hext_compl v ⟨hyv, hyP⟩⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ _ _
      (hext_open u hu) (hext_open v hv) hcover hdisj with h | h
  · exact Or.inl fun y hy ↦ hext_compl u ⟨h (mem_univ y), hy⟩
  · exact Or.inr fun y hy ↦ hext_compl v ⟨h (mem_univ y), hy⟩

/-- **The complement of finitely many punctures is connected.** In a connected space, a finite
set `P` whose points have connected deleted neighbourhoods has connected complement. -/
theorem HasConnectedPunctureBasis.isConnected_compl [T1Space X] [ConnectedSpace X]
    (hloc : HasConnectedPunctureBasis P) (hP : P.Finite) : IsConnected Pᶜ :=
  ⟨(hloc.dense_compl hP).nonempty, hloc.isPreconnected_compl hP⟩

section Compact

variable [CompactSpace X] [T2Space X] {A : Type*} [TopologicalSpace A] [CompactSpace A]
  [ConnectedSpace A]

omit [ConnectedSpace A] in
private theorem avoid_complement_point (hP : P.Finite)
    (F : (A × (Pᶜ : Set X)) ≃ₜ (A × (Pᶜ : Set X))) {p y : X}
    (hp : p ∈ P) (hyP : y ∉ P) {ι : Type*} {b : ι → Set X}
    (hb : (𝓝 p).HasBasis (fun _ : ι ↦ True) b) :
    ∃ k, y ∉ closure
      (((fun z : A × (Pᶜ : Set X) ↦ z.2.val) ∘ F) ''
        ((fun z : A × (Pᶜ : Set X) ↦ z.2.val) ⁻¹' b k)) := by
  let π : A × (Pᶜ : Set X) → X := fun z ↦ z.2.val
  obtain ⟨W, hWy, hWP, hWc⟩ := LocallyCompactSpace.local_compact_nhds y Pᶜ
    (hP.isClosed.isOpen_compl.mem_nhds hyP)
  let W' : Set (Pᶜ : Set X) := Subtype.val ⁻¹' W
  have hWc' : IsCompact W' := by
    apply IsEmbedding.subtypeVal.isCompact_iff.2
    dsimp only [W']
    rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hWP]
  have hK : IsCompact (π '' (F ⁻¹' (univ ×ˢ W'))) :=
    (F.isCompact_preimage.2 (isCompact_univ.prod hWc')).image
      (continuous_subtypeVal.comp continuous_snd)
  have hpK : p ∈ (π '' (F ⁻¹' (univ ×ˢ W')))ᶜ := by
    rintro ⟨z, -, rfl⟩
    exact z.2.property hp
  obtain ⟨U, -, hU⟩ := hb.mem_iff.1 (hK.isClosed.isOpen_compl.mem_nhds hpK)
  have hdisj : Disjoint ((π ∘ F) '' (π ⁻¹' b U)) W := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hzW
    exact hU hz ⟨z, ⟨mem_univ _, hzW⟩, rfl⟩
  refine ⟨U, fun hy ↦ ?_⟩
  obtain ⟨z, hzV, hzIm⟩ :=
    mem_closure_iff.1 hy _ isOpen_interior (mem_interior_iff_mem_nhds.2 hWy)
  exact disjoint_left.1 hdisj hzIm (interior_subset hzV)

private theorem exists_puncture_image_neighborhood
    (hP : P.Finite) (hloc : HasConnectedPunctureBasis P)
    (F : (A × (Pᶜ : Set X)) ≃ₜ (A × (Pᶜ : Set X))) {p : X} (hp : p ∈ P) :
    ∃ q ∈ P, Tendsto (fun z ↦ (F z).2.val)
      (comap (fun z : A × (Pᶜ : Set X) ↦ z.2.val) (𝓝 p)) (𝓝 q) := by
  classical
  let B := {U : Set X // U ∈ 𝓝 p ∧ IsConnected (U ∩ Pᶜ)}
  have hb : (𝓝 p).HasBasis (fun _ : B ↦ True) fun U ↦ U.val := by
    refine (hasBasis_compl_punctures hP hloc hp).to_hasBasis ?_ ?_
    · exact fun _ hU ↦ ⟨⟨_, hU⟩, trivial, Subset.rfl⟩
    · exact fun U _ ↦ ⟨U.val, U.property, Subset.rfl⟩
  let π : A × (Pᶜ : Set X) → X := fun z ↦ z.2.val
  let C (U : B) : Set X := closure ((π ∘ F) '' (π ⁻¹' U.val))
  have hcompact (U : B) : IsCompact (C U) := isClosed_closure.isCompact
  have hconnected (U : B) : IsConnected (C U) := by
    have hset : π ⁻¹' U.val =
        univ ×ˢ ((Subtype.val : (Pᶜ : Set X) → X) ⁻¹' U.val) := by
      ext z
      simp [π]
    unfold C
    rw [hset]
    exact ((isConnected_puncture_domain (A := A) U.property.2).image _ <|
      (continuous_subtypeVal.comp continuous_snd).comp F.continuous |>.continuousOn).closure
  have : Nonempty B := by
    obtain ⟨U, _, _⟩ := hb.mem_iff.1 univ_mem
    exact ⟨U⟩
  have hd : Directed (· ⊇ ·) C := by
    intro U V
    have hUV : U.val ∩ V.val ∈ 𝓝 p := inter_mem U.property.1 V.property.1
    obtain ⟨W, -, hW⟩ := hb.mem_iff.1 hUV
    exact ⟨W, closure_mono (image_mono (preimage_mono (hW.trans inter_subset_left))),
      closure_mono (image_mono (preimage_mono (hW.trans inter_subset_right)))⟩
  have hC := isConnected_iInter_of_directed hd (fun U ↦ (hconnected U).nonempty)
    hcompact (fun U ↦ (hconnected U).isPreconnected)
  have hsub : (⋂ U, C U) ⊆ P := by
    intro y hy
    by_contra hyP
    obtain ⟨U, hyU⟩ := avoid_complement_point hP F hp hyP hb
    exact hyU (mem_iInter.1 hy U)
  obtain ⟨q, hq⟩ := hC.nonempty
  have heq : (⋂ U, C U) = {q} := by
    have hs := hC.isPreconnected.isDiscrete_iff_subsingleton.1
      (hP.subset hsub).isDiscrete
    exact subset_antisymm (fun y hy ↦ mem_singleton_iff.2 (hs hy hq)) (singleton_subset_iff.2 hq)
  refine ⟨q, hsub hq, ?_⟩
  intro W hW
  have hW' : W ∈ 𝓝ˢ (⋂ U, C U) := by
    rw [heq, nhdsSet_singleton]
    exact hW
  obtain ⟨U, hU⟩ := exists_subset_nhds_of_isCompact hd hcompact hW'
  refine (hb.comap π).mem_iff.2 ⟨U, trivial, ?_⟩
  exact fun z hz ↦ hU (subset_closure ⟨z, hz, rfl⟩)

private theorem exists_continuous_puncture_total
    (hP : P.Finite) (hloc : HasConnectedPunctureBasis P)
    (F : (A × (Pᶜ : Set X)) ≃ₜ (A × (Pᶜ : Set X)))
    (hF : ∀ z, (F z).1 = z.1) :
    ∃ E : C(A × X, A × X),
      (∀ z, E (z.1, z.2.val) = ((F z).1, (F z).2.val)) ∧
      (∀ z, (E z).1 = z.1) ∧
      ∀ p ∈ P, ∃ q ∈ P, ∀ t, (E (t, p)).2 = q := by
  let i : A × (Pᶜ : Set X) → A × X := Prod.map id Subtype.val
  have hId : IsDenseInducing (id : A → A) := ⟨(Homeomorph.refl A).isInducing, denseRange_id⟩
  have hi : IsDenseInducing i := hId.prodMap (hloc.dense_compl hP).isDenseInducing_val
  let f : A × (Pᶜ : Set X) → X := fun z ↦ (F z).2.val
  have hf : Continuous f := (continuous_subtypeVal.comp continuous_snd).comp F.continuous
  have hlim (t : A) {p : X} {q : X}
      (hq : Tendsto f (comap (fun z : A × (Pᶜ : Set X) ↦ z.2.val) (𝓝 p)) (𝓝 q)) :
      Tendsto f (comap i (𝓝 (t, p))) (𝓝 q) := by
    apply hq.mono_left
    have hs : 𝓝 (t, p) ≤ comap Prod.snd (𝓝 p) := continuous_snd.continuousAt.tendsto.le_comap
    have hcomp : Prod.snd ∘ i = (fun z : A × (Pᶜ : Set X) ↦ z.2.val) := rfl
    rw [← hcomp, ← comap_comap]
    exact comap_mono hs
  have hE : Continuous (hi.extend f) := by
    refine hi.continuous_extend fun ⟨t, p⟩ ↦ ?_
    by_cases hp : p ∈ P
    · obtain ⟨q, -, hq⟩ := exists_puncture_image_neighborhood hP hloc F hp
      exact ⟨q, hlim t hq⟩
    · let z : A × (Pᶜ : Set X) := (t, ⟨p, hp⟩)
      exact ⟨f z, hi.nhds_eq_comap z ▸ hf.continuousAt⟩
  refine ⟨⟨fun z ↦ (z.1, hi.extend f z), continuous_fst.prodMk hE⟩, ?_, fun _ ↦ rfl, ?_⟩
  · intro z
    exact Prod.ext (hF z).symm (hi.extend_eq hf z)
  · intro p hp
    obtain ⟨q, hqP, hq⟩ := exists_puncture_image_neighborhood hP hloc F hp
    exact ⟨q, hqP, fun t ↦ hi.extend_eq_of_tendsto (hlim t hq)⟩

/-- A family of homeomorphisms of the complement of finite punctures, with compact connected
parameter space, extends continuously and acts on the punctures independently of the parameter. -/
theorem exists_puncture_total_homeomorph
    (hP : P.Finite) (hloc : HasConnectedPunctureBasis P)
    (F : (A × (Pᶜ : Set X)) ≃ₜ (A × (Pᶜ : Set X)))
    (hF : ∀ z, (F z).1 = z.1) :
    ∃ E : (A × X) ≃ₜ (A × X),
      (∀ z, E (z.1, z.2.val) = ((F z).1, (F z).2.val)) ∧
      (∀ z, (E z).1 = z.1) ∧
      ∀ p ∈ P, ∃ q ∈ P, ∀ t, (E (t, p)).2 = q := by
  obtain ⟨E, hE, hEt, hEP⟩ := exists_continuous_puncture_total hP hloc F hF
  have hFi (z) : (F.symm z).1 = z.1 := by
    simpa only [F.apply_symm_apply] using (hF (F.symm z)).symm
  obtain ⟨G, hG, hGt, -⟩ := exists_continuous_puncture_total hP hloc F.symm hFi
  let i : A × (Pᶜ : Set X) → A × X := Prod.map id Subtype.val
  have hi : DenseRange i := denseRange_id.prodMap (hloc.dense_compl hP).denseRange_subtypeVal
  have hleft (z) : G (E (i z)) = i z := by
    have hEz : E (i z) = i (F z) := hE z
    have hGz : G (i (F z)) = i (F.symm (F z)) := hG (F z)
    rw [hEz, hGz, F.symm_apply_apply]
  have hright (z) : E (G (i z)) = i z := by
    have hGz : G (i z) = i (F.symm z) := hG z
    have hEz : E (i (F.symm z)) = i (F (F.symm z)) := hE (F.symm z)
    rw [hGz, hEz, F.apply_symm_apply]
  have hleftSnd : (fun z ↦ (G (E z)).2) = Prod.snd :=
    hi.equalizer (continuous_snd.comp (G.continuous.comp E.continuous)) continuous_snd
      (funext fun z ↦ congrArg Prod.snd (hleft z))
  have hrightSnd : (fun z ↦ (E (G z)).2) = Prod.snd :=
    hi.equalizer (continuous_snd.comp (E.continuous.comp G.continuous)) continuous_snd
      (funext fun z ↦ congrArg Prod.snd (hright z))
  have left : Function.LeftInverse G E := fun z ↦
    Prod.ext ((hGt (E z)).trans (hEt z)) (congrFun hleftSnd z)
  have right : Function.RightInverse G E := fun z ↦
    Prod.ext ((hEt (G z)).trans (hGt z)) (congrFun hrightSnd z)
  exact ⟨⟨⟨E, G, left, right⟩, E.continuous, G.continuous⟩, hE, hEt, hEP⟩

end Compact

/-- A homeomorphism of the complement of finite punctures extends uniquely across them. -/
theorem existsUnique_homeomorph_extension [CompactSpace X] [T2Space X] (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) (h : (Pᶜ : Set X) ≃ₜ (Pᶜ : Set X)) :
    ∃! e : X ≃ₜ X, ∀ y : (Pᶜ : Set X), e y = (h y : X) := by
  have huniv : (Set.univ : Set PUnit.{1}) = {PUnit.unit} := by
    ext x
    cases x
    simp
  let : ConnectedSpace PUnit.{1} :=
    { toPreconnectedSpace := ⟨by rw [huniv]; exact isPreconnected_singleton⟩
      toNonempty := ⟨PUnit.unit⟩ }
  let F := (Homeomorph.refl PUnit.{1}).prodCongr h
  obtain ⟨E, hE, -, -⟩ := exists_puncture_total_homeomorph hP hloc F fun _ ↦ rfl
  let e := ((Homeomorph.uniqueProd PUnit.{1} X).symm.trans E).trans
    (Homeomorph.uniqueProd PUnit.{1} X)
  have he (y : (Pᶜ : Set X)) : e y = (h y : X) := by
    exact congrArg Prod.snd (hE (PUnit.unit, y))
  refine ⟨e, he, fun g hg ↦ DFunLike.ext' ?_⟩
  exact (hloc.dense_compl hP).denseRange_subtypeVal.equalizer g.continuous e.continuous
    (funext fun y ↦ (hg y).trans (he y).symm)

/-- Restriction identifies homeomorphisms preserving the finite marked set with homeomorphisms
of its punctured complement. -/
noncomputable def restrictComplHomeomorphEquiv [CompactSpace X] [T2Space X]
    (hP : P.Finite) (hloc : HasConnectedPunctureBasis P) :
    homeomorphPreservingSet P ≃* ((Pᶜ : Set X) ≃ₜ (Pᶜ : Set X)) := by
  apply MulEquiv.ofBijective (restrictComplHomeomorph P)
  constructor
  · intro f g h
    apply Subtype.ext
    apply DFunLike.ext'
    exact (hloc.dense_compl hP).denseRange_subtypeVal.equalizer
      f.val.continuous g.val.continuous
      (funext fun x ↦ by
        have hx := congrArg (fun k : (Pᶜ : Set X) ≃ₜ (Pᶜ : Set X) ↦ (k x : X)) h
        simpa only [Function.comp_apply, coe_restrictComplHomeomorph_apply] using hx)
  · intro f
    obtain ⟨e, he, -⟩ := existsUnique_homeomorph_extension hP hloc f
    have hec : e '' Pᶜ = Pᶜ := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [he ⟨y, hy⟩]
        exact (f ⟨y, hy⟩).property
      · intro hx
        obtain ⟨y, hy⟩ := f.surjective ⟨x, hx⟩
        exact ⟨y, y.property, (he y).trans (congrArg Subtype.val hy)⟩
    have hep : e '' P = P := compl_injective (e.image_compl P ▸ hec)
    refine ⟨⟨e, mem_homeomorphPreservingSet.2 hep⟩, ?_⟩
    apply DFunLike.ext
    intro y
    apply Subtype.ext
    rw [coe_restrictComplHomeomorph_apply]
    exact he y

/-- The equivalence acts by restricting the homeomorphism to the complement. -/
@[simp]
theorem restrictComplHomeomorphEquiv_apply [CompactSpace X] [T2Space X]
    (hP : P.Finite) (hloc : HasConnectedPunctureBasis P) (f : homeomorphPreservingSet P) :
    restrictComplHomeomorphEquiv hP hloc f = restrictComplHomeomorph P f := by
  unfold restrictComplHomeomorphEquiv
  rfl

/-- The permutation of the punctures induced by a homeomorphism of the complement. -/
noncomputable def puncturePerm [CompactSpace X] [T2Space X]
    (hP : P.Finite) (hloc : HasConnectedPunctureBasis P) :
    ((Pᶜ : Set X) ≃ₜ (Pᶜ : Set X)) →* Equiv.Perm P :=
  (markedSetPerm P).comp (restrictComplHomeomorphEquiv hP hloc).symm.toMonoidHom

theorem puncturePerm_restrictComplHomeomorphEquiv [CompactSpace X] [T2Space X]
    (hP : P.Finite) (hloc : HasConnectedPunctureBasis P) (f : homeomorphPreservingSet P) :
    puncturePerm hP hloc (restrictComplHomeomorphEquiv hP hloc f) = markedSetPerm P f := by
  simp only [puncturePerm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]

/-- The permutation induced by a restriction is the original action on the marked points. -/
@[simp]
theorem puncturePerm_restrictComplHomeomorph [CompactSpace X] [T2Space X]
    (hP : P.Finite) (hloc : HasConnectedPunctureBasis P) (f : homeomorphPreservingSet P) :
    puncturePerm hP hloc (restrictComplHomeomorph P f) = markedSetPerm P f := by
  rw [← restrictComplHomeomorphEquiv_apply hP hloc, puncturePerm_restrictComplHomeomorphEquiv]

end TauCeti
