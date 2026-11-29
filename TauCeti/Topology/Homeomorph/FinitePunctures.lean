/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.DenseEmbedding
import TauCeti.Topology.Continuum

/-!
# Extension across finite punctures

A puncture with a basis of connected deleted neighbourhoods has a unique limiting image
under a homeomorphism of the complement. The argument applies uniformly to families with
compact connected parameter space.

This is the extension argument of the SurfaceGroupCharacterVarieties roadmap, §2.2.
-/

public section

open Filter Set Topology
open scoped Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {P : Set X}

/-- A basis of compact neighbourhoods with nonempty connected deleted neighbourhoods. -/
@[expose]
def HasConnectedPunctureBasis (P : Set X) : Prop :=
  ∀ p ∈ P, (𝓝 p).HasBasis
    (fun U : Set X ↦ U ∈ 𝓝 p ∧ IsCompact U ∧ IsConnected (U \ {p})) id

private theorem hasBasis_compl_punctures [T1Space X] (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) {p : X} (hp : p ∈ P) :
    (𝓝 p).HasBasis (fun U : Set X ↦ U ∈ 𝓝 p ∧ IsConnected (U ∩ Pᶜ)) id := by
  obtain ⟨V, hV, hVp⟩ := nhds_inter_eq_singleton_of_mem_discrete hP.isDiscrete hp
  refine ((hloc p hp).restrict_subset hV).to_hasBasis ?_ ?_
  · intro U hU
    refine ⟨U, ⟨hU.1.1, ?_⟩, Subset.rfl⟩
    convert hU.1.2.2 using 1
    ext x
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, mem_singleton_iff]
    exact and_congr_right fun hx ↦ not_congr (show x ∈ P ↔ x = p from by
      rw [← mem_singleton_iff, ← hVp]
      exact ⟨fun h ↦ ⟨hU.2 hx, h⟩, And.right⟩)
  · intro U hU
    exact (((hloc p hp).restrict_subset hV).mem_iff.1 hU.1)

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
  obtain ⟨U, hU⟩ := exists_subset_nhds_of_isCompact hd hcompact
    (show W ∈ 𝓝ˢ (⋂ U, C U) from by rw [heq, nhdsSet_singleton]; exact hW)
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
Hausdorff parameter space, extends continuously and acts on the punctures independently of time. -/
theorem exists_puncture_total_homeomorph [T2Space A]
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
  obtain ⟨G, hG, -, -⟩ := exists_continuous_puncture_total hP hloc F.symm hFi
  let i : A × (Pᶜ : Set X) → A × X := Prod.map id Subtype.val
  have hi : DenseRange i := denseRange_id.prodMap (hloc.dense_compl hP).denseRange_subtypeVal
  have left : Function.LeftInverse G E := by
    have heq := hi.equalizer (G.continuous.comp E.continuous) continuous_id
      (by
        funext z
        change G (E (z.1, z.2.val)) = (z.1, z.2.val)
        rw [hE, hG, F.symm_apply_apply])
    exact congrFun heq
  have right : Function.RightInverse G E := by
    have heq := hi.equalizer (E.continuous.comp G.continuous) continuous_id
      (by
        funext z
        change E (G (z.1, z.2.val)) = (z.1, z.2.val)
        rw [hG, hE, F.apply_symm_apply])
    exact congrFun heq
  exact ⟨⟨⟨E, G, left, right⟩, E.continuous, G.continuous⟩, hE, hEt, hEP⟩

end Compact

/-- A homeomorphism of the complement of finite punctures extends uniquely across them. -/
theorem existsUnique_homeomorph_extension [CompactSpace X] [T2Space X] (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) (h : (Pᶜ : Set X) ≃ₜ (Pᶜ : Set X)) :
    ∃! e : X ≃ₜ X, ∀ y : (Pᶜ : Set X), e y = (h y : X) := by
  let : ConnectedSpace PUnit :=
    { toPreconnectedSpace := ⟨by
        rw [show (Set.univ : Set PUnit) = {PUnit.unit} by ext x; cases x; simp]
        exact isPreconnected_singleton⟩
      toNonempty := ⟨PUnit.unit⟩ }
  let F := (Homeomorph.refl PUnit).prodCongr h
  obtain ⟨E, hE, -, -⟩ := exists_puncture_total_homeomorph hP hloc F fun _ ↦ rfl
  let e := ((Homeomorph.uniqueProd PUnit X).symm.trans E).trans (Homeomorph.uniqueProd PUnit X)
  have he (y : (Pᶜ : Set X)) : e y = (h y : X) := by
    exact congrArg Prod.snd (hE (PUnit.unit, y))
  refine ⟨e, he, fun g hg ↦ DFunLike.ext' ?_⟩
  exact (hloc.dense_compl hP).denseRange_subtypeVal.equalizer g.continuous e.continuous
    (funext fun y ↦ (hg y).trans (he y).symm)

/-- The subgroup of ambient homeomorphisms preserving the marked set. -/
def homeomorphPreservingSet (P : Set X) : Subgroup (X ≃ₜ X) where
  carrier := {f | f '' P = P}
  one_mem' := image_id P
  mul_mem' := by
    intro f g hf hg
    change (fun x ↦ f (g x)) '' P = P
    rw [← image_image, show g '' P = P from hg, show f '' P = P from hf]
  inv_mem' := by
    intro f hf
    change f.symm '' P = P
    calc
      _ = f.symm '' (f '' P) := congrArg (image f.symm) hf.symm
      _ = _ := by rw [f.image_symm, f.preimage_image]

@[simp]
theorem mem_homeomorphPreservingSet {f : X ≃ₜ X} :
    f ∈ homeomorphPreservingSet P ↔ f '' P = P := Iff.rfl

private theorem preimage_eq_of_mem_homeomorphPreservingSet (f : homeomorphPreservingSet P) :
    (f.val : X → X) ⁻¹' P = P := by
  calc
    _ = f.val ⁻¹' (f.val '' P) :=
      congrArg (preimage f.val) (mem_homeomorphPreservingSet.1 f.property).symm
    _ = _ := f.val.preimage_image P

/-- Restrict a homeomorphism preserving the marked set to its complement. -/
def restrictComplHomeomorph (P : Set X) :
    homeomorphPreservingSet P →* ((Pᶜ : Set X) ≃ₜ (Pᶜ : Set X)) where
  toFun f := f.val.sets (by rw [preimage_compl, preimage_eq_of_mem_homeomorphPreservingSet])
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp]
theorem coe_restrictComplHomeomorph_apply (f : homeomorphPreservingSet P) (x : (Pᶜ : Set X)) :
    ((restrictComplHomeomorph P f x : (Pᶜ : Set X)) : X) = (f.val : X → X) x := by
  unfold restrictComplHomeomorph
  rfl

/-- Restrict the marked-set stabilizer to its action on the marked set. -/
def markedSetPerm (P : Set X) : homeomorphPreservingSet P →* Equiv.Perm P where
  toFun f := (f.val.sets (preimage_eq_of_mem_homeomorphPreservingSet f).symm).toEquiv
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp]
theorem coe_markedSetPerm_apply (f : homeomorphPreservingSet P) (x : P) :
    (markedSetPerm P f x : X) = (f.val : X → X) x := by
  unfold markedSetPerm
  rfl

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
      (funext fun x ↦ congrArg (fun k : (Pᶜ : Set X) ≃ₜ (Pᶜ : Set X) ↦ (k x : X)) h)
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
    exact DFunLike.ext _ _ fun y ↦ Subtype.ext (he y)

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

@[simp]
theorem puncturePerm_restrictComplHomeomorphEquiv [CompactSpace X] [T2Space X]
    (hP : P.Finite) (hloc : HasConnectedPunctureBasis P) (f : homeomorphPreservingSet P) :
    puncturePerm hP hloc (restrictComplHomeomorphEquiv hP hloc f) = markedSetPerm P f := by
  simp only [puncturePerm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]

end TauCeti
