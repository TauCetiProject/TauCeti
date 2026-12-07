/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.SupportedCohomology.Resolution
public import TauCeti.Topology.Sheaves.SupportedCohomology.Derived
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Relative
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence

/-!
# Supported cohomology via a mapping cocone

For a flasque resolution, sections supported in a closed set form the kernel of the
surjective restriction to its open complement. The inclusion of this kernel into the
mapping cocone is a quasi-isomorphism, compatible with restriction in the ambient open.
Together with the flasque resolution computation of supported Ext, this identifies supported
cohomology with the cohomology of the relative complex. In the relative coordinates of
Honda–Izawa–Suwa, *Sato hyperfunctions via relative
Dolbeault cohomology*, §4, the comparison sends a supported cochain to the pair with zero
complement component.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace CochainComplex HomologicalComplex
open ComplexShape (embeddingUpNat)

universe u

namespace CategoryTheory.Sheaf

noncomputable section

variable {X : TopCat.{u}} {R : Type u} [CommRing R]
  (S : Closeds X) (W : Opens X)

local notation "sections" => fun W ↦
  sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat R) ⋙
    Functor.obj (evaluation (Opens X)ᵒᵖ (ModuleCat R)) (op W)
local notation "supported" => supportedSubmoduleSectionsFunctor (R := R) S W

/-- The inclusion of supported sections into all sections on the given open. -/
def supportedSubmoduleSectionsι :
    supported ⟶ sections W where
  app F := (F.supportedSubmoduleι S).hom.app (op W)
  naturality F F' f :=
    congrArg (fun g : F.supportedSubmoduleSheaf S ⟶ F' ↦ g.hom.app (op W))
      (supportedSubmoduleFunctor_map_ι S f)

/-- On sections the supported-section inclusion is the submodule inclusion. -/
lemma supportedSubmoduleSectionsι_app_apply (F : TopCat.Sheaf (ModuleCat.{u} R) X)
    (s : F.supportedSubmodule S W) :
    (supportedSubmoduleSectionsι S W).app F s = s.val :=
  supportedSubmoduleι_hom_app_apply F S (op W) s

local notation "restrictSections" => fun i ↦
  Functor.whiskerLeft (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat R))
    (Functor.map (evaluation (Opens X)ᵒᵖ (ModuleCat R)) (Quiver.Hom.op i))

variable (K : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℕ)

/-- The short complex of sections supported in S, all sections on W, and sections on W ∖ S,
obtained by applying the section functors degreewise. -/
abbrev supportedSubmoduleSectionsComplexSequence :
    ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk
    ((NatTrans.mapHomologicalComplex (supportedSubmoduleSectionsι (R := R) S W) _).app K)
    ((NatTrans.mapHomologicalComplex (restrictSections (S.complInclusion W)) _).app K)
    (by
      ext n : 1
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      -- Read the composite on the underlying section, where the support condition is defined.
      change (K.X n).obj.map (S.complInclusion W).op
        (((K.X n).supportedSubmoduleι S).hom.app (op W) s) = 0
      have hs := ((K.X n).mem_supportedSubmodule_iff).mp s.property
      exact (congrArg ((K.X n).obj.map (S.complInclusion W).op)
        (supportedSubmoduleι_hom_app_apply (K.X n) S (op W) s)).trans hs)

/-- The sections sequence is degreewise short exact for complexes of flasque sheaves. -/
theorem shortExact_supportedSubmoduleSectionsComplexSequence
    (hK : ∀ n, TopCat.Presheaf.IsFlasque (K.X n).obj) :
    (supportedSubmoduleSectionsComplexSequence S W K).ShortExact := by
  rw [shortExact_iff_degreewise_shortExact]
  intro n
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro s
    constructor
    · intro hs
      exact ⟨⟨s, ((K.X n).mem_supportedSubmodule_iff).mpr hs⟩,
        supportedSubmoduleSectionsι_app_apply S W (K.X n) _⟩
    · rintro ⟨t, ht⟩
      have ht' := (supportedSubmoduleSectionsι_app_apply S W (K.X n) t).symm.trans ht
      exact ht' ▸ ((K.X n).mem_supportedSubmodule_iff).mp t.property
  · apply (ModuleCat.mono_iff_injective _).2
    intro a b hab
    apply Subtype.ext
    exact (supportedSubmoduleSectionsι_app_apply S W (K.X n) a).symm.trans
      (hab.trans (supportedSubmoduleSectionsι_app_apply S W (K.X n) b))
  · have := hK n
    exact inferInstanceAs (Epi ((K.X n).obj.map (S.complInclusion W).op))

local notation "T" => supportedSubmoduleSectionsComplexSequence S W K
local notation "Tℤ" =>
  ShortComplex.map T (ComplexShape.Embedding.extendFunctor embeddingUpNat (ModuleCat R))

/-- The relative complex of sections on W and its open complement of S. The section
complexes are extended by zero to integer degrees before taking the mapping cocone. -/
abbrev supportedSubmoduleSectionsMappingCocone : CochainComplex (ModuleCat.{u} R) ℤ :=
  mappingCocone (Tℤ).g

/-- The inclusion of the supported-section complex into the relative complex. -/
def supportedSubmoduleSectionsToMappingCocone :
    (Tℤ).X₁ ⟶ supportedSubmoduleSectionsMappingCocone S W K :=
  mappingCocone.lift (Tℤ).g (Tℤ).f 0 (by
    simp only [HomComplex.δ_zero, zero_add,
      (Tℤ).zero, HomComplex.Cochain.ofHom_zero])

/-- Projection to the ambient-open component recovers the inclusion of supported sections. -/
@[reassoc]
lemma supportedSubmoduleSectionsToMappingCocone_fst :
    supportedSubmoduleSectionsToMappingCocone S W K ≫ mappingCocone.fst (Tℤ).g = (Tℤ).f :=
  mappingCocone.lift_fst ..

/-- The complement projection of a supported cochain vanishes. -/
@[reassoc]
lemma supportedSubmoduleSectionsToMappingCocone_f_snd_v (p q : ℤ) (hpq : p + -1 = q) :
    (supportedSubmoduleSectionsToMappingCocone S W K).f p ≫
      (mappingCocone.snd (Tℤ).g).v p q hpq = 0 :=
  (mappingCocone.lift_f_snd_v (Tℤ).g (Tℤ).f 0 _ p q hpq).trans (HomComplex.Cochain.zero_v ..)

/-- A supported cochain has zero complement component in relative coordinates. -/
lemma supportedSubmoduleSectionsToMappingCocone_relativeCoordinates (p q : ℤ)
    (hpq : p + -1 = q) (s : (Tℤ).X₁.X p) :
    mappingCocone.relativeCoordinates (Tℤ).g p q hpq
      ((supportedSubmoduleSectionsToMappingCocone S W K).f p s) = ((Tℤ).f.f p s, 0) := by
  simp [mappingCocone.relativeCoordinates_apply, supportedSubmoduleSectionsToMappingCocone,
    ← ModuleCat.comp_apply]

/-- The kernel-to-cocone map is a quasi-isomorphism for complexes of flasque sheaves. -/
theorem quasiIso_supportedSubmoduleSectionsToMappingCocone
    (hK : ∀ n, TopCat.Presheaf.IsFlasque (K.X n).obj) :
    QuasiIso (supportedSubmoduleSectionsToMappingCocone S W K) :=
  mappingCocone.quasiIso_lift_of_shortExact
    ((shortExact_supportedSubmoduleSectionsComplexSequence S W K hK).extend embeddingUpNat)

variable {W} in
/-- Restriction of the supported-section sequence to a smaller open. -/
def supportedSubmoduleSectionsComplexSequenceRestrict {V : Opens X} (i : V ⟶ W) :
    T ⟶ supportedSubmoduleSectionsComplexSequence S V K where
  τ₁ := (NatTrans.mapHomologicalComplex (supportedSubmoduleSectionsRestrict S i) _).app K
  τ₂ := (NatTrans.mapHomologicalComplex (restrictSections i) _).app K
  τ₃ := (NatTrans.mapHomologicalComplex
    (restrictSections (homOfLE (inf_le_inf_right S.compl (leOfHom i)))) _).app K
  comm₁₂ := by
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    -- Read both sides in the ambient module of sections on V.
    change ((K.X n).supportedSubmoduleι S).hom.app (op V)
        ((supportedSubmoduleSectionsRestrict S i).app (K.X n) s) =
      (K.X n).obj.map i.op (((K.X n).supportedSubmoduleι S).hom.app (op W) s)
    exact (supportedSubmoduleι_hom_app_apply (K.X n) S (op V) _).trans <|
      (coe_supportedSubmoduleSectionsRestrict_app_apply S i (K.X n) s).trans <|
        congrArg ((K.X n).obj.map i.op)
          (supportedSubmoduleι_hom_app_apply (K.X n) S (op W) s).symm
  comm₂₃ := by
    ext n : 1
    -- Both composites are restrictions along the unique inclusion from V ∖ S to W.
    let j : V ⊓ S.compl ⟶ W ⊓ S.compl := homOfLE (inf_le_inf_right S.compl (leOfHom i))
    exact ((K.X n).obj.map_comp i.op (S.complInclusion V).op).symm.trans
      ((K.X n).obj.map_comp (S.complInclusion W).op j.op)

/-- Restriction of the relative complex along an inclusion of opens. -/
def supportedSubmoduleSectionsMappingCoconeRestrict {V : Opens X} (i : V ⟶ W) :
    supportedSubmoduleSectionsMappingCocone S W K ⟶ supportedSubmoduleSectionsMappingCocone S V K :=
  let r := (embeddingUpNat.extendFunctor (ModuleCat.{u} R)).mapShortComplex.map
    (supportedSubmoduleSectionsComplexSequenceRestrict S K i)
  (mappingCone.map _ _ r.τ₂ r.τ₃ r.comm₂₃.symm)⟦(-1 : ℤ)⟧'

/-- Restriction commutes with inclusion of supported cochains into relative cochains. -/
@[reassoc]
lemma supportedSubmoduleSectionsToMappingCocone_restrict {V : Opens X} (i : V ⟶ W) :
    supportedSubmoduleSectionsToMappingCocone S W K ≫
        supportedSubmoduleSectionsMappingCoconeRestrict S W K i =
      extendMap (supportedSubmoduleSectionsComplexSequenceRestrict S K i).τ₁ embeddingUpNat ≫
        supportedSubmoduleSectionsToMappingCocone S V K := by
  let r := (embeddingUpNat.extendFunctor (ModuleCat.{u} R)).mapShortComplex.map
    (supportedSubmoduleSectionsComplexSequenceRestrict S K i)
  let f := (Tℤ).g
  let g := ((supportedSubmoduleSectionsComplexSequence S V K).map
    (embeddingUpNat.extendFunctor (ModuleCat.{u} R))).g
  have hfst : supportedSubmoduleSectionsMappingCoconeRestrict S W K i ≫ mappingCocone.fst g =
      mappingCocone.fst f ≫ r.τ₂ :=
    mappingCocone.shiftFunctor_map_mappingCone_map_comp_fst f g r.τ₂ r.τ₃ r.comm₂₃.symm
  have h := calc
    (supportedSubmoduleSectionsToMappingCocone S W K ≫
        supportedSubmoduleSectionsMappingCoconeRestrict S W K i) ≫ mappingCocone.fst g =
          (Tℤ).f ≫ r.τ₂ := by
            rw [Category.assoc, hfst, supportedSubmoduleSectionsToMappingCocone_fst_assoc]
    _ = r.τ₁ ≫ ((supportedSubmoduleSectionsComplexSequence S V K).map
        (embeddingUpNat.extendFunctor (ModuleCat.{u} R))).f := r.comm₁₂.symm
    _ = (r.τ₁ ≫ supportedSubmoduleSectionsToMappingCocone S V K) ≫
        mappingCocone.fst g := by rw [Category.assoc, supportedSubmoduleSectionsToMappingCocone_fst]
  ext p : 1
  apply mappingCocone.ext_to g p (p + -1) rfl
  · exact congrArg (fun k ↦ Hom.f k p) h
  · have hsnd := mappingCocone.shiftFunctor_map_mappingCone_map_f_snd_v
      f g r.τ₂ r.τ₃ r.comm₂₃.symm p
    -- The complement projection of each supported cochain is zero.
    dsimp only [HomologicalComplex.comp_f]
    erw [Category.assoc, hsnd, ← Category.assoc,
      supportedSubmoduleSectionsToMappingCocone_f_snd_v S W K,
      Category.assoc, supportedSubmoduleSectionsToMappingCocone_f_snd_v S V K]
    simp

/-- Shrinking the ambient open while retaining its intersection with the support
induces a quasi-isomorphism of the relative complexes for degreewise flasque coefficients. -/
theorem quasiIso_supportedSubmoduleSectionsMappingCoconeRestrict
    {V : Opens X} (i : V ⟶ W) (h : W ≤ V ⊔ S.compl)
    (hK : ∀ n, TopCat.Presheaf.IsFlasque (K.X n).obj) :
    QuasiIso (supportedSubmoduleSectionsMappingCoconeRestrict S W K i) := by
  let r := (supportedSubmoduleSectionsComplexSequenceRestrict S K i).τ₁
  have (n : ℕ) : IsIso (r.f n) := by
    rw [ConcreteCategory.isIso_iff_bijective, Function.bijective_iff_existsUnique]
    intro s
    obtain ⟨t, ⟨ht, he⟩, hu⟩ :=
      (K.X n).existsUnique_mem_supportedSubmodule_map_eq (leOfHom i) h s.property
    refine ⟨⟨t, ht⟩, Subtype.ext ?_, fun v hv ↦ Subtype.ext (hu v.val ⟨v.property, ?_⟩)⟩
    · exact (coe_supportedSubmoduleSectionsRestrict_app_apply S i (K.X n) ⟨t, ht⟩).trans he
    · exact (coe_supportedSubmoduleSectionsRestrict_app_apply S i (K.X n) v).symm.trans
        (congrArg Subtype.val hv)
  have : IsIso r := Hom.isIso_of_components r
  have := quasiIso_supportedSubmoduleSectionsToMappingCocone S W K hK
  have := quasiIso_supportedSubmoduleSectionsToMappingCocone S V K hK
  apply (quasiIso_iff_comp_left (supportedSubmoduleSectionsToMappingCocone S W K) _).1
  rw [supportedSubmoduleSectionsToMappingCocone_restrict]
  exact inferInstanceAs (QuasiIso
    ((embeddingUpNat.extendFunctor (ModuleCat.{u} R)).map r ≫
      supportedSubmoduleSectionsToMappingCocone S V K))

variable {F : TopCat.Sheaf (ModuleCat.{u} R) X}
  {K} (ι : (single₀ _).obj F ⟶ K) [QuasiIso ι]
  (hK : ∀ n, TopCat.Presheaf.IsFlasque (K.X n).obj)

/-- A flasque resolution computes supported Ext by the shifted cone of restriction
from sections on W to sections on W ∖ S. -/
def supportedModuleHomologyIsoMappingCocone (n : ℕ) :
    ((supportedModuleHPresheafFunctor S n).obj F).obj (op W) ≅
      (supportedSubmoduleSectionsMappingCocone S W K).homology (n : ℤ) :=
  have := quasiIso_supportedSubmoduleSectionsToMappingCocone S W K hK
  ((rightDerivedSupportedSubmoduleSectionsIso S W n).app F).symm ≪≫
    rightDerivedSupportedSubmoduleSectionsObjIsoOfIsFlasque S ι hK W n ≪≫
    ((T).X₁.extendHomologyIso embeddingUpNat (by rfl : embeddingUpNat.f n = (n : ℤ))).symm ≪≫
    asIso (homologyMap (supportedSubmoduleSectionsToMappingCocone S W K) (n : ℤ))

variable {W} in
/-- The flasque-resolution computation of supported sections commutes with restriction. -/
@[reassoc]
lemma rightDerivedSupportedSubmoduleSectionsObjIsoOfIsFlasque_hom_restrict
    {V : Opens X} (i : V ⟶ W) (n : ℕ) :
    ((supportedSubmoduleSectionsRestrict S i).rightDerived n).app F ≫
        (rightDerivedSupportedSubmoduleSectionsObjIsoOfIsFlasque S ι hK V n).hom =
      (rightDerivedSupportedSubmoduleSectionsObjIsoOfIsFlasque S ι hK W n).hom ≫
        homologyMap (supportedSubmoduleSectionsComplexSequenceRestrict S K i).τ₁ n := by
  let I := injectiveResolution F
  let φ := InjectiveResolution.descOfQuasiIso (𝟙 F) I ι
  have hφ : ι ≫ φ = I.ι := by simp [φ]
  let α := supportedSubmoduleSectionsRestrict (R := R) S i
  let αK := NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)
  let HW := (supportedSubmoduleSectionsFunctor (R := R) S W).mapHomologicalComplex
    (ComplexShape.up ℕ)
  let HV := (supportedSubmoduleSectionsFunctor (R := R) S V).mapHomologicalComplex
    (ComplexShape.up ℕ)
  have : QuasiIso (HV.map φ) :=
    quasiIso_map_supportedSubmoduleSectionsFunctor_of_isFlasque S ι hK V I φ hφ
  have hnat : homologyMap (αK.app K) n ≫ homologyMap (HV.map φ) n =
      homologyMap (HW.map φ) n ≫ homologyMap (αK.app I.cocomplex) n := by
    rw [← homologyMap_comp, ← homologyMap_comp, αK.naturality]
  apply (cancel_mono (homologyMap (HV.map φ) n)).1
  calc
    _ = (α.rightDerived n).app F ≫
        (I.isoRightDerivedObj (supportedSubmoduleSectionsFunctor S V) n).hom := by
      rw [Category.assoc]
      exact congrArg ((α.rightDerived n).app F ≫ ·)
        (rightDerivedSupportedSubmoduleSectionsObjIsoOfIsFlasque_hom_comp_homologyMap
          S ι hK V n I φ hφ)
    _ = (I.isoRightDerivedObj (supportedSubmoduleSectionsFunctor S W) n).hom ≫
        homologyMap (αK.app I.cocomplex) n := by
      rw [I.rightDerived_app_eq α n, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
      rfl
    _ = _ := by
      rw [← rightDerivedSupportedSubmoduleSectionsObjIsoOfIsFlasque_hom_comp_homologyMap_assoc
        S ι hK W n I φ hφ]
      exact (congrArg (_ ≫ ·) hnat.symm).trans (Category.assoc _ _ _).symm

variable {W} in
/-- The comparison between supported Ext and relative cohomology commutes with restriction. -/
@[reassoc]
lemma supportedModuleHomologyIsoMappingCocone_hom_restrict {V : Opens X} (i : V ⟶ W)
    (n : ℕ) :
    (F.supportedModuleHPresheaf S n).map i.op ≫
        (supportedModuleHomologyIsoMappingCocone S V ι hK n).hom =
      (supportedModuleHomologyIsoMappingCocone S W ι hK n).hom ≫
        homologyMap (supportedSubmoduleSectionsMappingCoconeRestrict S W K i) (n : ℤ) := by
  let eW := (rightDerivedSupportedSubmoduleSectionsIso (R := R) S W n).app F
  have he := congrArg (fun t ↦ t.app F)
    (rightDerivedSupportedSubmoduleSectionsIso_hom_restrict (R := R) S i n)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at he
  have hr := extendHomologyIso_hom_naturality
    (supportedSubmoduleSectionsComplexSequenceRestrict S K i).τ₁ embeddingUpNat
    (by rfl : embeddingUpNat.f n = (n : ℤ))
  let r := (supportedSubmoduleSectionsComplexSequenceRestrict S K i).τ₁
  let a := (T).X₁.extendHomologyIso embeddingUpNat (by rfl : embeddingUpNat.f n = (n : ℤ))
  let b := (supportedSubmoduleSectionsComplexSequence S V K).X₁.extendHomologyIso embeddingUpNat
    (by rfl : embeddingUpNat.f n = (n : ℤ))
  have hri : homologyMap r n ≫ b.inv =
      a.inv ≫ homologyMap (extendMap r embeddingUpNat) (n : ℤ) := by
    apply (cancel_mono b.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hr, Iso.inv_hom_id_assoc]
  have hm := congrArg (fun m ↦ homologyMap m (n : ℤ))
    (supportedSubmoduleSectionsToMappingCocone_restrict S W K i)
  rw [homologyMap_comp, homologyMap_comp] at hm
  apply (cancel_epi eW.hom).1
  dsimp only [supportedModuleHomologyIsoMappingCocone, Iso.trans_hom, Iso.symm_hom, asIso_hom]
  simp only [Category.assoc]
  erw [← Category.assoc eW.hom, ← he, Category.assoc]
  let eV := (rightDerivedSupportedSubmoduleSectionsIso (R := R) S V n).app F
  -- Use the isomorphisms at F to cancel the comparison and its inverse on both opens.
  change _ ≫ eV.hom ≫ eV.inv ≫ _ = eW.hom ≫ eW.inv ≫ _
  rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
    rightDerivedSupportedSubmoduleSectionsObjIsoOfIsFlasque_hom_restrict_assoc,
    reassoc_of% hri, hm]

end

end CategoryTheory.Sheaf
