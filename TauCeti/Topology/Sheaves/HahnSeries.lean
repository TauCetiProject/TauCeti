/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.RingTheory.HahnSeries.Addition

/-!
# Hahn series with sheaf coefficients

For a sheaf of abelian groups, take coefficient families whose support is partially
well ordered locally. On a quasi-compact open this agrees with taking Hahn series
of sections. For integer exponents this permits a pole bound depending on the open
neighbourhood of each point.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u v w

namespace TauCeti.Topology.HahnSeriesSheaf

variable {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{max u w} X)
  (F : TopCat.Sheaf AddCommGrpCat.{max u w} X)
  {Γ : Type v}
  {U V W : Opens X}

/-- Apply the restriction of the coefficient presheaf in every degree. -/
def restrict (h : V ≤ U) (s : Γ → P.obj (op U)) : Γ → P.obj (op V) :=
  fun i ↦ P.map (homOfLE h).op (s i)

@[simp]
theorem restrict_apply (h : V ≤ U) (s : Γ → P.obj (op U)) (i : Γ) :
    restrict P h s i = P.map (homOfLE h).op (s i) := by rfl

@[simp]
theorem restrict_refl (s : Γ → P.obj (op U)) : restrict P le_rfl s = s := by
  exact funext fun i ↦ TopCat.Presheaf.restrict_self (F := P) (s i)

@[simp]
theorem restrict_restrict (h : V ≤ U) (k : W ≤ V) (s : Γ → P.obj (op U)) :
    restrict P k (restrict P h s) = restrict P (k.trans h) s := by
  exact funext fun i ↦ TopCat.Presheaf.restrict_restrict (F := P) k h (s i)

section
variable [Preorder Γ]

private theorem isPWO_support_restrict (h : V ≤ U) (k : W ≤ V) {s : Γ → P.obj (op U)}
    (hs : (Function.support (restrict P h s)).IsPWO) :
    (Function.support (restrict P (k.trans h) s)).IsPWO := by
  rw [← restrict_restrict P h k]
  exact hs.mono (Function.support_comp_subset (map_zero _) _)

variable (Γ) in
/-- Series of sections that have partially well-ordered support near every point. -/
def sections (U : Opens X) : AddSubgroup (Γ → P.obj (op U)) where
  carrier := {s | ∀ x ∈ U, ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧
    (Function.support (restrict P h s)).IsPWO}
  zero_mem' := by
    intro x hx
    refine ⟨U, le_rfl, hx, ?_⟩
    simp
  add_mem' := by
    intro s t hs ht x hx
    obtain ⟨V, hV, hv, hs⟩ := hs x hx
    obtain ⟨W, hW, hw, ht⟩ := ht x hx
    refine ⟨V ⊓ W, inf_le_left.trans hV, ⟨hv, hw⟩, ?_⟩
    have h₁ := isPWO_support_restrict P hV (inf_le_left (b := W)) hs
    have h₂ := isPWO_support_restrict P hW (inf_le_right (a := V)) ht
    have hadd : restrict P (inf_le_left.trans hV : V ⊓ W ≤ U) (s + t) =
        restrict P (inf_le_left.trans hV) s + restrict P (inf_le_right.trans hW) t := by
      funext i
      simp [restrict]
    rw [hadd]
    exact (h₁.union h₂).mono (Function.support_add ..)
  neg_mem' := by
    intro s hs x hx
    obtain ⟨V, h, hv, hs⟩ := hs x hx
    refine ⟨V, h, hv, hs.mono ?_⟩
    exact fun i hi he ↦ hi (by simpa [restrict] using he)

theorem mem_sections_iff (s : Γ → P.obj (op U)) :
    s ∈ sections P Γ U ↔ ∀ x ∈ U, ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧
      (Function.support (restrict P h s)).IsPWO := Iff.rfl

theorem restrict_mem (h : V ≤ U) (s : sections P Γ U) :
    restrict P h s.val ∈ sections P Γ V := by
  apply (mem_sections_iff P _).mpr
  intro x hx
  obtain ⟨W, k, hw, hs⟩ := (mem_sections_iff P _).mp s.property x (h hx)
  refine ⟨V ⊓ W, inf_le_left, ⟨hx, hw⟩, ?_⟩
  rw [restrict_restrict]
  exact isPWO_support_restrict P k (inf_le_right (a := V)) hs

variable (Γ)

-- The object must reduce to sections in the statement of presheaf_map_val.
/-- The presheaf of coefficient families with locally partially well-ordered support. -/
@[expose] def presheaf : TopCat.Presheaf AddCommGrpCat.{max u v w} X where
  obj U := AddCommGrpCat.of (sections P Γ U.unop)
  map {U V} f := AddCommGrpCat.ofHom
    (((P.map f).hom.compLeft Γ).domRestrict (sections P Γ U.unop)
      |>.codRestrict (sections P Γ V.unop) (by exact restrict_mem (Γ := Γ) P f.unop.le))
  map_id U := by
    apply AddCommGrpCat.ext
    intro s
    exact Subtype.ext (restrict_refl P s.val)
  map_comp {U V W} f g := by
    apply AddCommGrpCat.ext
    intro s
    exact Subtype.ext (restrict_restrict P f.unop.le g.unop.le s.val).symm

@[simp]
theorem presheaf_map_val {U V : (Opens X)ᵒᵖ} (f : U ⟶ V) (s : sections P Γ U.unop) :
    ((presheaf P Γ).map f s).val = restrict P f.unop.le s.val := by rfl

/-- Families with locally partially well-ordered support form a sheaf. -/
theorem isSheaf_presheaf : (presheaf F.obj Γ).IsSheaf := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun ι U s hs ↦ ?_
  have hc (a : Γ) : TopCat.Presheaf.IsCompatible F.obj U (fun i ↦ (s i).val a) := by
    intro i j
    exact congrArg (fun t : sections F.obj Γ (U i ⊓ U j) ↦ t.val a) (hs i j)
  choose t ht hu using fun a ↦ F.existsUnique_gluing U _ (hc a)
  have he (i : ι) : restrict F.obj (le_iSup U i) t = (s i).val := funext fun a ↦ ht a i
  have hm : t ∈ sections F.obj Γ (iSup U) := by
    apply (mem_sections_iff F.obj _).mpr
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    obtain ⟨V, h, hv, hV⟩ := (mem_sections_iff F.obj _).mp (s i).property x hi
    refine ⟨V, h.trans (le_iSup U i), hv, ?_⟩
    rw [← restrict_restrict F.obj (le_iSup U i) h, he]
    exact hV
  refine ⟨⟨t, hm⟩, fun i ↦ Subtype.ext (he i), ?_⟩
  intro z hz
  apply Subtype.ext
  funext a
  exact hu a (z.val a) fun i ↦ congrArg (fun r : sections F.obj Γ (U i) ↦ r.val a) (hz i)

/-- The Hahn series sheaf associated to an abelian sheaf. -/
abbrev sheaf : TopCat.Sheaf AddCommGrpCat.{max u v w} X :=
  ⟨presheaf F.obj Γ, isSheaf_presheaf F Γ⟩

variable {Γ}

theorem sheaf_map_val (h : V ≤ U) (s : sections F.obj Γ U) :
    ((sheaf F Γ).obj.map (homOfLE h).op s).val = restrict F.obj h s.val :=
  presheaf_map_val F.obj Γ (homOfLE h).op s

theorem sheaf_map_val_apply (h : V ≤ U) (s : sections F.obj Γ U) (i : Γ) :
    ((sheaf F Γ).obj.map (homOfLE h).op s).val i = F.obj.map (homOfLE h).op (s.val i) :=
  (congrFun (sheaf_map_val F h s) i).trans (restrict_apply F.obj h s.val i)

/-- On a quasi-compact open a section has partially well-ordered support. -/
theorem isPWO_support_of_isSeparated
    (hP : Presheaf.IsSeparated (Opens.grothendieckTopology X) P)
    (hU : IsCompact (U : Set X)) (s : sections P Γ U) :
    (Function.support s.val).IsPWO := by
  classical
  choose V h hv hs using fun x : U ↦ (mem_sections_iff P _).mp s.property x x.property
  obtain ⟨t, ht⟩ := hU.elim_finite_subcover (fun x ↦ (V x : Set X)) (fun x ↦ (V x).isOpen)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hv _⟩)
  have hc : U ≤ ⨆ i : t, V i := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hx⟩
  refine (t.isPWO_sup.mpr (fun x _ ↦ hs x)).mono ?_
  intro a ha
  by_contra hn
  apply ha
  let S : Sieve U := {
    arrows := fun W _ ↦ ∃ i : t, W ≤ V i
    downward_closed := by
      rintro W Z _ ⟨i, hi⟩ g
      exact ⟨i, g.le.trans hi⟩ }
  apply hP U S
  · intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i : t, V i from hc hx)
    exact ⟨V i, homOfLE (h i), ⟨i, le_rfl⟩, hi⟩
  · rintro W f ⟨i, hi⟩
    have hz : P.map (homOfLE (h i)).op (s.val a) = 0 := by
      by_contra he
      exact hn (Finset.le_sup (f := fun x ↦ Function.support (restrict P (h x) s.val))
        i.property he)
    rw [show f = homOfLE hi ≫ homOfLE (h i) from Subsingleton.elim _ _, op_comp,
      P.map_comp, ConcreteCategory.comp_apply, hz, map_zero, map_zero]

theorem isPWO_support (hU : IsCompact (U : Set X)) (s : sections F.obj Γ U) :
    (Function.support s.val).IsPWO :=
  isPWO_support_of_isSeparated F.obj F.isSeparated hU s

end

section
variable [PartialOrder Γ]

/-- The coefficients of an ordinary Hahn series have locally partially well-ordered support. -/
theorem coeff_mem_sections (s : HahnSeries Γ (P.obj (op U))) : s.coeff ∈ sections P Γ U :=
  (mem_sections_iff P _).mpr fun _ hx ↦ ⟨U, le_rfl, hx,
    by rw [restrict_refl]; exact s.isPWO_support⟩

/-- The additive equivalence between sections over a quasi-compact open and Hahn series
with coefficients in the sections of the separated presheaf. -/
def equivOfIsSeparated (hP : Presheaf.IsSeparated (Opens.grothendieckTopology X) P)
    (hU : IsCompact (U : Set X)) :
    sections P Γ U ≃+ HahnSeries Γ (P.obj (op U)) where
  toFun s := ⟨s.val, isPWO_support_of_isSeparated P hP hU s⟩
  invFun s := ⟨s.coeff, coeff_mem_sections P s⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl

@[simp]
theorem equivOfIsSeparated_coeff (hP : Presheaf.IsSeparated (Opens.grothendieckTopology X) P)
    (hU : IsCompact (U : Set X)) (s : sections P Γ U) (i : Γ) :
    (equivOfIsSeparated P hP hU s).coeff i = s.val i := by rfl

@[simp]
theorem equivOfIsSeparated_symm_val (hP : Presheaf.IsSeparated (Opens.grothendieckTopology X) P)
    (hU : IsCompact (U : Set X)) (s : HahnSeries Γ (P.obj (op U))) :
    ((equivOfIsSeparated P hP hU).symm s).val = s.coeff := by rfl

/-- The comparison for sheaves on quasi-compact opens. -/
def equiv (hU : IsCompact (U : Set X)) :
    sections F.obj Γ U ≃+ HahnSeries Γ (F.obj.obj (op U)) :=
  equivOfIsSeparated F.obj F.isSeparated hU

@[simp]
theorem equiv_coeff (hU : IsCompact (U : Set X)) (s : sections F.obj Γ U) (i : Γ) :
    (equiv F hU s).coeff i = s.val i :=
  equivOfIsSeparated_coeff F.obj F.isSeparated hU s i

@[simp]
theorem equiv_symm_val (hU : IsCompact (U : Set X)) (s : HahnSeries Γ (F.obj.obj (op U))) :
    ((equiv F hU).symm s).val = s.coeff :=
  equivOfIsSeparated_symm_val F.obj F.isSeparated hU s

/-- On quasi-compact opens the comparison commutes with restriction. -/
theorem equiv_restrict (hU : IsCompact (U : Set X)) (hV : IsCompact (V : Set X)) (h : V ≤ U)
    (s : sections F.obj Γ U) :
    equiv F hV ((sheaf F Γ).obj.map (homOfLE h).op s) =
      (equiv F hU s).map (F.obj.map (homOfLE h).op).hom := by
  ext i
  rw [HahnSeries.map_coeff, equiv_coeff]
  refine (equiv_coeff F hV _ i).trans ?_
  exact sheaf_map_val_apply F h s i

end

variable [Preorder Γ]
variable {F} {G H : TopCat.Sheaf AddCommGrpCat.{max u w} X}

variable {P} {Q : TopCat.Presheaf AddCommGrpCat.{max u w} X} in
/-- Applying a morphism in each degree preserves locally partially well-ordered support. -/
theorem map_mem (f : Γ → (P ⟶ Q)) (s : sections P Γ U) :
    (fun i ↦ (f i).app (op U) (s.val i)) ∈ sections Q Γ U := by
  apply (mem_sections_iff Q _).mpr
  intro x hx
  obtain ⟨V, h, hv, hs⟩ := (mem_sections_iff P _).mp s.property x hx
  refine ⟨V, h, hv, hs.mono ?_⟩
  intro i hi he
  apply hi
  rw [restrict_apply] at he
  rw [restrict_apply, ← (f i).naturality_apply, he, map_zero]

/-- Apply a possibly different morphism of coefficient sheaves in each degree. -/
def map (f : Γ → (F ⟶ G)) : sheaf F Γ ⟶ sheaf G Γ where
  hom :=
    { app U := AddCommGrpCat.ofHom
        (((AddMonoidHom.piMap (fun i ↦ ((f i).hom.app U).hom)).domRestrict
          (sections F.obj Γ U.unop)).codRestrict (sections G.obj Γ U.unop)
            (map_mem (Γ := Γ) (fun i ↦ (f i).hom)))
      naturality U V h := by
        apply AddCommGrpCat.ext
        intro s
        apply Subtype.ext
        funext i
        -- Both restrictions on sections act by the coefficient presheaves in degree i.
        exact ConcreteCategory.congr_hom ((f i).hom.naturality h) (s.val i) }

@[simp]
theorem map_apply (f : Γ → (F ⟶ G)) (s : sections F.obj Γ U) (i : Γ) :
    ((map f).hom.app (op U) s).val i = (f i).hom.app (op U) (s.val i) := by rfl

@[simp]
theorem map_id : map (fun _ : Γ ↦ 𝟙 F) = 𝟙 (sheaf F Γ) := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  obtain ⟨U⟩ := U
  apply AddCommGrpCat.ext
  intro s
  apply Subtype.ext
  funext i
  exact map_apply (fun _ : Γ ↦ 𝟙 F) s i

theorem map_comp (f : Γ → (F ⟶ G)) (g : Γ → (G ⟶ H)) :
    map (fun i ↦ f i ≫ g i) = map f ≫ map g := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  obtain ⟨U⟩ := U
  apply AddCommGrpCat.ext
  intro s
  apply Subtype.ext
  funext i
  refine (map_apply (fun i ↦ f i ≫ g i) s i).trans ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  exact (congrArg ((g i).hom.app (op U)) (map_apply f s i).symm).trans
    (map_apply g ((map f).hom.app (op U) s) i).symm

-- The functor objects must reduce to sheaves in the statement of functor_map.
/-- Uniform coefficient maps give a functor on abelian sheaves. -/
@[expose] def functor (Γ : Type v) [Preorder Γ] :
    TopCat.Sheaf AddCommGrpCat.{max u w} X ⥤ TopCat.Sheaf AddCommGrpCat.{max u v w} X where
  obj F := sheaf F Γ
  map f := map (fun _ ↦ f)
  map_id _ := map_id
  map_comp f g := map_comp (fun _ ↦ f) (fun _ ↦ g)

@[simp]
theorem functor_obj (Γ : Type v) [Preorder Γ] (F : TopCat.Sheaf AddCommGrpCat.{max u w} X) :
    (functor Γ).obj F = sheaf F Γ := by rfl

@[simp]
theorem functor_map (Γ : Type v) [Preorder Γ] (f : F ⟶ G) :
    (functor Γ).map f = map (fun _ ↦ f) := by rfl

/-- The Hahn series sheaf isomorphism induced by coefficient isomorphisms in each degree,
for example dilation. -/
def mapIso (f : Γ → (F ≅ G)) : sheaf F Γ ≅ sheaf G Γ where
  hom := map (fun i ↦ (f i).hom)
  inv := map (fun i ↦ (f i).inv)
  hom_inv_id := by rw [← map_comp]; simp
  inv_hom_id := by rw [← map_comp]; simp

@[simp]
theorem mapIso_hom (f : Γ → (F ≅ G)) : (mapIso f).hom = map (fun i ↦ (f i).hom) := by rfl

@[simp]
theorem mapIso_inv (f : Γ → (F ≅ G)) : (mapIso f).inv = map (fun i ↦ (f i).inv) := by rfl

section
variable {Γ : Type v} [PartialOrder Γ]

/-- On a quasi-compact open the functor acts by the ordinary Hahn series map. -/
@[simp↓]
theorem equiv_map (hU : IsCompact (U : Set X)) (f : F ⟶ G) (s : sections F.obj Γ U) :
    equiv G hU ((map (fun _ : Γ ↦ f)).hom.app (op U) s) =
      (equiv F hU s).map (f.hom.app (op U)).hom := by
  ext i
  rw [HahnSeries.map_coeff, equiv_coeff]
  exact (equiv_coeff G hU _ i).trans (map_apply (fun _ : Γ ↦ f) s i)

-- Simplify before functor_map changes the bundled source and target of the morphism.
@[simp↓]
theorem equiv_functor_map (hU : IsCompact (U : Set X)) (f : F ⟶ G) (s : sections F.obj Γ U) :
    equiv G hU (((functor Γ).map f).hom.app (op U) s) =
      (equiv F hU s).map (f.hom.app (op U)).hom :=
  equiv_map hU f s

end

end TauCeti.Topology.HahnSeriesSheaf
