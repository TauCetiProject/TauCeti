/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

namespace TopCat.Sheaf

variable {X : TopCat.{u}} (F : Sheaf AddCommGrpCat.{max u w} X) {Γ : Type v}
  {U V W : Opens X}

namespace HahnSeries

/-- Apply the restriction of the coefficient sheaf in every degree. -/
@[expose] def restrict (h : V ≤ U) (s : Γ → F.obj.obj (op U)) : Γ → F.obj.obj (op V) :=
  fun i ↦ F.obj.map (homOfLE h).op (s i)

theorem restrict_restrict (h : V ≤ U) (k : W ≤ V) (s : Γ → F.obj.obj (op U)) :
    restrict F k (restrict F h s) = restrict F (k.trans h) s := by
  funext i
  simp only [restrict, ← ConcreteCategory.comp_apply, ← F.obj.map_comp]
  rfl

theorem support_restrict_subset (h : V ≤ U) (s : Γ → F.obj.obj (op U)) :
    Function.support (restrict F h s) ⊆ Function.support s := by
  intro i hi he
  exact hi (by simp [restrict, he])

variable [PartialOrder Γ]

variable (Γ) in
/-- Series of sections that have partially well-ordered support near every point. -/
@[expose] def sections (U : Opens X) : AddSubgroup (Γ → F.obj.obj (op U)) where
  carrier := {s | ∀ x ∈ U, ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧
    (Function.support (restrict F h s)).IsPWO}
  zero_mem' := by
    intro x hx
    refine ⟨U, le_rfl, hx, ?_⟩
    exact (show (Function.support (0 : Γ → F.obj.obj (op U))).IsPWO by simp).mono
      (support_restrict_subset F _ _)
  add_mem' := by
    intro s t hs ht x hx
    obtain ⟨V, hV, hv, hs⟩ := hs x hx
    obtain ⟨W, hW, hw, ht⟩ := ht x hx
    refine ⟨V ⊓ W, inf_le_left.trans hV, ⟨hv, hw⟩, ?_⟩
    have h₁ := hs.mono (support_restrict_subset F (inf_le_left (b := W)) _)
    have h₂ := ht.mono (support_restrict_subset F (inf_le_right (a := V)) _)
    rw [restrict_restrict] at h₁ h₂
    have hadd : restrict F (inf_le_left.trans hV : V ⊓ W ≤ U) (s + t) =
        restrict F (inf_le_left.trans hV) s + restrict F (inf_le_right.trans hW) t := by
      funext i
      simp [restrict]
    rw [hadd]
    exact (h₁.union h₂).mono (Function.support_add ..)
  neg_mem' := by
    intro s hs x hx
    obtain ⟨V, h, hv, hs⟩ := hs x hx
    refine ⟨V, h, hv, hs.mono ?_⟩
    exact fun i hi he ↦ hi (by simpa [restrict] using he)

theorem restrict_mem (h : V ≤ U) (s : sections F Γ U) :
    restrict F h s.val ∈ sections F Γ V := by
  intro x hx
  obtain ⟨W, k, hw, hs⟩ := s.property x (h hx)
  refine ⟨V ⊓ W, inf_le_left, ⟨hx, hw⟩, ?_⟩
  have he := hs.mono (support_restrict_subset F (inf_le_right (a := V)) _)
  rw [restrict_restrict] at he ⊢
  exact he

variable (Γ)

/-- The presheaf of coefficient families with locally partially well-ordered support. -/
@[expose] def presheaf : Presheaf AddCommGrpCat.{max u v w} X where
  obj U := AddCommGrpCat.of (sections F Γ U.unop)
  map f := AddCommGrpCat.ofHom
    { toFun := fun s ↦ ⟨restrict F f.unop.le s.val, restrict_mem F f.unop.le s⟩
      map_zero' := by
        apply Subtype.ext
        funext i
        simp [restrict]
      map_add' := by
        intro s t
        apply Subtype.ext
        funext i
        simp [restrict] }
  map_id U := by
    apply AddCommGrpCat.ext
    intro s
    apply Subtype.ext
    funext i
    change F.obj.map (𝟙 U) _ = _
    rw [F.obj.map_id]
    rfl
  map_comp f g := by
    apply AddCommGrpCat.ext
    intro s
    exact Subtype.ext (restrict_restrict F f.unop.le g.unop.le s.val).symm

theorem isSheaf_presheaf : (presheaf F Γ).IsSheaf := by
  refine (Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun ι U s hs ↦ ?_
  have hc (a : Γ) : Presheaf.IsCompatible F.obj U (fun i ↦ (s i).val a) := by
    intro i j
    exact congrArg (fun t : sections F Γ (U i ⊓ U j) ↦ t.val a) (hs i j)
  choose t ht hu using fun a ↦ F.existsUnique_gluing U _ (hc a)
  have he (i : ι) : restrict F (le_iSup U i) t = (s i).val := funext fun a ↦ ht a i
  have hm : t ∈ sections F Γ (iSup U) := by
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    obtain ⟨V, h, hv, hV⟩ := (s i).property x hi
    refine ⟨V, h.trans (le_iSup U i), hv, ?_⟩
    rw [← restrict_restrict F (le_iSup U i) h, he]
    exact hV
  refine ⟨⟨t, hm⟩, fun i ↦ Subtype.ext (he i), ?_⟩
  intro z hz
  apply Subtype.ext
  funext a
  exact hu a (z.val a) fun i ↦ congrArg (fun r : sections F Γ (U i) ↦ r.val a) (hz i)

/-- The Hahn series sheaf associated to an abelian sheaf. -/
@[expose] def sheaf : Sheaf AddCommGrpCat.{max u v w} X :=
  ⟨presheaf F Γ, isSheaf_presheaf F Γ⟩

variable {Γ}

/-- A finite subcover bounds the support by a finite union of partially well-ordered sets. -/
theorem isPWO_support (hU : IsCompact (U : Set X)) (s : sections F Γ U) :
    (Function.support s.val).IsPWO := by
  classical
  choose V h hv hs using fun x : U ↦ s.property x x.property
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
  refine F.eq_of_locally_eq' (fun i : t ↦ V i) U (fun i ↦ homOfLE (h i)) hc _ _ ?_
  intro i
  rw [map_zero]
  by_contra he
  exact hn (Finset.le_sup (f := fun x ↦ Function.support (restrict F (h x) s.val))
    i.property he)

/-- Over a quasi-compact open the support condition is global. -/
@[expose] def equiv (hU : IsCompact (U : Set X)) :
    sections F Γ U ≃+ HahnSeries Γ (F.obj.obj (op U)) where
  toFun s := ⟨s.val, isPWO_support F hU s⟩
  invFun s := ⟨s.coeff, fun _ hx ↦ ⟨U, le_rfl, hx,
    s.isPWO_support.mono (support_restrict_subset F _ _)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem equiv_coeff (hU : IsCompact (U : Set X)) (s : sections F Γ U) (i : Γ) :
    (equiv F hU s).coeff i = s.val i := rfl

/-- On quasi-compact opens the comparison commutes with restriction. -/
theorem equiv_restrict (hU : IsCompact (U : Set X)) (hV : IsCompact (V : Set X)) (h : V ≤ U)
    (s : sections F Γ U) :
    equiv F hV ((sheaf F Γ).obj.map (homOfLE h).op s) =
      (equiv F hU s).map (F.obj.map (homOfLE h).op).hom := by
  ext
  rfl

variable {F} {G H : Sheaf AddCommGrpCat.{max u w} X}

/-- A morphism in each degree acts on sections since it can only shrink local support. -/
theorem map_mem (f : Γ → (F ⟶ G)) (s : sections F Γ U) :
    (fun i ↦ (f i).hom.app (op U) (s.val i)) ∈ sections G Γ U := by
  intro x hx
  obtain ⟨V, h, hv, hs⟩ := s.property x hx
  refine ⟨V, h, hv, hs.mono ?_⟩
  intro i hi he
  apply hi
  change F.obj.map (homOfLE h).op (s.val i) = 0 at he
  simp only [restrict, ← ConcreteCategory.comp_apply, ← (f i).hom.naturality]
  rw [ConcreteCategory.comp_apply, he, map_zero]

/-- Apply a possibly different morphism of coefficient sheaves in each degree. -/
@[expose] def map (f : Γ → (F ⟶ G)) : sheaf F Γ ⟶ sheaf G Γ where
  hom :=
    { app U := AddCommGrpCat.ofHom
        { toFun := fun s ↦ ⟨_, map_mem f s⟩
          map_zero' := by
            apply Subtype.ext
            funext i
            exact map_zero ((f i).hom.app U).hom
          map_add' := by
            intro s t
            apply Subtype.ext
            funext i
            exact map_add ((f i).hom.app U).hom _ _ }
      naturality U V h := by
        apply AddCommGrpCat.ext
        intro s
        apply Subtype.ext
        funext i
        exact ConcreteCategory.congr_hom ((f i).hom.naturality h) (s.val i) }

@[simp]
theorem map_apply (f : Γ → (F ⟶ G)) (s : sections F Γ U) (i : Γ) :
    ((map f).hom.app (op U) s).val i = (f i).hom.app (op U) (s.val i) := rfl

@[simp]
theorem map_id : map (fun _ : Γ ↦ 𝟙 F) = 𝟙 (sheaf F Γ) := rfl

theorem map_comp (f : Γ → (F ⟶ G)) (g : Γ → (G ⟶ H)) :
    map (fun i ↦ f i ≫ g i) = map f ≫ map g := rfl

/-- Uniform coefficient maps give a functor on abelian sheaves. -/
@[expose] def functor (Γ : Type v) [PartialOrder Γ] :
    Sheaf AddCommGrpCat.{max u w} X ⥤ Sheaf AddCommGrpCat.{max u v w} X where
  obj F := sheaf F Γ
  map f := map (fun _ ↦ f)
  map_id _ := map_id
  map_comp f g := map_comp (fun _ ↦ f) (fun _ ↦ g)

/-- A family of changes of coefficients, for example dilation in each degree. -/
@[expose] def mapIso (f : Γ → (F ≅ G)) : sheaf F Γ ≅ sheaf G Γ where
  hom := map (fun i ↦ (f i).hom)
  inv := map (fun i ↦ (f i).inv)
  hom_inv_id := by rw [← map_comp]; simp
  inv_hom_id := by rw [← map_comp]; simp

/-- On a quasi-compact open the functor acts by the ordinary Hahn series map. -/
theorem equiv_map (hU : IsCompact (U : Set X)) (f : F ⟶ G) (s : sections F Γ U) :
    equiv G hU (((functor Γ).map f).hom.app (op U) s) =
      (equiv F hU s).map (f.hom.app (op U)).hom := by
  ext
  rfl

end HahnSeries
end TopCat.Sheaf
