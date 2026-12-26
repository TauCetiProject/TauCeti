/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import TauCeti.Topology.Sheaves.PushforwardPullback
public import TauCeti.Topology.Spectral.Limits.Descent
import TauCeti.Topology.Spectral.Limits.Detection
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Sections of inverse image sheaves on limits of spectral spaces

Let `X` be the limit of a cofiltered diagram of spectral spaces `X_j` with spectral transition
maps. Let `F` be a sheaf on a stage `X_i`, and let `V` be a compact open subset of `X_i`. Then the
sections over the inverse image of `V` in `X` of the inverse image of `F` are the filtered colimit
over `j ⟶ i` of the sections of the inverse images of `F` on the stages
(`TopCat.Sheaf.isColimitSectionsPullback`). The coefficients are a concrete category, for example
sets, groups or modules. For `V = X_i` this says that cohomology in degree zero
commutes with the limit.

## References

* The Stacks Project, Tag 0A32 (sections) and Tag 0A37 (cohomology).
* SGA 4, Exposé VI, §8.7.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf

universe u

noncomputable section

namespace TopCat.Sheaf

variable (A : Type*) [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]
variable {J : Type u} [SmallCategory J] {D : J ⥤ TopCat.{u}} {c : Cone D} {i : J}
  (F : (D.obj i).Sheaf A)

/-- Pullback of sections from the stage `k` to the limit. -/
private abbrev mapLimit (k : Over i) :
    (pullback A (D.map k.hom)).obj F ⟶
      (pushforward A (c.π.app k.left)).obj ((pullback A (c.π.app i)).obj F) :=
  pullbackToPushforward A (c.π.app k.left) (D.map k.hom) (c.π.app i) (c.w k.hom) F

/-- Pullback of sections from the stage `k` to the stage `l`. -/
private abbrev mapStage {k l : Over i} (a : l ⟶ k) :
    (pullback A (D.map k.hom)).obj F ⟶
      (pushforward A (D.map a.left)).obj ((pullback A (D.map l.hom)).obj F) :=
  pullbackToPushforward A (D.map a.left) (D.map k.hom) (D.map l.hom)
    (by rw [← D.map_comp, Over.w]) F

/-- The section `t` over the open `M` of the stage `k` induces the section `s` of the limit. -/
private def Induces {V : Opens (D.obj i)}
    (s : ToType (((pullback A (c.π.app i)).obj F).presheaf.obj
      (op ((Opens.map (c.π.app i)).obj V))))
    (k : Over i) (M : Opens (D.obj k.left))
    (t : ToType (((pullback A (D.map k.hom)).obj F).presheaf.obj (op M))) : Prop :=
  ∀ (x : c.pt) (hx : c.π.app k.left x ∈ M) (hV : c.π.app i x ∈ V),
    ((pullback A (c.π.app i)).obj F).presheaf.germ ((Opens.map (c.π.app k.left)).obj M) x hx
        ((mapLimit A F k).hom.app (op M) t) =
      ((pullback A (c.π.app i)).obj F).presheaf.germ ((Opens.map (c.π.app i)).obj V) x hV s

/-- On the set `K` of points of the limit, the section `s` is induced by a section over a compact
open of a stage. -/
private def IsInducedOn {V : Opens (D.obj i)}
    (s : ToType (((pullback A (c.π.app i)).obj F).presheaf.obj
      (op ((Opens.map (c.π.app i)).obj V)))) (K : Set c.pt) : Prop :=
  ∃ (k : Over i) (M : Opens (D.obj k.left))
    (t : ToType (((pullback A (D.map k.hom)).obj F).presheaf.obj (op M))),
    IsCompact (M : Set (D.obj k.left)) ∧ M ≤ (Opens.map (D.map k.hom)).obj V ∧
      Induces A F s k M t ∧ K ⊆ c.π.app k.left ⁻¹' M

private theorem w_apply {k l : Over i} (a : l ⟶ k) (x : c.pt) :
    D.map a.left (c.π.app l.left x) = c.π.app k.left x := by
  rw [← ConcreteCategory.comp_apply, c.w]

private theorem Induces.toStage {V : Opens (D.obj i)}
    {s : ToType (((pullback A (c.π.app i)).obj F).presheaf.obj
      (op ((Opens.map (c.π.app i)).obj V)))}
    {k l : Over i} (a : l ⟶ k) {M : Opens (D.obj k.left)}
    {t : ToType (((pullback A (D.map k.hom)).obj F).presheaf.obj (op M))}
    (h : Induces A F s k M t) :
    Induces A F s l ((Opens.map (D.map a.left)).obj M) ((mapStage A F a).hom.app (op M) t) := by
  intro x hx hV
  have hx' : c.π.app k.left x ∈ M := by rw [← w_apply a x]; exact hx
  exact (germ_pullbackToPushforward_comp A _ _ _ (c.w a.left) _ _ _ _ _ _ F t hx hx').trans
    (h x hx' hV)

variable [IsCofiltered J] [∀ j, SpectralSpace (D.obj j)]
  (hD : ∀ {j k : J} (f : j ⟶ k), IsSpectralMap (D.map f)) (hc : IsLimit c)

include hD hc

/-- Two sections over a compact open of a stage which have the same germs at the points of the
limit have the same germs on a later stage. -/
private theorem exists_stage_germ_eq {k : Over i} {M N : Opens (D.obj k.left)}
    (hM : IsCompact (M : Set (D.obj k.left))) (hN : IsCompact (N : Set (D.obj k.left)))
    (s : ToType (((pullback A (D.map k.hom)).obj F).presheaf.obj (op M)))
    (t : ToType (((pullback A (D.map k.hom)).obj F).presheaf.obj (op N)))
    (h : ∀ (x : c.pt) (hs : c.π.app k.left x ∈ M) (ht : c.π.app k.left x ∈ N),
      ((pullback A (D.map k.hom)).obj F).presheaf.germ M _ hs s =
        ((pullback A (D.map k.hom)).obj F).presheaf.germ N _ ht t) :
    ∃ (l : Over i) (a : l ⟶ k), ∀ (y : D.obj l.left) (hs : D.map a.left y ∈ M)
      (ht : D.map a.left y ∈ N),
      ((pullback A (D.map k.hom)).obj F).presheaf.germ M _ hs s =
        ((pullback A (D.map k.hom)).obj F).presheaf.germ N _ ht t := by
  let E : Set (D.obj k.left) := {x | ∃ (hs : x ∈ M) (ht : x ∈ N),
    ((pullback A (D.map k.hom)).obj F).presheaf.germ M x hs s =
      ((pullback A (D.map k.hom)).obj F).presheaf.germ N x ht t}
  have hE : IsOpen E := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hs, ht, hst⟩
    obtain ⟨W, hxW, iM, iN, hW⟩ := germ_eq _ x hs ht s t hst
    exact ⟨W, fun y hy ↦ ⟨iM.le hy, iN.le hy, germ_ext _ W hy iM iN hW⟩, W.isOpen, hxW⟩
  obtain ⟨j, b, hb⟩ := exists_preimage_eq_empty_of_isProConstructible.{u, u} D hD c hc
    (((hM.isProConstructible M.isOpen).inter (hN.isProConstructible N.isOpen)).inter
      hE.isClosed_compl.isProConstructible)
    (Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ hx.2 ⟨hx.1.1, hx.1.2, h x hx.1.1 hx.1.2⟩)
  refine ⟨Over.mk (b ≫ k.hom), Over.homMk b, fun y hs ht ↦ ?_⟩
  by_contra hne
  exact Set.eq_empty_iff_forall_notMem.1 hb y ⟨⟨hs, ht⟩, fun ⟨_, _, h⟩ ↦ hne h⟩

/-- If two sections over compact opens of a stage induce `s`, then a section over the union of
their inverse images on a later stage induces `s`. -/
private theorem Induces.exists_sup {V : Opens (D.obj i)}
    {s : ToType (((pullback A (c.π.app i)).obj F).presheaf.obj
      (op ((Opens.map (c.π.app i)).obj V)))}
    {k : Over i} {M N : Opens (D.obj k.left)}
    (hM : IsCompact (M : Set (D.obj k.left))) (hN : IsCompact (N : Set (D.obj k.left)))
    (hMV : M ≤ (Opens.map (D.map k.hom)).obj V)
    {t : ToType (((pullback A (D.map k.hom)).obj F).presheaf.obj (op M))}
    {t' : ToType (((pullback A (D.map k.hom)).obj F).presheaf.obj (op N))}
    (h : Induces A F s k M t) (h' : Induces A F s k N t') :
    ∃ (l : Over i) (a : l ⟶ k) (r : ToType (((pullback A (D.map l.hom)).obj F).presheaf.obj
      (op ((Opens.map (D.map a.left)).obj M ⊔ (Opens.map (D.map a.left)).obj N)))),
      Induces A F s l _ r := by
  obtain ⟨l, a, hla⟩ := exists_stage_germ_eq A F hD hc hM hN t t' fun x hs ht ↦ by
    have hV : c.π.app i x ∈ V := by
      rw [← c.w k.hom]; exact hMV hs
    exact (germ_pullbackToPushforward_eq_iff A _ _ _ (c.w k.hom) F t t' hs ht).1
      ((h x hs hV).trans (h' x ht hV).symm)
  let U₀ : Bool → Opens (D.obj k.left) := fun b ↦ b.rec N M
  let r₀ : ∀ b, ToType (((pullback A (D.map k.hom)).obj F).presheaf.obj (op (U₀ b))) :=
    fun b ↦ b.rec t' t
  let U : Bool → Opens (D.obj l.left) := fun b ↦ (Opens.map (D.map a.left)).obj (U₀ b)
  let r : ∀ b, ToType (((pullback A (D.map l.hom)).obj F).presheaf.obj (op (U b))) :=
    fun b ↦ (mapStage A F a).hom.app (op (U₀ b)) (r₀ b)
  have hr₀ : ∀ b, Induces A F s k (U₀ b) (r₀ b) := by
    rintro (_ | _)
    exacts [h', h]
  have hr (b : Bool) : Induces A F s l (U b) (r b) := (hr₀ b).toStage A F a
  have hcomp₀ : ∀ (b b' : Bool) (y : D.obj l.left) (hb : D.map a.left y ∈ U₀ b)
      (hb' : D.map a.left y ∈ U₀ b'),
      ((pullback A (D.map k.hom)).obj F).presheaf.germ _ _ hb (r₀ b) =
        ((pullback A (D.map k.hom)).obj F).presheaf.germ _ _ hb' (r₀ b') := by
    rintro (_ | _) (_ | _) y hb hb'
    exacts [rfl, (hla y hb' hb).symm, hla y hb hb', rfl]
  have hcomp (b b' : Bool) (y : D.obj l.left) (hb : y ∈ U b) (hb' : y ∈ U b') :
      ((pullback A (D.map l.hom)).obj F).presheaf.germ _ y hb (r b) =
        ((pullback A (D.map l.hom)).obj F).presheaf.germ _ y hb' (r b') :=
    (germ_pullbackToPushforward_eq_iff A _ _ _ _ F (r₀ b) (r₀ b') hb hb').2
      (hcomp₀ b b' y hb hb')
  have hle : ∀ b, U b ≤ (Opens.map (D.map a.left)).obj M ⊔ (Opens.map (D.map a.left)).obj N
    | true => le_sup_left
    | false => le_sup_right
  obtain ⟨q, hq, -⟩ := ((pullback A (D.map l.hom)).obj F).existsUnique_gluing' U _
    (fun b ↦ homOfLE (hle b)) (sup_le (le_iSup U true) (le_iSup U false)) r fun b b' ↦
      section_ext _ _ _ _ fun y hy ↦ by
        rw [germ_res_apply, germ_res_apply]
        exact hcomp b b' y hy.1 hy.2
  refine ⟨l, a, q, fun x hx hV ↦ ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, c.π.app l.left x ∈ U b := hx.elim (⟨true, ·⟩) (⟨false, ·⟩)
  refine ((germ_pullbackToPushforward_eq_iff A _ _ _ _ F q (r b) hx hb).2 ?_).trans (hr b x hb hV)
  rw [← hq b, germ_res_apply]

private theorem IsInducedOn.union {V : Opens (D.obj i)}
    {s : ToType (((pullback A (c.π.app i)).obj F).presheaf.obj
      (op ((Opens.map (c.π.app i)).obj V)))} {K K' : Set c.pt}
    (h : IsInducedOn A F s K) (h' : IsInducedOn A F s K') : IsInducedOn A F s (K ∪ K') := by
  obtain ⟨k, M, t, hM, hMV, ht, hle⟩ := h
  obtain ⟨k', M', t', hM', hMV', ht', hle'⟩ := h'
  have hcpt {l l' : Over i} (a : l' ⟶ l) {N : Opens (D.obj l.left)}
      (hN : IsCompact (N : Set (D.obj l.left))) :
      IsCompact (((Opens.map (D.map a.left)).obj N : Opens _) : Set (D.obj l'.left)) :=
    (hD a.left).isCompact_preimage_of_isOpen N.isOpen hN
  have hpre {l l' : Over i} (a : l' ⟶ l) {N : Opens (D.obj l.left)}
      (hN : N ≤ (Opens.map (D.map l.hom)).obj V) :
      (Opens.map (D.map a.left)).obj N ≤ (Opens.map (D.map l'.hom)).obj V := fun y hy ↦ by
    have h : D.map l.hom (D.map a.left y) ∈ V := hN hy
    rwa [← ConcreteCategory.comp_apply, ← D.map_comp, Over.w] at h
  let a := IsCofiltered.minToLeft k k'
  let a' := IsCofiltered.minToRight k k'
  obtain ⟨l, b, r, hr⟩ := (ht.toStage A F a).exists_sup A F hD hc (hcpt a hM) (hcpt a' hM')
    (hpre a hMV) (ht'.toStage A F a')
  refine ⟨l, _, r, (hcpt b (hcpt a hM)).union (hcpt b (hcpt a' hM')),
    sup_le (hpre b (hpre a hMV)) (hpre b (hpre a' hMV')), hr, ?_⟩
  rintro x (hx | hx)
  · refine Or.inl ?_
    change D.map a.left (D.map b.left (c.π.app l.left x)) ∈ M
    rw [w_apply, w_apply]; exact hle hx
  · refine Or.inr ?_
    change D.map a'.left (D.map b.left (c.π.app l.left x)) ∈ M'
    rw [w_apply, w_apply]; exact hle' hx

/-- Every point of the inverse image of `V` has a neighbourhood that comes from a compact open of a
stage on which a section induces `s`. -/
private theorem exists_induces_of_mem {V : Opens (D.obj i)}
    (s : ToType (((pullback A (c.π.app i)).obj F).presheaf.obj
      (op ((Opens.map (c.π.app i)).obj V)))) (x : c.pt) (hx : c.π.app i x ∈ V) :
    ∃ (k : Over i) (M : Opens (D.obj k.left))
      (t : ToType (((pullback A (D.map k.hom)).obj F).presheaf.obj (op M))),
      IsCompact (M : Set (D.obj k.left)) ∧ M ≤ (Opens.map (D.map k.hom)).obj V ∧
        Induces A F s k M t ∧ c.π.app k.left x ∈ M := by
  obtain ⟨W₀, hW₀, σ₀, hσ₀⟩ := exists_germ_pullback_eq A (c.π.app i) F s (x := x) hx
  obtain ⟨W, ⟨hWo, hWc⟩, hxW, hWV⟩ := PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open
    (show c.π.app i x ∈ (W₀ ⊓ V : Opens (D.obj i)) from ⟨hW₀, hx⟩) (W₀ ⊓ V).isOpen
  lift W to Opens (D.obj i) using hWo
  let σ := F.presheaf.map (homOfLE fun y hy ↦ (hWV hy).1 : W ⟶ W₀).op σ₀
  have hσ : ((pullback A (c.π.app i)).obj F).presheaf.germ _ x hx s =
      ((pullback A (c.π.app i)).obj F).presheaf.germ ((Opens.map (c.π.app i)).obj W) x hxW
        (((pullbackPushforwardAdjunction A (c.π.app i)).unit.app F).hom.app (op W) σ) :=
    hσ₀.trans ((pullbackPushforwardAdjunction_unit_app_hom_app_germ_apply A (c.π.app i) F W x hxW
      σ).trans (congrArg _ (germ_res_apply F.presheaf _ _ hxW σ₀))).symm
  obtain ⟨N, hxN, iV, iW, hN⟩ := germ_eq _ x _ _ _ _ hσ
  obtain ⟨-, ⟨j, M₀, hM₀, hM₀c, rfl⟩, hxM₀, hM₀N⟩ :=
    (isTopologicalBasis_isOpen_isCompact_preimage_of_isLimit.{u, u} D c
      hc).exists_subset_of_mem_open hxN N.isOpen
  let k : Over i := Over.mk (IsCofiltered.minToRight j i)
  let b : k.left ⟶ j := IsCofiltered.minToLeft j i
  let M : Opens (D.obj k.left) :=
    (Opens.map (D.map b)).obj ⟨M₀, hM₀⟩ ⊓ (Opens.map (D.map k.hom)).obj W
  let t := ((pullback A (D.map k.hom)).obj F).presheaf.map (homOfLE inf_le_right :
    M ⟶ (Opens.map (D.map k.hom)).obj W).op
      (((pullbackPushforwardAdjunction A (D.map k.hom)).unit.app F).hom.app (op W) σ)
  have hb (y : c.pt) : D.map b (c.π.app k.left y) = c.π.app j y := by
    rw [← ConcreteCategory.comp_apply, c.w]
  have hk (y : c.pt) : D.map k.hom (c.π.app k.left y) = c.π.app i y := by
    rw [← ConcreteCategory.comp_apply, c.w]
  refine ⟨k, M, t, ?_, fun y hy ↦ (hWV hy.2).2, fun y hy hV ↦ ?_, ?_, ?_⟩
  · exact ((hD b).isCompact_preimage_of_isOpen hM₀ hM₀c).inter_of_isOpen
      ((hD k.hom).isCompact_preimage_of_isOpen W.isOpen hWc) (hM₀.preimage (hD b).continuous)
      (W.isOpen.preimage (hD k.hom).continuous)
  · have hyN : y ∈ N := hM₀N (by rw [Set.mem_preimage, ← hb y]; exact hy.1)
    have hyW : c.π.app i y ∈ W := by rw [← hk y]; exact hy.2
    refine (germ_pullbackToPushforward A _ _ _ _ F t hy σ hy.2 hyW ?_).trans ?_
    · exact (germ_res_apply _ _ _ hy _).trans
        (pullbackPushforwardAdjunction_unit_app_hom_app_germ_apply A (D.map k.hom) F W _ hy.2 σ)
    · exact (pullbackPushforwardAdjunction_unit_app_hom_app_germ_apply A (c.π.app i) F W y hyW
        σ).symm.trans (germ_ext _ N hyN iV iW hN).symm
  · change D.map b (c.π.app k.left x) ∈ M₀
    rw [hb x]; exact hxM₀
  · change D.map k.hom (c.π.app k.left x) ∈ W
    rw [hk x]; exact hxW

/-- Every section over the inverse image of a compact open `V` is induced by a section over the
inverse image of `V` in a stage. -/
private theorem exists_induces {V : Opens (D.obj i)} (hV : IsCompact (V : Set (D.obj i)))
    (s : ToType (((pullback A (c.π.app i)).obj F).presheaf.obj
      (op ((Opens.map (c.π.app i)).obj V)))) :
    ∃ (k : Over i) (t : ToType (((pullback A (D.map k.hom)).obj F).presheaf.obj
      (op ((Opens.map (D.map k.hom)).obj V)))), Induces A F s k _ t := by
  obtain ⟨k, M, t, hM, -, ht, hle⟩ : IsInducedOn A F s (c.π.app i ⁻¹' V) := by
    refine ((isSpectralMap_of_isLimit_π.{u, u} D hD c hc i).isCompact_preimage_of_isOpen V.isOpen
      hV).induction_on (p := IsInducedOn A F s) ?_ ?_ ?_ ?_
    · obtain ⟨t, -, -⟩ := ((pullback A (D.map (𝟙 i))).obj F).existsUnique_gluing'
        (fun e : Empty ↦ e.elim) ⊥ (fun e ↦ e.elim) bot_le (fun e ↦ e.elim) (fun e ↦ e.elim)
      exact ⟨Over.mk (𝟙 i), ⊥, t, isCompact_empty, bot_le, fun _ hx ↦ hx.elim, Set.empty_subset _⟩
    · rintro K K' hK ⟨k, M, t, hM, hMV, ht, hle⟩
      exact ⟨k, M, t, hM, hMV, ht, hK.trans hle⟩
    · exact fun K K' h h' ↦ h.union A F hD hc h'
    · intro x hx
      obtain ⟨k, M, t, hM, hMV, ht, hxM⟩ := exists_induces_of_mem A F hD hc s x hx
      exact ⟨_, mem_nhdsWithin_of_mem_nhds ((M.isOpen.preimage
        (c.π.app k.left).hom.continuous).mem_nhds hxM), k, M, t, hM, hMV, ht, subset_rfl⟩
  obtain ⟨j, b, hb⟩ := exists_preimage_subset_of_isConstructible.{u, u} D hD c hc
    (s := D.map k.hom ⁻¹' V) (t := M)
    (((hD k.hom).isCompact_preimage_of_isOpen V.isOpen hV).isConstructible
      (V.isOpen.preimage (hD k.hom).continuous)) (hM.isConstructible M.isOpen) fun x hx ↦ hle (by
        rwa [Set.mem_preimage, Set.mem_preimage, ← ConcreteCategory.comp_apply, c.w] at hx)
  let l : Over i := Over.mk (b ≫ k.hom)
  let a : l ⟶ k := Over.homMk b
  have hVM : (Opens.map (D.map l.hom)).obj V ≤ (Opens.map (D.map a.left)).obj M := fun y hy ↦
    hb (by
      change D.map (b ≫ k.hom) y ∈ V at hy
      rwa [D.map_comp, ConcreteCategory.comp_apply] at hy)
  refine ⟨l, ((pullback A (D.map l.hom)).obj F).presheaf.map (homOfLE hVM).op
    ((mapStage A F a).hom.app (op M) t), fun x hx hxV ↦ ?_⟩
  refine ((germ_pullbackToPushforward_eq_iff A _ _ _ _ F _ _ hx (hVM hx)).2 ?_).trans
    (ht.toStage A F a x (hVM hx) hxV)
  exact germ_res_apply _ _ _ hx _

/-- **Sections of inverse images on a limit of spectral spaces.** Let `c` be a limit cone over a
cofiltered diagram `D` of spectral spaces with spectral transition maps, `F` a sheaf on `D.obj i`
and `V` a compact open subset of `D.obj i`. The sections over the inverse image of `V` in the limit
of the inverse image of `F` are the colimit over `j ⟶ i` of the sections over the inverse image of
`V` in `D.obj j` of the inverse image of `F`. The maps are pullback of sections. -/
def isColimitSectionsPullback (V : Opens (D.obj i)) (hV : IsCompact (V : Set (D.obj i))) :
    IsColimit ((pushforwardPullback A F ⋙ Sheaf.forget A (D.obj i) ⋙
      (evaluation _ A).obj (op V)).mapCocone ((Over.conePost D i).obj c).op) := by
  have : ReflectsColimitsOfShape (Over i)ᵒᵖ (CategoryTheory.forget A) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  refine isColimitOfReflects (CategoryTheory.forget A)
    (Types.FilteredColimit.isColimitOf' _ _ (fun s ↦ ?_) fun k t t' h ↦ ?_)
  · obtain ⟨k, t, ht⟩ := exists_induces A F hD hc hV s
    refine ⟨op k, t, section_ext ((pullback A (c.π.app i)).obj F) _ _ _ fun x hx ↦ ?_⟩
    have hx' : D.map k.hom (c.π.app k.left x) ∈ V := by
      rw [← ConcreteCategory.comp_apply, c.w]; exact hx
    exact ((germ_pushforwardPullbackMap_app A _ _ _ _ F V t hx hx').trans (ht x hx' hx)).symm
  · have hcpt : IsCompact (((Opens.map (D.map k.unop.hom)).obj V : Opens _) :
        Set (D.obj k.unop.left)) := (hD k.unop.hom).isCompact_preimage_of_isOpen V.isOpen hV
    obtain ⟨l, a, hla⟩ := exists_stage_germ_eq A F hD hc (k := k.unop) hcpt hcpt t t'
      fun x hx _ ↦ by
        have hx' : c.π.app i x ∈ V := by
          rw [← c.w k.unop.hom]; exact hx
        refine (germ_pullbackToPushforward_eq_iff A _ _ _ (c.w k.unop.hom) F t t' hx hx).1 ?_
        exact (germ_pushforwardPullbackMap_app A _ _ _ _ F V t hx' hx).symm.trans
          ((congrArg (((pullback A (c.π.app i)).obj F).presheaf.germ _ x hx') h).trans
            (germ_pushforwardPullbackMap_app A _ _ _ _ F V t' hx' hx))
    refine ⟨op l, a.op, section_ext ((pullback A (D.map l.hom)).obj F) _ _ _ fun y hy ↦ ?_⟩
    have hy' : D.map k.unop.hom (D.map a.left y) ∈ V := by
      rw [← ConcreteCategory.comp_apply, ← D.map_comp, Over.w]; exact hy
    exact (germ_pushforwardPullbackMap_app A _ _ _ _ F V t hy hy').trans
      (((germ_pullbackToPushforward_eq_iff A _ _ _ _ F t t' hy' hy').2 (hla y hy' hy')).trans
        (germ_pushforwardPullbackMap_app A _ _ _ _ F V t' hy hy').symm)

end TopCat.Sheaf
