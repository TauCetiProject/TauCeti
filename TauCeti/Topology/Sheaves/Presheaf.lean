/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import TauCeti.Topology.Sheaves.CoverSystems
import TauCeti.CategoryTheory.Thin
import TauCeti.Order.CompleteBooleanAlgebra

/-!
# Pullback and gluing of presheaf sections

A family of sections over opens is compatible as soon as any two of its sections are restrictions
of a common section, and two sections of a sheaf, valued in a concrete category whose forgetful
functor preserves pullbacks, that agree on the intersection of their domains glue to a unique
section over the union.

Since the category of opens is thin, the restriction maps themselves obey the identities of
`TauCeti/CategoryTheory/Thin.lean` (`CategoryTheory.Functor.map_comp_map_eq`,
`CategoryTheory.Functor.map_eq_id`, `CategoryTheory.Functor.map_map_apply`, ...), which hold for
any functor out of a thin category.

## Main results

* `TopCat.Presheaf.pullbackPushforwardAdjunction_unit_app_app_comp_map`: the adjunction unit
  followed by restriction is the pointwise pullback colimit map.
* `TopCat.Presheaf.isCompatible_of_forall_exists_map_eq`: a family of sections, any two of which are
  restrictions of a common section, is compatible.
* `TopCat.Presheaf.exists_isCompatible_refinement_of_locally_eq`: locally agreeing sections
  become compatible on a refinement if the cover admits a locally finite shrinking and
  the empty open has at most one section.
* `TopCat.Presheaf.IsSheaf.existsUnique_gluing_sup`: two sections of a sheaf that agree on the
  intersection of their domains glue to a unique section over the union.
* `TopCat.Presheaf.IsSheaf.existsUnique_gluing_of_sup_eq`: the same over any open equal to it.
* `TopCat.Presheaf.IsSheaf.eq_of_locally_eq_inf`: two sections of a sheaf over `U' ≤ ⨆ k, U k`
  that agree on each `U' ⊓ U k` are equal.
* `TopCat.Presheaf.map_homOfLE_injective_of_eq`: restriction along an inclusion of equal opens is
  injective.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

namespace TopCat.Presheaf

universe w v u

variable {C : Type u} [Category.{v} C] {T : TopCat.{w}}

/-- The unit of presheaf pullback followed by restriction along `g.hom` is the corresponding leg
of the pointwise left Kan extension cocone. -/
lemma pullbackPushforwardAdjunction_unit_app_app_comp_map [HasColimits C]
    {X Y : TopCat.{v}} (f : X ⟶ Y) (F : Y.Presheaf C) {W : (Opens X)ᵒᵖ}
    (g : CostructuredArrow (Opens.map f).op W) :
    ((pullbackPushforwardAdjunction C f).unit.app F).app g.left ≫
      ((pullback C f).obj F).map g.hom =
    ((Functor.LeftExtension.mk _ ((Opens.map f).op.leftKanExtensionUnit F)).coconeAt W).ι.app
      g := by
  rw [pullbackPushforwardAdjunction, Functor.lanAdjunction_unit,
    Functor.LeftExtension.coconeAt_ι_app]
  -- Both constructions use the chosen left Kan extension and its unit.
  simp only [Functor.lanUnit, Functor.LeftExtension.mk, StructuredArrow.mk_hom_eq_self,
    StructuredArrow.mk_right, pullback, Functor.lan]

/-- A family of sections is compatible as soon as any two of its sections are restrictions of a
common section over an open containing both of their domains. -/
theorem isCompatible_of_forall_exists_map_eq {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] {F : Presheaf C T}
    {ι : Type*} {U : ι → Opens T} {sf : ∀ i, ToType (F.obj (op (U i)))}
    (h : ∀ i j, ∃ (W : Opens T) (t : ToType (F.obj (op W))) (hiW : U i ≤ W) (hjW : U j ≤ W),
      F.map (homOfLE hiW).op t = sf i ∧ F.map (homOfLE hjW).op t = sf j) :
    IsCompatible F U sf := by
  intro i j
  obtain ⟨W, t, hiW, hjW, hi, hj⟩ := h i j
  rw [← hi, ← hj]
  exact F.map_map_apply_eq_map_map_apply _ _ _ _ t

open Topology TauCeti.Topology in
/-- If a cover admits a locally finite open shrinking, sections that agree locally on each
overlap become compatible after refinement. The presheaf need not be separated. We require at
most one section on the empty open to handle disjoint members of the refinement.

The neighborhood argument is adapted from
[SubdivisionCochain.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/SubdivisionCochain.lean#L544-L650).
-/
theorem exists_isCompatible_refinement_of_locally_eq
    {FC : C → C → Type*} {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory C FC] (F : Presheaf C T) [Subsingleton (ToType (F.obj (op ⊥)))]
    {ι : Type*} (U : ι → Opens T)
    (hU : ∃ V : ι → Opens T, IsOpenCover V ∧ LocallyFinite (fun i ↦ (V i : Set T)) ∧
      ∀ i, closure (V i : Set T) ⊆ U i)
    (s : ∀ i, ToType (F.obj (op (U i))))
    (h : ∀ i j (x : T), x ∈ U i → x ∈ U j →
      ∃ (O : Opens T) (hi : O ≤ U i) (hj : O ≤ U j), x ∈ O ∧
        F.map (homOfLE hi).op (s i) = F.map (homOfLE hj).op (s j)) :
    ∃ (W : PointOpenCover T) (r : T → ι) (hr : ∀ x, W.opens x ≤ U (r x)),
      IsCompatible F W.opens (fun x ↦ F.map (homOfLE (hr x)).op (s (r x))) := by
  classical
  obtain ⟨V, hc, hf, hu⟩ := hU
  let v (i : ι) := closure (V i : Set T)
  choose O hi hj hx he using fun (x : T) (i j : ι) (a : x ∈ v i) (b : x ∈ v j) ↦
    h i j x (hu i a) (hu j b)
  let N (x : T) : Set T := {y | ∀ i (a : x ∈ v i) j (b : x ∈ v j), y ∈ O x i j a b}
  have hN (x : T) : N x ∈ 𝓝 x := by
    let I := {i // x ∈ v i}
    have : Finite I := (hf.closure.point_finite x).to_subtype
    have hxy : ∀ᶠ y in 𝓝 x, ∀ i j : I, y ∈ O x i j i.property j.property :=
      Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦
        (O x i j i.property j.property).isOpen.eventually_mem (hx x i j i.property j.property)
    -- Unfold `N` and filter membership to expose the eventual predicate proved by `hxy`.
    change ∀ᶠ y in 𝓝 x, ∀ i (a : x ∈ v i) j (b : x ∈ v j), y ∈ O x i j a b
    exact hxy.mono fun _ hy i a j b ↦ hy ⟨i, a⟩ ⟨j, b⟩
  obtain ⟨W, r, hw, hm⟩ := PointOpenCover.exists_refinement_mem_closure_of_mem_of_mem V hc hf hN
  refine ⟨W, r, fun x y hy ↦ hu _ (subset_closure ((hw x).1 hy)), fun x z ↦ ?_⟩
  by_cases e : ∃ y, y ∈ W.opens x ⊓ W.opens z
  · obtain ⟨y, hy, hz⟩ := e
    have a : x ∈ v (r x) := subset_closure ((hw x).1 (W.mem_opens x))
    have b : x ∈ v (r z) := hm x y z hy hz
    have hl : W.opens x ⊓ W.opens z ≤ O x (r x) (r z) a b :=
      fun t ht ↦ (hw x).2 ht.1 (r x) a (r z) b
    exact (F.map_map_apply_eq_map_map_apply _ _ _ (homOfLE hl).op _).trans
      ((congrArg (F.map (homOfLE hl).op) (he x _ _ a b)).trans
        (F.map_map_apply_eq_map_map_apply _ _ _ _ _))
  · have hbot : W.opens x ⊓ W.opens z = ⊥ := eq_bot_iff.2 fun y hy ↦ (e ⟨y, hy⟩).elim
    have : Subsingleton (ToType (F.obj (op (W.opens x ⊓ W.opens z)))) := by
      rw [hbot]
      infer_instance
    exact Subsingleton.elim _ _

/-- Two sections of a sheaf over `U` and `V` that agree on `U ⊓ V` glue to a unique section over
`U ⊔ V`, for a sheaf valued in a concrete category whose forgetful functor preserves pullbacks. -/
theorem IsSheaf.existsUnique_gluing_sup {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    [PreservesLimitsOfShape WalkingCospan (forget C)] {F : Presheaf C T} (hF : F.IsSheaf)
    {U V : Opens T} (a : ToType (F.obj (op U))) (b : ToType (F.obj (op V)))
    (h : F.map (homOfLE inf_le_left).op a = F.map (homOfLE inf_le_right).op b) :
    ∃! s : ToType (F.obj (op (U ⊔ V))),
      F.map (homOfLE le_sup_left).op s = a ∧ F.map (homOfLE le_sup_right).op s = b := by
  have hP := (IsPullback.of_isLimit (Sheaf.isLimitPullbackCone ⟨F, hF⟩ U V)).map (forget C)
  obtain ⟨s, hs⟩ := Types.exists_of_isPullback hP a b h
  exact ⟨s, hs, fun s' hs' ↦
    Types.ext_of_isPullback hP (hs'.1.trans hs.1.symm) (hs'.2.trans hs.2.symm)⟩

/-- Two sections of a sheaf over `U` and `V` that agree on `U ⊓ V` glue to a unique section over `W`
when `U ⊔ V = W`, for instance over the whole space when `U` and `V` cover it. The sheaf is valued
in a concrete category whose forgetful functor preserves pullbacks. -/
theorem IsSheaf.existsUnique_gluing_of_sup_eq {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    [PreservesLimitsOfShape WalkingCospan (forget C)] {F : Presheaf C T} (hF : F.IsSheaf)
    {U V W : Opens T} (hW : U ⊔ V = W) (a : ToType (F.obj (op U))) (b : ToType (F.obj (op V)))
    (h : F.map (homOfLE inf_le_left).op a = F.map (homOfLE inf_le_right).op b) :
    ∃! s : ToType (F.obj (op W)), F.map (homOfLE (le_sup_left.trans hW.le)).op s = a ∧
      F.map (homOfLE (le_sup_right.trans hW.le)).op s = b := by
  subst hW
  exact hF.existsUnique_gluing_sup a b h

/-- Two sections of a sheaf over an open `U' ≤ ⨆ k, U k` that agree on each `U' ⊓ U k` are equal.
This is `TopCat.Sheaf.eq_of_locally_eq'` for the cover of `U'` by its intersections with the
`U k`. -/
theorem IsSheaf.eq_of_locally_eq_inf {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] [HasLimitsOfSize.{w, w} C]
    [(forget C).ReflectsIsomorphisms] [PreservesLimitsOfSize.{w, w} (forget C)]
    {F : Presheaf C T} (hF : F.IsSheaf) {ι : Type*} {U : ι → Opens T} {U' : Opens T}
    (hU' : U' ≤ ⨆ k, U k) (s t : ToType (F.obj (op U')))
    (h : ∀ k, F.map (homOfLE (inf_le_left : U' ⊓ U k ≤ U')).op s =
      F.map (homOfLE (inf_le_left : U' ⊓ U k ≤ U')).op t) : s = t :=
  Sheaf.eq_of_locally_eq' ⟨F, hF⟩ (fun k ↦ U' ⊓ U k) U' (fun _ ↦ homOfLE inf_le_left)
    (TauCeti.le_iSup_inf_of_le_iSup hU') s t h

/-- Restriction of sections along an inclusion of equal opens is injective. -/
theorem map_homOfLE_injective_of_eq {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] (F : Presheaf C T)
    {A B : Opens T} (hAB : A = B) : Function.Injective (F.map (homOfLE hAB.le).op) := by
  subst hAB
  intro s t hst
  simpa using hst

end TopCat.Presheaf
