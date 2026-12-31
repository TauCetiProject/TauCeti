/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import TauCeti.Topology.Sheaves.CoverSystems
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Sites.LocallyInjective
import TauCeti.CategoryTheory.Sites.IsSheafFor
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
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

For concrete-valued presheaves with at most one section on the empty open, compatible
first-plus sections on a paracompact normal open can be represented on a compatible refinement.
If compatible families on presieves extend, this gives surjectivity of the second plus map.

## Main results

* `TopCat.Presheaf.pullbackPushforwardAdjunction_unit_app_app_comp_map`: the adjunction unit
  followed by restriction is the pointwise pullback colimit map.
* `TopCat.Presheaf.isCompatible_of_forall_exists_map_eq`: a family of sections, any two of which are
  restrictions of a common section, is compatible.
* `TopCat.Presheaf.exists_isCompatible_refinement_of_locally_eq`: locally agreeing sections
  become compatible on a refinement if the cover admits a locally finite shrinking and
  the empty open has at most one section.
* `TopCat.Presheaf.toPlusPlus_surjective`: lifting via a compatible refinement.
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

/-- An objectwise epimorphic image of a flasque presheaf is flasque. -/
theorem IsFlasque.of_epi_app {F G : Presheaf C T} (η : F ⟶ G) [F.IsFlasque]
    (h : ∀ V, Epi (η.app V)) : G.IsFlasque where
  epi {U V} i := by
    have : Epi (η.app V) := h V
    exact CategoryTheory.epi_of_epi_fac (η.naturality i).symm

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

open GrothendieckTopology.Plus

namespace TopCat.Presheaf

/-- The forgetful functor from modules preserves the filtered colimits indexed by covers. -/
lemma preservesColimitsOfShape_forget_moduleCat_cover
    {X : TopCat.{u}} {k : Type r} [Ring k] [UnivLE.{u, w}] (V : Opens X) :
    PreservesColimitsOfShape ((Opens.grothendieckTopology X).Cover V)ᵒᵖ
      (forget (ModuleCat.{w} k)) := by
  let : PreservesFilteredColimitsOfSize.{u, u} (forget (ModuleCat.{w} k)) :=
    preservesFilteredColimitsOfSize_of_univLE.{w, w} _
  exact PreservesFilteredColimitsOfSize.preserves_filtered_colimits _

attribute [local instance] preservesColimitsOfShape_forget_moduleCat_cover

universe d d' t

section Lifting

variable (X : TopCat.{u}) {D : Type d} [Category.{d'} D]
  {FD : D → D → Type*} {CD : D → Type t}
  [∀ a b, FunLike (FD a b) (CD a) (CD b)] [ConcreteCategory.{t} D FD]
  [∀ (P : X.Presheaf D) (V : Opens X) (S : (Opens.grothendieckTopology X).Cover V),
    HasMultiequalizer (S.index P)]
  [∀ {V : Opens X} (S : (Opens.grothendieckTopology X).Cover V),
    PreservesLimitsOfShape (WalkingMulticospan S.shape) (forget D)]
  [∀ V : Opens X, HasColimitsOfShape ((Opens.grothendieckTopology X).Cover V)ᵒᵖ D]
  [∀ V : Opens X, PreservesColimitsOfShape
    ((Opens.grothendieckTopology X).Cover V)ᵒᵖ (forget D)]

/-- Sections identified by the first plus map agree on a neighborhood of each point. -/
theorem locally_eq_of_toPlus_eq (P : X.Presheaf D)
    {V : Opens X} (a b : ToType (P.obj (op V)))
    (h : ((Opens.grothendieckTopology X).toPlus P).app (op V) a =
      ((Opens.grothendieckTopology X).toPlus P).app (op V) b)
    (x : X) (hx : x ∈ V) :
    ∃ (O : Opens X) (i : O ⟶ V), x ∈ O ∧ P.map i.op a = P.map i.op b := by
  rw [toPlus_eq_mk, toPlus_eq_mk, eq_mk_iff_exists] at h
  obtain ⟨S, f, g, he⟩ := h
  obtain ⟨O, i, hi, ho⟩ := S.property x hx
  refine ⟨O, i, ho, ?_⟩
  have h' := congrArg (fun z : Meq P S ↦ z ⟨O, i, hi⟩) he
  simpa only [Meq.refine_apply, Meq.mk_apply] using h'

/-- Representatives of compatible first-plus sections agree locally on overlaps. -/
theorem plus_local_agreement (P : X.Presheaf D)
    {U : Opens X} (S : (Opens.grothendieckTopology X).Cover U)
    (s : Meq ((Opens.grothendieckTopology X).plusObj P) S)
    (a : ∀ I : S.Arrow, ToType (P.obj (op I.Y)))
    (ha : ∀ I, ((Opens.grothendieckTopology X).toPlus P).app (op I.Y) (a I) = s I)
    (I J : S.Arrow) (x : X) (hx : x ∈ I.Y) (hy : x ∈ J.Y) :
    ∃ (O : Opens X) (i : O ⟶ I.Y) (j : O ⟶ J.Y), x ∈ O ∧
      P.map i.op (a I) = P.map j.op (a J) := by
  let l := Opens.infLELeft I.Y J.Y
  let r := Opens.infLERight I.Y J.Y
  let η := (Opens.grothendieckTopology X).toPlus P
  have h : η.app _ (P.map l.op (a I)) = η.app _ (P.map r.op (a J)) := by
    rw [η.naturality_apply, η.naturality_apply, ha, ha]
    exact s.condition (GrothendieckTopology.Cover.Relation.mk'
      (fst := I) (snd := J) ⟨_, l, r, Subsingleton.elim _ _⟩)
  obtain ⟨O, i, ho, he⟩ := locally_eq_of_toPlus_eq X P _ _ h x ⟨hx, hy⟩
  refine ⟨O, i ≫ l, i ≫ r, ho, ?_⟩
  simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using he

/-- On a paracompact normal open, local representatives of a first-plus matching family
become compatible on a point-neighborhood refinement when the empty open has at most one
section. -/
theorem plus_refinement (P : X.Presheaf D)
    [Subsingleton (ToType (P.obj (op ⊥)))] {U : Opens X} [ParacompactSpace U] [NormalSpace U]
    (S : (Opens.grothendieckTopology X).Cover U)
    (s : Meq ((Opens.grothendieckTopology X).plusObj P) S)
    (a : ∀ I : S.Arrow, ToType (P.obj (op I.Y)))
    (ha : ∀ I, ((Opens.grothendieckTopology X).toPlus P).app (op I.Y) (a I) = s I) :
    ∃ (W : TauCeti.Topology.PointOpenCover U) (b : U → S.Arrow)
      (i : ∀ x, U.isOpenEmbedding.functor.obj (W.opens x) ⟶ (b x).Y),
      Presheaf.IsCompatible P (fun x ↦ U.isOpenEmbedding.functor.obj (W.opens x))
        (fun x ↦ P.map (i x).op (a (b x))) := by
  let F := U.isOpenEmbedding.functor
  let G : (TopCat.of U).Presheaf D := F.op ⋙ P
  let A (I : S.Arrow) : Opens U := (Opens.map U.inclusion').obj I.Y
  let j (I : S.Arrow) : F.obj (A I) ⟶ I.Y :=
    U.isOpenEmbedding.isOpenMap.adjunction.counit.app I.Y
  have hbot : F.obj ⊥ = ⊥ := Opens.ext (Set.image_empty _)
  have : Subsingleton (ToType (G.obj (op ⊥))) := by
    -- The restricted presheaf evaluates on the image of the empty open.
    change Subsingleton (ToType (P.obj (op (F.obj ⊥))))
    rw [hbot]
    infer_instance
  let t (I : S.Arrow) := P.map (j I).op (a I)
  have h (I J : S.Arrow) (x : U) (hx : x ∈ A I) (hy : x ∈ A J) :
      ∃ (O : Opens U) (hi : O ≤ A I) (hj : O ≤ A J), x ∈ O ∧
        G.map (homOfLE hi).op (t I) = G.map (homOfLE hj).op (t J) := by
    obtain ⟨O, i, j', ho, he⟩ := plus_local_agreement X P S s a ha I J x.val hx hy
    let V := (Opens.map U.inclusion').obj O
    let g := U.isOpenEmbedding.isOpenMap.adjunction.counit.app O
    refine ⟨V, fun _ h ↦ i.le h, fun _ h ↦ j'.le h, ho, ?_⟩
    exact (P.map_map_apply_eq_map_map_apply _ _ i.op g.op _).trans
      ((congrArg (P.map g.op) he).trans (P.map_map_apply_eq_map_map_apply _ _ _ _ _))
  have hA : IsOpenCover A := by
    apply IsOpenCover.mk
    apply top_unique
    intro x _
    obtain ⟨Y, f, hf, hx⟩ := S.property x.val x.property
    exact Opens.mem_iSup.mpr ⟨⟨Y, f, hf⟩, hx⟩
  obtain ⟨W, b, hb, hw⟩ := G.exists_isCompatible_refinement_of_locally_eq
    A (openCover_shrinking (X := TopCat.of U) A hA) t h
  let i (x : U) := F.map (homOfLE (hb x)) ≫ j (b x)
  refine ⟨W, b, i, fun x y ↦ ?_⟩
  have e : F.obj (W.opens x) ⊓ F.obj (W.opens y) ≤ F.obj (W.opens x ⊓ W.opens y) := by
    exact (Set.image_inter U.isOpenEmbedding.injective).symm.subset
  have hxy := congrArg (P.map (homOfLE e).op) (hw x y)
  dsimp only [G, Functor.comp_map, Functor.op_map, t] at hxy
  -- Expose the restrictions in the composite presheaf to compose them with the refinement.
  change P.map (homOfLE e).op (P.map (F.map (Opens.infLELeft _ _)).op
    (P.map (F.map (homOfLE (hb x))).op (P.map (j (b x)).op (a (b x))))) =
      P.map (homOfLE e).op (P.map (F.map (Opens.infLERight _ _)).op
        (P.map (F.map (homOfLE (hb y))).op (P.map (j (b y)).op (a (b y))))) at hxy
  rw [P.map_map_apply _ _ (i x).op, P.map_map_apply _ _ (i y).op] at hxy
  rw [P.map_map_apply _ _ (Opens.infLELeft (F.obj (W.opens x)) (F.obj (W.opens y))).op,
    P.map_map_apply _ _ (Opens.infLERight (F.obj (W.opens x)) (F.obj (W.opens y))).op] at hxy
  exact hxy

omit [∀ (P : X.Presheaf D) (V : Opens X) (S : (Opens.grothendieckTopology X).Cover V),
    HasMultiequalizer (S.index P)]
  [∀ {V : Opens X} (S : (Opens.grothendieckTopology X).Cover V),
    PreservesLimitsOfShape (WalkingMulticospan S.shape) (forget D)]
  [∀ V : Opens X, HasColimitsOfShape ((Opens.grothendieckTopology X).Cover V)ᵒᵖ D]
  [∀ V : Opens X, PreservesColimitsOfShape
    ((Opens.grothendieckTopology X).Cover V)ᵒᵖ (forget D)] in
/-- Extension of compatible families on presieves gives extension on indexed opens. -/
theorem extend_compatible_on (P : X.Presheaf D)
    {U : Opens X} {ι : Type*} (V : ι → Opens X) (j : ∀ i, V i ⟶ U)
    (a : ∀ i, ToType (P.obj (op (V i)))) (ha : Presheaf.IsCompatible P V a)
    (he : ∀ (S : Presieve U) (x : S.FamilyOfElements (P ⋙ forget _)),
      x.Compatible → ∃ φ, x.IsAmalgamation φ) :
    ∃ φ : ToType (P.obj (op U)), ∀ i, P.map (j i).op φ = a i := by
  have hx : Presieve.Arrows.Compatible (P ⋙ forget _) j a :=
    (Presieve.Arrows.compatible_homOfLE_iff (P := P ⋙ forget _)
      (fun i ↦ (j i).le) a).2 ha
  obtain ⟨φ, hφ⟩ := he _ hx.familyOfElements hx.familyOfElements_compatible
  exact ⟨φ, fun i ↦ (hφ (j i) (Presieve.ofArrows.mk i)).trans
    (hx.familyOfElements_ofArrows_mk i)⟩

/-- A section agreeing locally with representatives of a first-plus matching family
reproduces that family after applying the first plus map. -/
theorem plus_glue (P : X.Presheaf D)
    {U : Opens X} (S : (Opens.grothendieckTopology X).Cover U)
    (s : Meq ((Opens.grothendieckTopology X).plusObj P) S)
    (a : ∀ I : S.Arrow, ToType (P.obj (op I.Y)))
    (ha : ∀ I, ((Opens.grothendieckTopology X).toPlus P).app (op I.Y) (a I) = s I)
    (φ : ToType (P.obj (op U))) (hφ : ∀ x : U, ∃ (I : S.Arrow) (V : Opens X)
      (i : V ⟶ I.Y), x.val ∈ V ∧ P.map (i ≫ I.f).op φ = P.map i.op (a I)) :
    ∀ I : S.Arrow, ((Opens.grothendieckTopology X).plusObj P).map I.f.op
      (((Opens.grothendieckTopology X).toPlus P).app (op U) φ) = s I := by
  intro I
  let η := (Opens.grothendieckTopology X).toPlus P
  let Q := (Opens.grothendieckTopology X).plusObj P
  let y := Q.map I.f.op (η.app (op U) φ)
  let T := CategoryTheory.Presheaf.equalizerSieve (F := Q) y (s I)
  have hT : T ∈ Opens.grothendieckTopology X I.Y := by
    intro x hx
    obtain ⟨J, V, j, hv, he⟩ := hφ ⟨x, I.f.le hx⟩
    let l := Opens.infLELeft V I.Y
    let r := Opens.infLERight V I.Y
    refine ⟨_, r, ?_, hv, hx⟩
    have hs : Q.map (l ≫ j).op (s J) = Q.map r.op (s I) :=
      s.condition (GrothendieckTopology.Cover.Relation.mk' (fst := J) (snd := I)
        ⟨_, l ≫ j, r, Subsingleton.elim _ _⟩)
    -- Membership in the equalizer sieve is equality after restriction.
    change Q.map r.op y = Q.map r.op (s I)
    rw [← hs, ← ha J]
    refine (Q.map_map_apply _ _ (l ≫ (j ≫ J.f)).op _).trans ?_
    refine (η.naturality_apply _ _).symm.trans ?_
    refine (congrArg (η.app _) ((P.map_map_apply _ _ _ _).symm.trans
      (congrArg (P.map l.op) he))).trans ?_
    exact (congrArg (η.app _) (P.map_map_apply _ _ (l ≫ j).op _)).trans
      (η.naturality_apply _ _)
  exact sep P ⟨T, hT⟩ y (s I) fun A ↦ A.hf

/-- Extension of compatible families on U supplies representatives on each open in U. -/
theorem toPlus_surjective_of_extension (P : X.Presheaf D)
    {U V : Opens X} (j : V ⟶ U)
    (he : ∀ (S : Presieve U) (z : S.FamilyOfElements (P ⋙ forget _)),
      z.Compatible → ∃ φ, z.IsAmalgamation φ) :
    Function.Surjective (((Opens.grothendieckTopology X).toPlus P).app (op V)) := by
  intro y
  obtain ⟨T, t, rfl⟩ := exists_rep y
  have ht : Presheaf.IsCompatible P (fun K : T.Arrow ↦ K.Y) (fun K ↦ t K) := by
    intro K L
    exact t.condition (GrothendieckTopology.Cover.Relation.mk' (fst := K) (snd := L)
      ⟨_, Opens.infLELeft _ _, Opens.infLERight _ _, Subsingleton.elim _ _⟩)
  obtain ⟨φ, hφ⟩ := extend_compatible_on X P (fun K : T.Arrow ↦ K.Y)
    (fun K ↦ K.f ≫ j) (fun K ↦ t K) ht he
  refine ⟨P.map j.op φ, ?_⟩
  rw [toPlus_mk T]
  congr 1
  apply Meq.ext
  intro K
  rw [Meq.mk_apply]
  exact (P.map_map_apply _ _ _ _).trans (hφ K)

/-- If compatible families extend on presieves of U and the empty open has at most one
section, every second-plus section over the paracompact normal open U lifts to a
first-plus section. -/
theorem toPlusPlus_surjective (P : X.Presheaf D)
    [Subsingleton (ToType (P.obj (op ⊥)))] (U : Opens X) [ParacompactSpace U] [NormalSpace U]
    (he : ∀ (S : Presieve U) (z : S.FamilyOfElements (P ⋙ forget _)),
      z.Compatible → ∃ φ, z.IsAmalgamation φ) :
    Function.Surjective
      (((Opens.grothendieckTopology X).toPlus
        ((Opens.grothendieckTopology X).plusObj P)).app (op U)) := by
  classical
  intro y
  obtain ⟨S, s, rfl⟩ := exists_rep y
  choose a ha using fun I : S.Arrow ↦
    toPlus_surjective_of_extension X P I.f he (s I)
  obtain ⟨W, b, i, hw⟩ := plus_refinement X P S s a ha
  obtain ⟨φ, hφ⟩ := extend_compatible_on X P _ (fun x ↦ i x ≫ (b x).f) _ hw he
  refine ⟨((Opens.grothendieckTopology X).toPlus P).app (op U) φ, ?_⟩
  rw [toPlus_mk S]
  congr 1
  apply Meq.ext
  intro I
  rw [Meq.mk_apply]
  apply plus_glue X P S s a ha φ _ I
  intro x
  refine ⟨b x, _, i x, ⟨x, W.mem_opens x, rfl⟩, hφ x⟩

end Lifting

variable (X : TopCat.{u}) {D : Type d} [Category.{t} D]
  {FD : D → D → Type*} {CD : D → Type t}
  [∀ a b, FunLike (FD a b) (CD a) (CD b)] [ConcreteCategory.{t} D FD]
  [∀ (P : X.Presheaf D) (V : Opens X) (S : (Opens.grothendieckTopology X).Cover V),
    HasMultiequalizer (S.index P)]
  [∀ {V : Opens X} (S : (Opens.grothendieckTopology X).Cover V),
    PreservesLimitsOfShape (WalkingMulticospan S.shape) (forget D)]
  [∀ V : Opens X, HasColimitsOfShape ((Opens.grothendieckTopology X).Cover V)ᵒᵖ D]
  [∀ V : Opens X, PreservesColimitsOfShape
    ((Opens.grothendieckTopology X).Cover V)ᵒᵖ (forget D)]

variable [(forget D).ReflectsIsomorphisms]
  [HasWeakSheafify (Opens.grothendieckTopology X) D]

/-- Surjectivity of both plus maps on an open implies surjectivity of the sheafification
unit there. -/
theorem toSheafify_surjective_of_plus (P : X.Presheaf D) (U : Opens X)
    (h₁ : Function.Surjective (((Opens.grothendieckTopology X).toPlus P).app (op U)))
    (h₂ : Function.Surjective (((Opens.grothendieckTopology X).toPlus
      ((Opens.grothendieckTopology X).plusObj P)).app (op U))) :
    Function.Surjective ((toSheafify (Opens.grothendieckTopology X) P).app (op U)) := by
  let J := Opens.grothendieckTopology X
  let e := plusPlusIsoSheafify (FD := FD) (CD := CD) J D P
  rw [← toSheafify_plusPlusIsoSheafify_hom (FD := FD) (CD := CD) J D P,
    GrothendieckTopology.toSheafify,
    NatTrans.comp_app, GrothendieckTopology.plusMap_toPlus]
  erw [NatTrans.comp_app]
  rw [ConcreteCategory.coe_comp, ConcreteCategory.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso (e.hom.app (op U))).2.comp (h₂.comp h₁)

end TopCat.Presheaf
