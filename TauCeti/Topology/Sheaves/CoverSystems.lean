/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.CategoryTheory.Sites.Spaces
public import TauCeti.Topology.Maps.IsInducing
public import TauCeti.Topology.Sets.OpenCover
public import TauCeti.Topology.Sets.Opens.Prod

/-!
# Small cofinal systems of open and compact covers

Point-neighborhood covers of a space `X : Type u` form a `u`-small system: their index type
is `X` itself. Every `u`-small open cover admits a refinement of this form, and pointwise
intersection supplies common refinements. On a compact space, the `u`-small system of covers
indexed by `ULift (Fin n)` is also cofinal. Compactness alone suffices; no separation axiom
is needed. A point-neighborhood cover whose neighborhoods are pointwise smaller refines the other
with the identity on indices (`PointOpenCover.homOfOpensLE`).

On a normal space, for a locally finite open cover `U`, for instance a finite one, and a choice of
a neighborhood `N x` of each point `x`, there is a point-neighborhood cover `W` with
`W x ⊆ U (r x) ∩ N x` whose overlaps are controlled by `U`: `x ∈ U (r z)` whenever `W x` meets
`W z`. This is the shrinking argument used to kill Čech cochains of locally zero presheaves by
refinement.
For a locally finite cover on any space, the corresponding construction places `x` in the closure
of `U (r z)` when `W x` meets `W z`.

Both systems are preorders ordered towards finer covers. The relation remembers only the
existence of a refinement, whereas an actual refinement is a native `FormalCoproduct` morphism.
Consequently these preorders are filtered, hence connected, categories, without asserting
filteredness of the category of actual refinement functions. They provide small indexing
categories for colimits of cover-dependent invariants whose transition maps are independent of
refinement functions.
Finite covers retain repeated members and include the empty cover of the empty space.

Finite indexed covers by compact sets (`FiniteCompactCover X`) form the analogous refinement
preorder for K-presheaves. Pairwise intersections give common refinements on a Hausdorff space,
where compact sets are closed under finite intersections, and the single set `X` is a cover of a
compact space. On a compact Hausdorff space every finite open cover shrinks to a finite compact
cover with the same indices (`FiniteOpenCover.exists_compacts_subset`), and a choice of one is
`FiniteOpenCover.shrink`, whose members lie in those of the open cover
(`FiniteOpenCover.shrink_compacts_subset`). If a finite open cover `W'` refines `W` along `φ`,
there is a finite compact cover `L` indexed like `W` with `W.shrink i ≤ L i ⊆ W.opens i` and
`W'.shrink j ≤ L (φ j)` (`FiniteOpenCover.exists_compacts_shrink_le`).

For families of opens `U : ι → Opens X₁` and `V : κ → Opens X₂` of spaces `X₁, X₂ : TopCat`, the
*rectangles* `U i ×ˢ V j` form a family of opens of `X₁ × X₂` indexed by `ι × κ`
(`rectangleOpens U V`), an open cover when `U` and `V` are (`isOpenCover_rectangleOpens`). They
refine the inverse images of `U` and `V` along the projections through the reindexings
`(i, j) ↦ i` and `(i, j) ↦ j` (`rectangleOpensFst`, `rectangleOpensSnd`). If `X₁` and `X₂` are
compact, every open cover of `X₁ × X₂` is refined by the rectangles of two finite open covers of
the factors (`exists_rectangleOpens_refinement`, from the tube-lemma argument
`TopologicalSpace.IsOpenCover.exists_finset_prod_subset`, see J. Munkres, *Topology*, 2nd ed.,
Lemma 26.8). Without compactness this fails: the cover of `ℕ × ℕ` by its points is refined by no
rectangles of finite covers.

The subtype `finiteRangePointCover X` consists of point-neighborhood covers with finitely many
distinct opens. It is nonempty and directed on every space. On compact spaces,
`PointOpenCover.exists_finiteRange_refinement` gives a finite-range refinement of every point
cover, and the inclusion `finiteRangePointCover.inclusion` is final.

Homeomorphisms transport point-neighborhood covers and actual refinements
(`PointOpenCover.mapHomeomorph`, `PointOpenCover.mapHomeomorphHom`) and identify the refinement
preorders (`Homeomorph.pointOpenCoverOrderIso`) and categories
(`Homeomorph.pointOpenCoverEquivalence`). For a homeomorphism `h` in `TopCat`, the original cover
refines the preimage along `h` of its transported cover (`Homeomorph.cechPullbackRefinement`).
An inducing map `f : X → Y` with closed range extends point covers of a nonempty `X` to point
covers of `Y` (`PointOpenCover.extend`), assigning to each point the extension
`f V ∪ (range f)ᶜ` of an open `V` of `X` (`Topology.IsInducing.extendOpens`); the inverse image
of the extended cover refines the original cover (`PointOpenCover.extendRefinement`).

The cover-refinement description follows the Stacks Project, Cohomology of Sheaves, §20.15
(tag 09UY). Finite cofinality is the compactness argument of J. Pardon, arXiv:1309.2370v6,
Appendix A, Lemma A.4.4, here without separation or local compactness assumptions.
-/

public section

open CategoryTheory Limits TopologicalSpace Topology

universe u v

namespace TauCeti.Topology

/-- An open neighborhood of each point, regarded as a cover indexed by the points themselves. -/
@[ext]
structure PointOpenCover (X : Type u) [TopologicalSpace X] where
  /-- The open neighborhood assigned to a point. -/
  opens : X → Opens X
  /-- Each point belongs to its assigned open. -/
  mem_opens (x : X) : x ∈ opens x

namespace PointOpenCover

variable {X : Type u} [TopologicalSpace X]

/-- The native family underlying a point-neighborhood cover. -/
@[simps]
abbrev toFormalCoproduct (U : PointOpenCover X) : FormalCoproduct.{u} (Opens X) :=
  ⟨X, U.opens⟩

/-- The assigned neighborhoods cover the whole space. -/
theorem isOpenCover (U : PointOpenCover X) : IsOpenCover U.opens :=
  top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, U.mem_opens x⟩

/-- The refinement preorder points towards finer covers; it forgets the refinement function. -/
instance : Preorder (PointOpenCover X) where
  le U V := Nonempty (V.toFormalCoproduct ⟶ U.toFormalCoproduct)
  le_refl U := ⟨𝟙 _⟩
  le_trans _ _ _ hUV hVW := ⟨hVW.some ≫ hUV.some⟩

/-- Comparison of point-neighborhood covers means existence of an actual refinement. -/
theorem le_iff (U V : PointOpenCover X) :
    U ≤ V ↔ Nonempty (V.toFormalCoproduct ⟶ U.toFormalCoproduct) := Iff.rfl

/-- Intersecting the neighborhoods at each point gives a common refinement. -/
def inter (U V : PointOpenCover X) : PointOpenCover X where
  opens x := U.opens x ⊓ V.opens x
  mem_opens x := ⟨U.mem_opens x, V.mem_opens x⟩

@[simp]
theorem inter_opens (U V : PointOpenCover X) (x : X) :
    (U.inter V).opens x = U.opens x ⊓ V.opens x := (rfl)

/-- The refinement of a point-neighborhood cover `W` by a point-neighborhood cover `V` with
`V x ≤ W x` at every point `x`, with the identity as its map of indices. -/
def homOfOpensLE {V W : PointOpenCover X} (h : ∀ x, V.opens x ≤ W.opens x) :
    V.toFormalCoproduct ⟶ W.toFormalCoproduct :=
  ⟨id, fun x ↦ homOfLE (h x)⟩

/-- The refinement `homOfOpensLE h` keeps every index. -/
@[simp]
theorem homOfOpensLE_f {V W : PointOpenCover X} (h : ∀ x, V.opens x ≤ W.opens x) :
    (homOfOpensLE h).f = id :=
  (rfl)

/-- A point-neighborhood cover whose neighborhoods are smaller at every point is finer. -/
theorem le_of_forall_opens_ge {V W : PointOpenCover X} (h : ∀ x, V.opens x ≤ W.opens x) : W ≤ V :=
  ⟨homOfOpensLE h⟩

/-- The pointwise intersection refines the first cover. -/
theorem le_inter_left (U V : PointOpenCover X) : U ≤ U.inter V :=
  le_of_forall_opens_ge fun _ ↦ inf_le_left

/-- The pointwise intersection refines the second cover. -/
theorem le_inter_right (U V : PointOpenCover X) : V ≤ U.inter V :=
  le_of_forall_opens_ge fun _ ↦ inf_le_right

instance : IsDirectedOrder (PointOpenCover X) where
  directed U V := ⟨U.inter V, U.le_inter_left V, U.le_inter_right V⟩

instance : Inhabited (PointOpenCover X) := ⟨⟨fun _ ↦ ⊤, fun _ ↦ trivial⟩⟩

/-- As a nonempty directed preorder, the point-neighborhood covers form a connected category. -/
instance : IsConnected (PointOpenCover X) := IsFiltered.isConnected _

/-- Every small open cover admits a point-neighborhood refinement. This also applies to the
empty cover of the empty space: no nonempty index type is required. -/
theorem exists_refinement {ι : Type u} (U : ι → Opens X) (hU : IsOpenCover U) :
    ∃ V : PointOpenCover X,
      Nonempty (V.toFormalCoproduct ⟶ FormalCoproduct.mk ι U) := by
  classical
  choose a ha using hU.exists_mem
  exact ⟨⟨fun x ↦ U (a x), ha⟩, ⟨⟨a, fun _ ↦ 𝟙 _⟩⟩⟩

/-- A locally finite open cover admits a point-neighborhood refinement subordinate to given
neighborhoods. When `W x` meets `W z`, the point `x` lies in the closure of `U (r z)`. -/
theorem exists_refinement_mem_closure_of_mem_of_mem {ι : Type*}
    (U : ι → Opens X) (hU : IsOpenCover U) (hUf : LocallyFinite fun i ↦ (U i : Set X))
    {N : X → Set X} (hN : ∀ x, N x ∈ 𝓝 x) :
    ∃ (W : PointOpenCover X) (r : X → ι),
      (∀ x, W.opens x ≤ U (r x) ∧ ↑(W.opens x) ⊆ N x) ∧
      ∀ x y z, y ∈ W.opens x → y ∈ W.opens z → x ∈ closure (U (r z) : Set X) := by
  classical
  choose r hr using hU.exists_mem
  choose V hV hVo hxV using fun x ↦ eventually_nhds_iff.1 <|
    Filter.inter_mem ((U (r x)).isOpen.mem_nhds (hr x)) <|
      Filter.inter_mem (hN x) (hUf.closure.eventually_subset (fun _ ↦ isClosed_closure) x)
  let W : PointOpenCover X := ⟨fun x ↦ ⟨V x, hVo x⟩, hxV⟩
  exact ⟨W, r, fun x ↦ ⟨fun y hy ↦ (hV x y hy).1, fun y hy ↦ (hV x y hy).2.1⟩,
    fun x y z hy hz ↦ (hV x y hy).2.2 (subset_closure (hV z y hz).1)⟩

/-- **Point-neighborhood refinements with controlled overlaps.** On a normal space, for a locally
finite open cover `U`, for instance a finite one, and a neighborhood `N x` of each point `x`,
there is a point-neighborhood cover `W`, with `W x ⊆ U (r x)` and `W x ⊆ N x`, such that
`x ∈ U (r z)` whenever `W x` and `W z` meet. Thus a nonempty intersection `W x₀ ∩ ⋯ ∩ W xₙ` lies
in `W x₀`, whose point `x₀` lies in each `U (r xₖ)`. -/
theorem exists_refinement_mem_of_mem_of_mem [NormalSpace X] {ι : Type*}
    (U : ι → Opens X) (hU : IsOpenCover U) (hUf : LocallyFinite fun i ↦ (U i : Set X))
    {N : X → Set X} (hN : ∀ x, N x ∈ 𝓝 x) :
    ∃ (W : PointOpenCover X) (r : X → ι), (∀ x, W.opens x ≤ U (r x) ∧ ↑(W.opens x) ⊆ N x) ∧
      ∀ x y z, y ∈ W.opens x → y ∈ W.opens z → x ∈ U (r z) := by
  obtain ⟨v, hvU, hvo, hvc⟩ := exists_iUnion_eq_closure_subset (u := fun i ↦ (U i : Set X))
    (fun i ↦ (U i).isOpen) hUf.point_finite hU.iSup_set_eq_univ
  let V (i : ι) : Opens X := ⟨v i, hvo i⟩
  have hV : IsOpenCover V := .of_sets hvo hvU
  have hVf : LocallyFinite (fun i ↦ (V i : Set X)) :=
    hUf.subset fun i ↦ subset_closure.trans (hvc i)
  obtain ⟨W, r, hr, hm⟩ := exists_refinement_mem_closure_of_mem_of_mem V hV hVf hN
  exact ⟨W, r, fun x ↦ ⟨(hr x).1.trans (fun _ hy ↦ hvc _ (subset_closure hy)), (hr x).2⟩,
    fun x y z hy hz ↦ hvc _ (hm x y z hy hz)⟩

variable {Y : Type v} [TopologicalSpace Y]

/-- A refinement can be specified point by point, without choosing its function in advance. -/
theorem le_iff_forall_exists (U V : PointOpenCover X) :
    U ≤ V ↔ ∀ x, ∃ y, V.opens x ≤ U.opens y := by
  constructor
  · rintro ⟨f⟩ x
    exact ⟨f.f x, leOfHom (f.φ x)⟩
  · intro h
    choose f hf using h
    exact ⟨⟨f, fun x ↦ homOfLE (hf x)⟩⟩

/-- Move the neighborhoods of a point cover through a homeomorphism. -/
def mapHomeomorph (U : PointOpenCover X) (h : X ≃ₜ Y) : PointOpenCover Y where
  opens y := h.opensCongr (U.opens (h.symm y))
  mem_opens y := U.mem_opens (h.symm y)

/-- The neighborhood assigned to an arbitrary point of the transported cover. -/
@[simp]
theorem mapHomeomorph_opens (U : PointOpenCover X) (h : X ≃ₜ Y) (y : Y) :
    (U.mapHomeomorph h).opens y = h.opensCongr (U.opens (h.symm y)) := by rfl

/-- The identity homeomorphism leaves every actual point-neighborhood cover unchanged. -/
@[simp]
theorem mapHomeomorph_refl (U : PointOpenCover X) :
    U.mapHomeomorph (Homeomorph.refl X) = U := by
  ext x z
  rfl

/-- Successive homeomorphisms transport the same actual neighborhoods as their composite. -/
@[simp]
theorem mapHomeomorph_trans {Z : Type*} [TopologicalSpace Z]
    (U : PointOpenCover X) (h : X ≃ₜ Y) (k : Y ≃ₜ Z) :
    (U.mapHomeomorph h).mapHomeomorph k = U.mapHomeomorph (h.trans k) := by
  ext x z
  rfl

/-- Transporting through a homeomorphism and back recovers the same native cover. -/
theorem mapHomeomorph_symm_mapHomeomorph (U : PointOpenCover X) (h : X ≃ₜ Y) :
    (U.mapHomeomorph h).mapHomeomorph h.symm = U := by
  ext x z
  simp [mapHomeomorph, Homeomorph.opensCongr]

/-- Transport both the neighborhoods and the actual refinement relation. -/
@[simp]
theorem mapHomeomorph_le_mapHomeomorph_iff (U V : PointOpenCover X) (h : X ≃ₜ Y) :
    U.mapHomeomorph h ≤ V.mapHomeomorph h ↔ U ≤ V := by
  rw [le_iff_forall_exists, le_iff_forall_exists]
  constructor
  · intro hUV x
    obtain ⟨y, hxy⟩ := hUV (h x)
    refine ⟨h.symm y, h.opensCongr.le_iff_le.mp ?_⟩
    simpa [mapHomeomorph] using hxy
  · intro hUV y
    obtain ⟨x, hyx⟩ := hUV (h.symm y)
    refine ⟨h x, ?_⟩
    simpa [mapHomeomorph] using h.opensCongr.monotone hyx

/-- A homeomorphism identifies the native refinement preorders, with no universe restriction. -/
def _root_.Homeomorph.pointOpenCoverOrderIso (h : X ≃ₜ Y) :
    PointOpenCover X ≃o PointOpenCover Y where
  toFun := fun U ↦ U.mapHomeomorph h
  invFun := fun U ↦ U.mapHomeomorph h.symm
  left_inv := fun U ↦ U.mapHomeomorph_symm_mapHomeomorph h
  right_inv := fun U ↦ U.mapHomeomorph_symm_mapHomeomorph h.symm
  map_rel_iff' := mapHomeomorph_le_mapHomeomorph_iff _ _ h

/-- The cover order equivalence applies by the actual neighborhood transport. -/
@[simp]
theorem _root_.Homeomorph.pointOpenCoverOrderIso_apply (h : X ≃ₜ Y) (U : PointOpenCover X) :
    h.pointOpenCoverOrderIso U = U.mapHomeomorph h := by rfl

/-- The inverse cover order equivalence transports neighborhoods by the inverse homeomorphism. -/
@[simp]
theorem _root_.Homeomorph.pointOpenCoverOrderIso_symm_apply (h : X ≃ₜ Y) (U : PointOpenCover Y) :
    (h.pointOpenCoverOrderIso).symm U = U.mapHomeomorph h.symm := by rfl

/-- Transport an actual refinement function and all its open inclusions. -/
def mapHomeomorphHom (U : PointOpenCover X) (h : X ≃ₜ Y) {V : PointOpenCover X}
    (φ : U.toFormalCoproduct ⟶ V.toFormalCoproduct) :
    (U.mapHomeomorph h).toFormalCoproduct ⟶ (V.mapHomeomorph h).toFormalCoproduct where
  f y := h (φ.f (h.symm y))
  φ y := homOfLE (by
    simpa only [mapHomeomorph_opens, Homeomorph.symm_apply_apply] using
      h.opensCongr.monotone (leOfHom (φ.φ (h.symm y))))

/-- The actual transported refinement uses the conjugated function on points. -/
@[simp]
theorem mapHomeomorphHom_f (U : PointOpenCover X) (h : X ≃ₜ Y) {V : PointOpenCover X}
    (φ : U.toFormalCoproduct ⟶ V.toFormalCoproduct) (y : Y) :
    (U.mapHomeomorphHom h φ).f y = h (φ.f (h.symm y)) := by rfl

-- Mathlib's changeFunctor retains the order equivalence and gives its functor the literal
-- cover-transport object function, so diagrams reindexed along it need no dependent casts.
/-- A homeomorphism identifies the refinement categories of point-neighborhood covers, with no
universe restriction. Its functor transports each cover by `PointOpenCover.mapHomeomorph`. -/
@[expose]
def _root_.Homeomorph.pointOpenCoverEquivalence (h : X ≃ₜ Y) :
    PointOpenCover X ≌ PointOpenCover Y :=
  let G : PointOpenCover X ⥤ PointOpenCover Y :=
    { obj := fun U ↦ U.mapHomeomorph h
      map := fun f ↦ homOfLE ((mapHomeomorph_le_mapHomeomorph_iff _ _ h).mpr (leOfHom f)) }
  (h.pointOpenCoverOrderIso).equivalence.changeFunctor
    (NatIso.ofComponents (fun U ↦ eqToIso (by
      simp only [OrderIso.equivalence_functor, Monotone.functor_obj,
        Homeomorph.pointOpenCoverOrderIso_apply, G])) (fun _ ↦ Subsingleton.elim _ _)
      : (h.pointOpenCoverOrderIso).equivalence.functor ≅ G)

/-- The cover equivalence transports each cover by the actual neighborhood transport. -/
@[simp]
theorem _root_.Homeomorph.pointOpenCoverEquivalence_functor_obj (h : X ≃ₜ Y)
    (U : PointOpenCover X) : h.pointOpenCoverEquivalence.functor.obj U = U.mapHomeomorph h := by
  rfl

end PointOpenCover

/-- The original cover refines the inverse image of its transported cover. -/
@[expose]
def _root_.Homeomorph.cechPullbackRefinement {X Y : TopCat.{u}} (h : X ≃ₜ Y)
    (U : PointOpenCover X) :
    FormalCoproduct.mk Y (fun y ↦ (Opens.map (TopCat.isoOfHomeo h).hom).obj
      ((U.mapHomeomorph h).opens y)) ⟶ U.toFormalCoproduct :=
  ⟨h.symm, fun y ↦ homOfLE (by
    -- FormalCoproduct.mk/toFormalCoproduct reduce the component goal to an Opens inclusion.
    change (Opens.map (TopCat.isoOfHomeo h).hom).obj ((U.mapHomeomorph h).opens y) ≤
      U.opens (h.symm y)
    rw [PointOpenCover.mapHomeomorph_opens]
    exact le_of_eq (h.opensCongr.symm_apply_apply _))⟩

/-- The actual refinement reads a transported point at its inverse image. -/
@[simp]
theorem _root_.Homeomorph.cechPullbackRefinement_f {X Y : TopCat.{u}} (h : X ≃ₜ Y)
    (U : PointOpenCover X) (y : Y) : (h.cechPullbackRefinement U).f y = h.symm y := by
  rfl

section Extend

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

namespace PointOpenCover

/-- Extend a point-neighborhood cover `V` of a nonempty space `X` along an inducing map `f` with
closed range: the point `y` is assigned the extension (`Topology.IsInducing.extendOpens`) of the
open of `V` at `invFun f y`. This is a preimage of `y` when there is one, and otherwise an arbitrary
point of `X`; then `y` lies in the complement of the range. -/
noncomputable def extend [Nonempty X] (V : PointOpenCover X) (hf : IsInducing f)
    (hr : IsClosed (Set.range f)) : PointOpenCover Y where
  opens y := hf.extendOpens hr (V.opens (Function.invFun f y))
  mem_opens y := by
    by_cases hy : y ∈ Set.range f
    · exact (hf.mem_extendOpens hr).2 (Or.inl ⟨_, V.mem_opens _, Function.invFun_eq hy⟩)
    · exact (hf.mem_extendOpens hr).2 (Or.inr hy)

/-- The open assigned to `y` by the extended cover. -/
@[simp]
theorem extend_opens [Nonempty X] (V : PointOpenCover X) (hf : IsInducing f)
    (hr : IsClosed (Set.range f)) (y : Y) :
    (V.extend hf hr).opens y = hf.extendOpens hr (V.opens (Function.invFun f y)) := (rfl)

/-- The inverse image of the extension of `V` along `f` refines `V` through `invFun f`. -/
noncomputable def extendRefinement {X Y : TopCat.{u}} {f : X ⟶ Y} [Nonempty X]
    (V : PointOpenCover X) (hf : IsInducing f) (hr : IsClosed (Set.range f)) :
    FormalCoproduct.mk Y (fun y ↦ (Opens.map f).obj ((V.extend hf hr).opens y)) ⟶
      V.toFormalCoproduct :=
  ⟨Function.invFun f, fun _ ↦ homOfLE (Opens.ext (hf.preimage_extendOpens hr _)).le⟩

/-- The refinement of the extension reads a point `y` at `invFun f y`. -/
@[simp]
theorem extendRefinement_f {X Y : TopCat.{u}} {f : X ⟶ Y} [Nonempty X] (V : PointOpenCover X)
    (hf : IsInducing f) (hr : IsClosed (Set.range f)) :
    (V.extendRefinement hf hr).f = Function.invFun f := (rfl)

end PointOpenCover

end Extend

/-- A finite indexed open cover. The lifted index type lives in the universe of `X`, so the
collection of all these covers is small in that same universe. Repetitions are allowed. -/
@[ext]
structure FiniteOpenCover (X : Type u) [TopologicalSpace X] where
  /-- The number of indexed members, possibly zero. -/
  n : ℕ
  /-- The indexed opens; different indices may name the same open. -/
  opens : ULift.{u} (Fin n) → Opens X
  /-- The members cover the whole space. -/
  isOpenCover : IsOpenCover opens

namespace FiniteOpenCover

variable {X : Type u} [TopologicalSpace X]

/-- The native family underlying a finite indexed cover. -/
@[simps]
abbrev toFormalCoproduct (U : FiniteOpenCover X) : FormalCoproduct.{u} (Opens X) :=
  ⟨ULift (Fin U.n), U.opens⟩

/-- Finite covers are ordered towards finer covers, forgetting the refinement function. -/
instance : Preorder (FiniteOpenCover X) where
  le U V := Nonempty (V.toFormalCoproduct ⟶ U.toFormalCoproduct)
  le_refl U := ⟨𝟙 _⟩
  le_trans _ _ _ hUV hVW := ⟨hVW.some ≫ hUV.some⟩

/-- Comparison of finite indexed covers means existence of an actual refinement. -/
theorem le_iff (U V : FiniteOpenCover X) :
    U ≤ V ↔ Nonempty (V.toFormalCoproduct ⟶ U.toFormalCoproduct) := Iff.rfl

instance : Inhabited (FiniteOpenCover X) :=
  ⟨⟨1, fun _ ↦ ⊤, by simp [IsOpenCover]⟩⟩

/-- Any cover with a finite index type can be enumerated by a lifted `Fin n`, preserving the
entire indexed family up to a native formal-coproduct isomorphism. -/
theorem exists_iso {ι : Type u} [Finite ι] (U : ι → Opens X) (hU : IsOpenCover U) :
    ∃ V : FiniteOpenCover X,
      Nonempty (V.toFormalCoproduct ≅ FormalCoproduct.mk ι U) := by
  classical
  let := Fintype.ofFinite ι
  let e : ULift.{u} (Fin (Fintype.card ι)) ≃ ι :=
    Equiv.ulift.trans (Fintype.equivFin ι).symm
  let V : FiniteOpenCover X :=
    ⟨Fintype.card ι, fun i ↦ U (e i), e.iSup_comp.trans hU.iSup_eq_top⟩
  exact ⟨V, ⟨FormalCoproduct.isoOfComponents e (fun _ ↦ Iso.refl _)⟩⟩

/-- The members of a finite indexed cover isomorphic to a family `W` are members of `W`: the
member at `i` is the member of `W` at the image of `i`. -/
theorem opens_eq_of_iso {ν : Type u} {W : ν → Opens X} {T : FiniteOpenCover X}
    (e : T.toFormalCoproduct ≅ FormalCoproduct.mk ν W) (i : ULift.{u} (Fin T.n)) :
    T.opens i = W (e.hom.f i) := by
  have h : e.inv.f (e.hom.f i) = i := congrArg (fun φ ↦ φ.f i) e.hom_inv_id
  have h' := leOfHom (e.inv.φ (e.hom.f i))
  rw [h] at h'
  exact le_antisymm (leOfHom (e.hom.φ i)) h'

/-- On a compact space every small open cover admits a finite indexed refinement. The finite
subcover is enumerated without excluding the empty subcover. -/
theorem exists_refinement [CompactSpace X] {ι : Type u} (U : ι → Opens X)
    (hU : IsOpenCover U) :
    ∃ V : FiniteOpenCover X,
      Nonempty (V.toFormalCoproduct ⟶ FormalCoproduct.mk ι U) := by
  obtain ⟨s, hs⟩ := hU.exists_finite_of_compactSpace
  obtain ⟨V, ⟨e⟩⟩ := exists_iso (fun i : s ↦ U i) hs
  exact ⟨V, ⟨e.hom ≫ ⟨Subtype.val, fun _ ↦ 𝟙 _⟩⟩⟩

/-- Any two finite covers have a common finite refinement, without a compactness hypothesis. -/
instance : IsDirectedOrder (FiniteOpenCover X) where
  directed U V := by
    let W (i : ULift.{u} (Fin U.n) × ULift.{u} (Fin V.n)) := U.opens i.1 ⊓ V.opens i.2
    have hW : ⨆ i, W i = ⊤ := by
      dsimp [W]
      rw [← iSup_inf_iSup, U.isOpenCover.iSup_eq_top, V.isOpenCover.iSup_eq_top, inf_top_eq]
    obtain ⟨T, ⟨e⟩⟩ := exists_iso W hW
    exact ⟨T, ⟨e.hom ≫ ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩⟩,
      ⟨e.hom ≫ ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩⟩⟩

/-- As a nonempty directed preorder, the finite covers form a connected category. -/
instance : IsConnected (FiniteOpenCover X) := IsFiltered.isConnected _

/-- The empty indexed family is a cover of the empty space. -/
def empty [IsEmpty X] : FiniteOpenCover X where
  n := 0
  opens i := Fin.elim0 i.down
  isOpenCover := Subsingleton.elim _ _

@[simp]
theorem empty_n [IsEmpty X] : (empty : FiniteOpenCover X).n = 0 := (rfl)

/-- The empty cover refines every cover of the empty space, so it is a greatest element in the
refinement preorder. This permits colimits to detect vanishing even for presheaves nonzero on
the empty open. -/
theorem le_empty [IsEmpty X] (U : FiniteOpenCover X) : U ≤ empty :=
  ⟨⟨fun i ↦ Fin.elim0 i.down, fun i ↦ Fin.elim0 i.down⟩⟩

end FiniteOpenCover

/-- A finite indexed cover of `X` by compact sets. The lifted index type lives in the universe of
`X`, so the collection of all these covers is small in that same universe. Repetitions and empty
members are allowed. A space with such a cover is compact. -/
@[ext]
structure FiniteCompactCover (X : Type u) [TopologicalSpace X] where
  /-- The number of indexed members, possibly zero. -/
  n : ℕ
  /-- The indexed compact sets; different indices may name the same set. -/
  compacts : ULift.{u} (Fin n) → Compacts X
  /-- The members cover the whole space. -/
  iUnion_eq_univ : ⋃ i, (compacts i : Set X) = Set.univ

namespace FiniteCompactCover

variable {X : Type u} [TopologicalSpace X]

/-- The native family underlying a finite compact cover. -/
@[simps]
abbrev toFormalCoproduct (U : FiniteCompactCover X) : FormalCoproduct.{u} (Compacts X) :=
  ⟨ULift (Fin U.n), U.compacts⟩

/-- Finite compact covers are ordered towards finer covers, forgetting the refinement function. -/
instance : Preorder (FiniteCompactCover X) where
  le U V := Nonempty (V.toFormalCoproduct ⟶ U.toFormalCoproduct)
  le_refl U := ⟨𝟙 _⟩
  le_trans _ _ _ hUV hVW := ⟨hVW.some ≫ hUV.some⟩

/-- Comparison of finite compact covers means existence of an actual refinement. -/
theorem le_iff (U V : FiniteCompactCover X) :
    U ≤ V ↔ Nonempty (V.toFormalCoproduct ⟶ U.toFormalCoproduct) := Iff.rfl

/-- Any finite family of compact sets covering `X` can be enumerated by a lifted `Fin n`, preserving
the entire indexed family up to a native formal-coproduct isomorphism. -/
theorem exists_iso {ι : Type u} [Finite ι] (K : ι → Compacts X)
    (hK : ⋃ i, (K i : Set X) = Set.univ) :
    ∃ V : FiniteCompactCover X, Nonempty (V.toFormalCoproduct ≅ FormalCoproduct.mk ι K) := by
  classical
  let := Fintype.ofFinite ι
  let e : ULift.{u} (Fin (Fintype.card ι)) ≃ ι := Equiv.ulift.trans (Fintype.equivFin ι).symm
  refine ⟨⟨Fintype.card ι, fun i ↦ K (e i), ?_⟩,
    ⟨FormalCoproduct.isoOfComponents e (fun _ ↦ Iso.refl _)⟩⟩
  rw [← hK]
  exact e.surjective.iUnion_comp (fun i ↦ (K i : Set X))

/-- The cover of a compact space by the single compact set `X`. -/
instance [CompactSpace X] : Inhabited (FiniteCompactCover X) :=
  ⟨⟨1, fun _ ↦ ⊤, by simp only [Compacts.coe_top]; exact Set.iUnion_const _⟩⟩

/-- Any two finite compact covers of a Hausdorff space have a common refinement, by pairwise
intersections. -/
instance [T2Space X] : IsDirectedOrder (FiniteCompactCover X) where
  directed U V := by
    let W (i : ULift.{u} (Fin U.n) × ULift.{u} (Fin V.n)) := U.compacts i.1 ⊓ V.compacts i.2
    have hW : ⋃ i, (W i : Set X) = Set.univ := by
      simp only [W, Compacts.coe_inf, Set.iUnion_prod', ← Set.iUnion_inter_iUnion,
        U.iUnion_eq_univ, V.iUnion_eq_univ, Set.univ_inter]
    obtain ⟨T, ⟨e⟩⟩ := exists_iso W hW
    exact ⟨T, ⟨e.hom ≫ ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩⟩,
      ⟨e.hom ≫ ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩⟩⟩

/-- On a compact Hausdorff space the finite compact covers form a nonempty directed preorder, hence
a connected category. -/
instance [CompactSpace X] [T2Space X] : IsConnected (FiniteCompactCover X) :=
  IsFiltered.isConnected _

/-- The empty indexed family is a compact cover of the empty space. -/
def empty [IsEmpty X] : FiniteCompactCover X where
  n := 0
  compacts i := Fin.elim0 i.down
  iUnion_eq_univ := Subsingleton.elim _ _

@[simp]
theorem empty_n [IsEmpty X] : (empty : FiniteCompactCover X).n = 0 := (rfl)

/-- The empty cover refines every cover of the empty space, so it is a greatest element in the
refinement preorder. -/
theorem le_empty [IsEmpty X] (U : FiniteCompactCover X) : U ≤ empty :=
  ⟨⟨fun i ↦ Fin.elim0 i.down, fun i ↦ Fin.elim0 i.down⟩⟩

end FiniteCompactCover

/-- **Shrinking a finite open cover to a compact cover.** On a compact Hausdorff space, every finite
open cover `W` has compact members `K i ⊆ W i` that still cover the space. -/
theorem FiniteOpenCover.exists_compacts_subset {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (W : FiniteOpenCover X) : ∃ K : ULift.{u} (Fin W.n) → Compacts X,
      (∀ i, (K i : Set X) ⊆ W.opens i) ∧ ⋃ i, (K i : Set X) = Set.univ := by
  obtain ⟨v, hv, -, hvW⟩ := exists_iUnion_eq_closure_subset (u := fun i ↦ (W.opens i : Set X))
    (fun i ↦ (W.opens i).isOpen) (fun _ ↦ Set.toFinite _) W.isOpenCover.iSup_set_eq_univ
  exact ⟨fun i ↦ ⟨closure (v i), isClosed_closure.isCompact⟩, hvW,
    Set.univ_subset_iff.1 (hv ▸ Set.iUnion_mono fun i ↦ subset_closure)⟩

/-- A shrinking of a finite open cover `W` of a compact Hausdorff space: a finite compact cover with
the same indices whose members lie in the members of `W`
(`TauCeti.Topology.FiniteOpenCover.exists_compacts_subset`). It is an abbreviation so that its
indices are visibly those of `W`, as the Čech complexes compared along it require. -/
noncomputable abbrev FiniteOpenCover.shrink {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (W : FiniteOpenCover X) : FiniteCompactCover X :=
  ⟨W.n, W.exists_compacts_subset.choose, W.exists_compacts_subset.choose_spec.2⟩

/-- The members of the shrinking of a finite open cover `W` lie in the corresponding members of
`W`. -/
theorem FiniteOpenCover.shrink_compacts_subset {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (W : FiniteOpenCover X) (i : ULift.{u} (Fin W.n)) :
    (W.shrink.compacts i : Set X) ⊆ W.opens i :=
  W.exists_compacts_subset.choose_spec.1 i

/-- **Enlarging a shrinking along a refinement.** If the finite open cover `W'` refines `W` along
`φ`, there is a family `L` of compact sets indexed like `W` that covers the space, with
`W.shrink.compacts i ≤ L i ⊆ W.opens i` for every `i` and `W'.shrink.compacts j ≤ L (φ.f j)` for
every `j`. -/
theorem FiniteOpenCover.exists_compacts_shrink_le {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {W W' : FiniteOpenCover X}
    (φ : W'.toFormalCoproduct ⟶ W.toFormalCoproduct) :
    ∃ L : ULift.{u} (Fin W.n) → Compacts X, (∀ i, W.shrink.compacts i ≤ L i) ∧
      ⋃ i, (L i : Set X) = Set.univ ∧ (∀ i, (L i : Set X) ⊆ W.opens i) ∧
        ∀ j, W'.shrink.compacts j ≤ L (φ.f j) := by
  classical
  refine ⟨fun i ↦ W.shrink.compacts i ⊔
      (Finset.univ.filter fun j ↦ φ.f j = i).sup W'.shrink.compacts, fun _ ↦ le_sup_left,
    Set.univ_subset_iff.1 (W.shrink.iUnion_eq_univ ▸ Set.iUnion_mono fun i ↦
      Set.subset_union_left), fun i ↦ ?_, fun j ↦ le_sup_of_le_right
        (Finset.le_sup (f := W'.shrink.compacts) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))⟩
  simp only [Compacts.coe_sup]
  refine Set.union_subset (W.shrink_compacts_subset i) ?_
  rw [Compacts.coe_finset_sup]
  refine Finset.sup_le fun j hj ↦ ?_
  obtain rfl := (Finset.mem_filter.1 hj).2
  exact (W'.shrink_compacts_subset j).trans (leOfHom (φ.φ j))

/-- Point-neighborhood covers with finitely many distinct opens, ordered towards refinement. -/
abbrev finiteRangePointCover (X : Type u) [TopologicalSpace X] :=
  {W : PointOpenCover X // (Set.range W.opens).Finite}

/-- On a compact space every point-neighborhood cover has a refinement with finitely many
distinct opens. -/
theorem PointOpenCover.exists_finiteRange_refinement {X : Type u} [TopologicalSpace X]
    [CompactSpace X] (U : PointOpenCover X) :
    ∃ W : finiteRangePointCover X, U ≤ W.val := by
  classical
  obtain ⟨V, ⟨φ⟩⟩ := FiniteOpenCover.exists_refinement U.opens U.isOpenCover
  choose a ha using V.isOpenCover.exists_mem
  let W : PointOpenCover X := ⟨fun x ↦ V.opens (a x), ha⟩
  have hW : (Set.range W.opens).Finite :=
    (Set.finite_range V.opens).subset (by rintro _ ⟨x, rfl⟩; exact ⟨a x, rfl⟩)
  exact ⟨⟨W, hW⟩, ⟨(⟨a, fun _ ↦ 𝟙 _⟩ : W.toFormalCoproduct ⟶ V.toFormalCoproduct) ≫ φ⟩⟩

namespace finiteRangePointCover

variable {X : Type u} [TopologicalSpace X]

instance : IsDirectedOrder (finiteRangePointCover X) where
  directed U V := by
    refine ⟨⟨U.val.inter V.val, ?_⟩, U.val.le_inter_left V.val, U.val.le_inter_right V.val⟩
    refine ((U.property.prod V.property).image
      (fun p : Opens X × Opens X ↦ p.1 ⊓ p.2)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨(U.val.opens x, V.val.opens x), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, rfl⟩

instance : Nonempty (finiteRangePointCover X) :=
  ⟨⟨default, Set.finite_range_const⟩⟩

/-- Forget that a point-neighborhood cover has finite range. -/
abbrev inclusion : finiteRangePointCover X ⥤ PointOpenCover X :=
  (show Monotone (fun W : finiteRangePointCover X ↦ W.val) from fun _ _ h ↦ h).functor

/-- On compact spaces, finite-range point-neighborhood covers are cofinal among all point
covers. -/
instance [CompactSpace X] : (inclusion (X := X)).Final :=
  (Monotone.final_functor_iff _).2 PointOpenCover.exists_finiteRange_refinement

end finiteRangePointCover

section Rectangles

variable {X₁ X₂ : TopCat.{u}} {ι κ : Type u}

-- Exposed so that downstream Čech computations see the members `U i ×ˢ V j` definitionally.
/-- The **rectangles** `U i × V j` of families of opens `U` of `X₁` and `V` of `X₂`, as a family
of opens of `X₁ × X₂` indexed by `ι × κ`. -/
@[expose]
def rectangleOpens (U : ι → Opens X₁) (V : κ → Opens X₂) (ij : ι × κ) :
    Opens (TopCat.of (X₁ × X₂)) :=
  U ij.1 ×ˢ V ij.2

variable {U : ι → Opens X₁} {V : κ → Opens X₂}

@[simp]
theorem rectangleOpens_apply (ij : ι × κ) : rectangleOpens U V ij = U ij.1 ×ˢ V ij.2 :=
  (rfl)

/-- The rectangles of two open covers form an open cover of the product. -/
theorem isOpenCover_rectangleOpens (hU : IsOpenCover U) (hV : IsOpenCover V) :
    IsOpenCover (rectangleOpens U V) :=
  (hU.comap TopCat.prodFst.hom).inf (hV.comap TopCat.prodSnd.hom)

variable (U V)

-- Exposed so that downstream Čech computations see the reindexing `Prod.fst` definitionally.
/-- The rectangles refine the inverse image `pr₁⁻¹ U` of `U` along the first projection, through
the reindexing `(i, j) ↦ i`. -/
@[expose]
def rectangleOpensFst : FormalCoproduct.mk (ι × κ) (rectangleOpens U V) ⟶
    FormalCoproduct.mk ι fun i ↦ (Opens.map TopCat.prodFst).obj (U i) :=
  ⟨Prod.fst, fun _ ↦ homOfLE fun _ h ↦ h.1⟩

-- Exposed so that downstream Čech computations see the reindexing `Prod.snd` definitionally.
/-- The rectangles refine the inverse image `pr₂⁻¹ V` of `V` along the second projection, through
the reindexing `(i, j) ↦ j`. -/
@[expose]
def rectangleOpensSnd : FormalCoproduct.mk (ι × κ) (rectangleOpens U V) ⟶
    FormalCoproduct.mk κ fun j ↦ (Opens.map TopCat.prodSnd).obj (V j) :=
  ⟨Prod.snd, fun _ ↦ homOfLE fun _ h ↦ h.2⟩

@[simp]
theorem rectangleOpensFst_f : (rectangleOpensFst U V).f = Prod.fst :=
  (rfl)

@[simp]
theorem rectangleOpensSnd_f : (rectangleOpensSnd U V).f = Prod.snd :=
  (rfl)

/-- **Rectangles of finite covers are cofinal on a product of compact spaces.** For compact `X₁`
and `X₂`, every open cover `W` of `X₁ × X₂` is refined by the rectangles of a finite open cover
of `X₁` and a finite open cover of `X₂`. -/
theorem exists_rectangleOpens_refinement [CompactSpace X₁] [CompactSpace X₂] {ν : Type u}
    {W : ν → Opens (TopCat.of (X₁ × X₂))} (hW : IsOpenCover W) :
    ∃ (U : FiniteOpenCover X₁) (V : FiniteOpenCover X₂),
      Nonempty (FormalCoproduct.mk _ (rectangleOpens U.opens V.opens) ⟶
        FormalCoproduct.mk ν W) := by
  obtain ⟨U, V, hU, hV, hUV⟩ := hW.exists_finset_prod_subset
  obtain ⟨T₁, ⟨e₁⟩⟩ := FiniteOpenCover.exists_iso ((↑) : U → Opens X₁) hU
  obtain ⟨T₂, ⟨e₂⟩⟩ := FiniteOpenCover.exists_iso ((↑) : V → Opens X₂) hV
  choose k hk using fun (u : U) (v : V) ↦ hUV u u.property v v.property
  refine ⟨T₁, T₂, ⟨⟨fun ij ↦ k (e₁.hom.f ij.1) (e₂.hom.f ij.2), fun ij ↦ homOfLE ?_⟩⟩⟩
  -- the members of `T₁` and `T₂` are the members of `U` and `V` named by `e₁` and `e₂`
  intro z hz
  refine hk _ _ ⟨?_, ?_⟩
  · rw [← FiniteOpenCover.opens_eq_of_iso e₁]
    exact hz.1
  · rw [← FiniteOpenCover.opens_eq_of_iso e₂]
    exact hz.2

end Rectangles

end TauCeti.Topology

namespace TopCat.Presheaf

/-- A covering sieve of a paracompact normal open admits a locally finite open shrinking
indexed by its arrows. The closure of each member lies in the corresponding domain. -/
theorem cover_shrinking {X : TopCat.{u}} {U : Opens X} [ParacompactSpace U] [NormalSpace U]
    (S : (Opens.grothendieckTopology X).Cover U) :
    ∃ V : S.Arrow → Opens U, IsOpenCover V ∧ LocallyFinite (fun i ↦ (V i : Set U)) ∧
      ∀ i, closure (V i : Set U) ⊆ Subtype.val ⁻¹' (i.Y : Set X) := by
  let A (i : S.Arrow) : Opens U := (Opens.map U.inclusion').obj i.Y
  have hA : ⋃ i, (A i : Set U) = Set.univ := Set.iUnion_eq_univ_iff.2 fun x ↦ by
    obtain ⟨Y, f, hf, hx⟩ := S.property x.val x.property
    exact ⟨⟨Y, f, hf⟩, hx⟩
  obtain ⟨V, ho, hc, hf, hv⟩ := precise_refinement (fun i ↦ (A i : Set U))
    (fun i ↦ (A i).isOpen) hA
  obtain ⟨W, hw, hwo, hsub⟩ := exists_iUnion_eq_closure_subset ho hf.point_finite hc
  exact ⟨fun i ↦ ⟨W i, hwo i⟩, IsOpenCover.of_sets hwo hw,
    hf.subset (fun i ↦ subset_closure.trans (hsub i)), fun i ↦ (hsub i).trans (hv i)⟩

end TopCat.Presheaf
