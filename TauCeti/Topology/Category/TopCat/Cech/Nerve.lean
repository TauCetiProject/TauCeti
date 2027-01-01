/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Sets.OpenCover
import Mathlib.Topology.ContinuousMap.Sigma
import TauCeti.Topology.Maps.OpenQuotient
import TauCeti.Topology.Sets.Opens

/-!
# The Čech nerve of a family of open subsets

The disjoint union of the members of a family of open subsets maps to the ambient space. This
map is open, and it is an open quotient map exactly when the family covers. Its Čech nerve
packages the iterated intersections and all face and degeneracy maps in the topological category.
Maps of covered spaces induce maps of the corresponding arrows. A map from a connected space lifts
to the disjoint union exactly when its image lies in one member of the family.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace
open scoped Simplicial

universe u

namespace TauCeti.TopCat

variable {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)

/-- The map from the disjoint union of a family of open subsets to the ambient space. -/
def openCoverMap : TopCat.of (Σ i, U i) ⟶ X :=
  TopCat.ofHom ⟨fun p => p.2.val, continuous_sigma fun _ => continuous_subtypeVal⟩

/-- The cover map sends a point of a member of the family to the same point of the ambient
space. -/
@[simp]
-- Avoid indexing on the two definitionally equal presentations of the continuous-map type.
theorem openCoverMap_apply (p : Σ i, U i) :
    DFunLike.coe (F := no_index _) (ConcreteCategory.hom (openCoverMap U)) p = (p.2 : X) :=
  (rfl)

/-- A continuous map from a connected space lifts along the map from the disjoint union of a family
of open subsets exactly when its image lies in one member of the family. -/
theorem exists_openCoverMap_comp_eq_iff {Z : Type*} [TopologicalSpace Z] [ConnectedSpace Z]
    (g : C(Z, X)) :
    (∃ l : C(Z, Σ i, U i), (openCoverMap U).hom.comp l = g) ↔ ∃ i, Set.range g ⊆ U i := by
  refine ⟨?_, fun ⟨i, hi⟩ ↦
    ⟨⟨fun z ↦ ⟨i, g z, Set.range_subset_iff.1 hi z⟩,
      continuous_sigmaMk.comp (g.continuous.subtype_mk _)⟩, rfl⟩⟩
  rintro ⟨l, rfl⟩
  obtain ⟨i, l', -, hl⟩ := l.continuous.exists_lift_sigma
  exact ⟨i, Set.range_subset_iff.2 fun z ↦ by simp [hl]⟩

/-- The map of a family of opens, regarded as an arrow for its Čech nerve. -/
abbrev openCoverArrow : Arrow TopCat.{u} :=
  Arrow.mk (openCoverMap U)

/-- The map from the disjoint union of open subspaces is open. -/
theorem isOpenMap_openCoverMap : IsOpenMap (openCoverMap U) :=
  isOpenMap_sigma.mpr fun i => (U i).isOpen.isOpenMap_subtypeVal

/-- The cover map is surjective exactly when the family is an open cover. -/
@[simp]
-- Avoid indexing on the two definitionally equal presentations of the continuous-map type.
theorem openCoverMap_surjective_iff :
    @Function.Surjective (Σ i, U i) X
        (DFunLike.coe (F := no_index _) (ConcreteCategory.hom (openCoverMap U))) ↔
      IsOpenCover U := by
  -- By definition, `openCoverMap U` is the map of `isOpenQuotientMap_sigma_val_of_isOpen`.
  refine ⟨fun h ↦ .of_sets (fun i ↦ (U i).isOpen) (Set.eq_univ_of_forall fun x ↦ ?_), fun hU ↦
    (isOpenQuotientMap_sigma_val_of_isOpen (fun i ↦ (U i).isOpen) hU.exists_mem).surjective⟩
  obtain ⟨⟨i, y⟩, rfl⟩ := h x
  exact Set.mem_iUnion.2 ⟨i, y.property⟩

/-- The disjoint-union map is an open quotient map exactly when the family is an open cover. -/
@[simp]
-- Avoid indexing on the two definitionally equal presentations of the continuous-map type.
theorem isOpenQuotientMap_openCoverMap_iff :
    @IsOpenQuotientMap (Σ i, U i) X _ _
        (DFunLike.coe (F := no_index _) (ConcreteCategory.hom (openCoverMap U))) ↔
      IsOpenCover U :=
  -- By definition, `openCoverMap U` is the map of `isOpenQuotientMap_sigma_val_of_isOpen`.
  ⟨fun h ↦ (openCoverMap_surjective_iff U).1 h.surjective, fun hU ↦
    isOpenQuotientMap_sigma_val_of_isOpen (fun i ↦ (U i).isOpen) hU.exists_mem⟩

/-- A map of covered spaces gives a map of the corresponding arrows. -/
def openCoverArrowMap {Y : TopCat.{u}} {κ : Type u} (V : κ → Opens Y)
    (f : X ⟶ Y) (r : ι → κ) (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) :
    openCoverArrow U ⟶ openCoverArrow V where
  left := TopCat.ofHom ⟨Sigma.map r fun i ↦ (hf i).restrict f (U i) (V (r i)),
    Continuous.sigma_map fun i ↦ f.hom.continuous.restrict (hf i)⟩
  right := f
  w := by ext p; rfl

/-- The arrow map sends a point of a member `U i` to the same point, mapped by `f`, of the
member `V (r i)`. -/
@[simp]
-- Avoid indexing on the two definitionally equal presentations of the continuous-map type.
theorem openCoverArrowMap_left_apply {Y : TopCat.{u}} {κ : Type u} (V : κ → Opens Y)
    (f : X ⟶ Y) (r : ι → κ) (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) (p : Σ i, U i) :
    DFunLike.coe (F := no_index _) (ConcreteCategory.hom (openCoverArrowMap U V f r hf).left) p =
      (⟨r p.1, f p.2, hf p.1 p.2.property⟩ : Σ k, V k) :=
  (rfl)

/-- The arrow map is `f` on the ambient spaces. -/
@[simp]
theorem openCoverArrowMap_right {Y : TopCat.{u}} {κ : Type u} (V : κ → Opens Y)
    (f : X ⟶ Y) (r : ι → κ) (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) :
    (openCoverArrowMap U V f r hf).right = f :=
  (rfl)

/-- The identity map of a covered space induces the identity arrow map. -/
@[simp]
theorem openCoverArrowMap_id :
    openCoverArrowMap U U (𝟙 X) id (fun _ _ h => h) = 𝟙 (openCoverArrow U) := by
  ext p <;> rfl

/-- Maps of covered spaces compose as maps of Čech-nerve arrows. -/
theorem openCoverArrowMap_comp {Y Z : TopCat.{u}} {κ τ : Type u}
    (V : κ → Opens Y) (W : τ → Opens Z) (f : X ⟶ Y) (g : Y ⟶ Z)
    (r : ι → κ) (s : κ → τ)
    (hf : ∀ i, Set.MapsTo f (U i) (V (r i)))
    (hg : ∀ j, Set.MapsTo g (V j) (W (s j))) :
    openCoverArrowMap U W (f ≫ g) (s ∘ r)
      (fun i _ hx => hg (r i) (hf i hx)) =
      openCoverArrowMap U V f r hf ≫ openCoverArrowMap V W g s hg := by
  ext p <;> rfl

section Tuples

variable {J : Type}

/-- The intersection of the members selected by a tuple of indices. -/
def openCoverTupleIntersection (a : J → ι) : Set X :=
  ⋂ j, (U (a j) : Set X)

@[simp]
theorem mem_openCoverTupleIntersection (a : J → ι) (x : X) :
    x ∈ openCoverTupleIntersection U a ↔ ∀ j, x ∈ U (a j) := by
  simp [openCoverTupleIntersection]

/-- For a finite tuple, the intersection of the selected members is their categorical product in
the lattice of open sets, the open indexing a factor of the Čech complex of the family. -/
theorem coe_piObj_eq_openCoverTupleIntersection [Finite J] (a : J → ι) :
    ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X) = openCoverTupleIntersection U a :=
  Opens.coe_piObj _

/-- A tuple intersection is contained in the intersection of any tuple of its indices. -/
theorem openCoverTupleIntersection_subset_comp {K : Type} (a : J → ι) (g : K → J) :
    openCoverTupleIntersection U a ⊆ openCoverTupleIntersection U (a ∘ g) :=
  Set.iInter_mono' fun k ↦ ⟨g k, subset_rfl⟩

/-- A map carrying each member `U i` into `V (r i)` carries the intersection of the members of
`U` selected by a tuple `a` into the intersection of the members of `V` selected by `r ∘ a`. -/
theorem mapsTo_openCoverTupleIntersection {Y : TopCat.{u}} {κ : Type u} (V : κ → Opens Y)
    (f : X ⟶ Y) (r : ι → κ) (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) (a : J → ι) :
    Set.MapsTo f (openCoverTupleIntersection U a) (openCoverTupleIntersection V (r ∘ a)) :=
  fun x hx ↦ (mem_openCoverTupleIntersection V _ _).2 fun j ↦
    hf (a j) ((mem_openCoverTupleIntersection U a x).1 hx j)

/-- Inclusion of a tuple intersection into the wide pullback of the open-cover map. -/
def openCoverTupleInclusion (a : J → ι) :
    TopCat.of (openCoverTupleIntersection U a) ⟶
      widePullback X (fun _ : J ↦ TopCat.of (Σ i, U i)) (fun _ ↦ openCoverMap U) :=
  WidePullback.lift (TopCat.ofHom (ContinuousMap.subtypeVal _))
    (fun j ↦ TopCat.ofHom (⟨fun x ↦ ⟨a j, x.val, (mem_openCoverTupleIntersection U a _).1
      x.property j⟩, continuous_sigmaMk.comp (continuous_subtypeVal.subtype_mk _)⟩))
    (fun _ ↦ by
      apply ConcreteCategory.hom_ext
      intro x
      rw [CategoryTheory.comp_apply, openCoverMap_apply]
      rfl)

@[reassoc (attr := simp)]
theorem openCoverTupleInclusion_base (a : J → ι) :
    openCoverTupleInclusion U a ≫ WidePullback.base (fun _ : J ↦ openCoverMap U) =
      TopCat.ofHom (ContinuousMap.subtypeVal _) :=
  WidePullback.lift_base _ _ _ _

/-- Each projection of the tuple inclusion gives the corresponding tagged point. -/
@[simp]
theorem openCoverTupleInclusion_π_apply (a : J → ι) (j : J)
    (x : openCoverTupleIntersection U a) :
    (WidePullback.π (fun _ : J ↦ openCoverMap U) j).hom
        ((openCoverTupleInclusion U a).hom x) =
      ⟨a j, x.val, (mem_openCoverTupleIntersection U a _).1 x.property j⟩ := by
  -- Use the categorical composition to apply the wide-pullback projection equation.
  change (openCoverTupleInclusion U a ≫ WidePullback.π (fun _ : J ↦ openCoverMap U) j) x = _
  rw [openCoverTupleInclusion, WidePullback.lift_π]
  rfl

/-- Maps from a connected source to the wide pullback are parametrized by a tuple and
a continuous map into its intersection. -/
theorem openCoverTupleInclusion_bijective {D : TopCat.{u}} [ConnectedSpace D] :
    Function.Bijective (fun z : Σ a : J → ι, D ⟶ TopCat.of (openCoverTupleIntersection U a) ↦
      z.2 ≫ openCoverTupleInclusion U z.1) := by
  constructor
  · rintro ⟨a, f⟩ ⟨b, g⟩ h
    have hab : a = b := by
      funext j
      let x : D := Classical.choice inferInstance
      let π := WidePullback.π (fun _ : J ↦ openCoverMap U) j
      have hp : f ≫ (openCoverTupleInclusion U a ≫ π) =
          g ≫ (openCoverTupleInclusion U b ≫ π) := by
        simpa only [← Category.assoc] using congrArg (· ≫ π) h
      have he := congrArg (fun k ↦ (k x).1) hp
      simp only [TopCat.hom_comp, ContinuousMap.comp_apply, π] at he
      rw [openCoverTupleInclusion_π_apply U a j (f.hom x),
        openCoverTupleInclusion_π_apply U b j (g.hom x)] at he
      exact he
    subst b
    apply congrArg (Sigma.mk a)
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    have hb := congrArg (fun k ↦ (k ≫ WidePullback.base (fun _ : J ↦ openCoverMap U)) x) h
    simpa only [Category.assoc, openCoverTupleInclusion_base, CategoryTheory.comp_apply,
      TopCat.hom_ofHom, ContinuousMap.subtypeVal_apply] using hb
  · intro f
    let b := f ≫ WidePullback.base (fun _ : J ↦ openCoverMap U)
    have hl (j : J) := (f ≫ WidePullback.π (fun _ : J ↦ openCoverMap U) j).hom.exists_lift_sigma
    choose a g hg using hl
    have hbase (j : J) (x : D) : ((g j x : U (a j)) : X) = b x := by
      have he := congrArg (fun h : C(D, Σ i, U i) ↦ ((h x).2 : X)) (hg j)
      have hp := congrArg (fun h : D ⟶ X ↦ h x) (by
        rw [Category.assoc, WidePullback.π_arrow] :
        (f ≫ WidePullback.π (fun _ : J ↦ openCoverMap U) j) ≫ openCoverMap U = b)
      simp only [CategoryTheory.comp_apply, openCoverMap_apply] at hp
      exact he.symm.trans hp
    let l : D ⟶ TopCat.of (openCoverTupleIntersection U a) :=
      TopCat.ofHom ⟨fun x ↦ ⟨b x, (mem_openCoverTupleIntersection U a _).2
        fun j ↦ hbase j x ▸ (g j x).property⟩, b.hom.continuous.subtype_mk _⟩
    refine ⟨⟨a, l⟩, WidePullback.hom_ext _ _ _ ?_ ?_⟩
    · intro j
      apply ConcreteCategory.hom_ext
      intro x
      simp only [TopCat.hom_comp, ContinuousMap.comp_apply]
      have he := congrArg (fun h : C(D, Σ i, U i) ↦ h x) (hg j)
      simp only [TopCat.hom_comp, ContinuousMap.comp_apply] at he
      rw [openCoverTupleInclusion_π_apply U a j (l.hom x), he]
      apply congrArg (Sigma.mk (a j))
      exact Subtype.ext (hbase j x).symm
    · rw [Category.assoc, openCoverTupleInclusion_base]
      rfl

/-- The inclusion of a tuple intersection into its term of the open-cover Čech nerve. -/
abbrev openCoverCechTupleInclusion {p : ℕ} (a : Fin (p + 1) → ι) :
    TopCat.of (openCoverTupleIntersection U a) ⟶ (openCoverArrow U).cechNerve _⦋p⦌ :=
  openCoverTupleInclusion U a

end Tuples

end TauCeti.TopCat
