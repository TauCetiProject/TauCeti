/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Path
import Mathlib.Data.Fintype.Order
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.Path.RealCoordinate
import TauCeti.Topology.UnitInterval.PathConnected

/-!
# Surjective loops from finite path covers

A nonempty Hausdorff preconnected space covered by finitely many paths is the image of a single
path, and hence of a single loop. The result is meant to parametrize the compact connected
boundary in the `gamma` field of `TauCeti.CutOpenData`. It proves the finite path-cover statement
(and its path-connected version, with no separation assumption), records the local path-cover
property `TauCeti.LocallyPathCovered`, and shows that spaces modelled on `Fin 1 → ℝ`, and open
subsets of spaces modelled on a space admitting an open embedding into `ℝ`, are locally
path-covered. The `IsOpenEmbedding` version also covers spaces modelled on
`EuclideanSpace ℝ (Fin 1)`, via its coordinate homeomorphism to `ℝ`. In particular the loop
theorem applies to compact, preconnected, nonempty spaces of this kind — for example a
one-dimensional regular level (`TauCeti.regularLevelChartedSpace`), or the boundary of a regular
sublevel of a surface, whenever it is compact, connected and nonempty. No separation assumption
is needed for locally path-covered spaces.

## Main results

* `TauCeti.exists_surjective_of_finite_path_cover`: a nonempty Hausdorff preconnected space
  covered by finitely many paths is the image of a single path.
* `TauCeti.exists_surjective_loop_of_finite_path_cover`: the same statement with a loop.
* `TauCeti.exists_surjective_of_finite_path_cover_of_pathConnectedSpace`: the finite path-cover
  statement for path-connected spaces, with no separation assumption.
* `TauCeti.exists_surjective_loop_of_finite_path_cover_of_pathConnectedSpace`: the same statement
  with a loop.
* `TauCeti.pathConnectedSpace_of_finite_path_cover`: a nonempty Hausdorff preconnected space
  covered by finitely many paths is path-connected.
* `TauCeti.LocallyPathCovered` and `TauCeti.locallyPathCovered_iff`: a space where every point has
  an open neighbourhood contained in the range of a path.
* `TauCeti.LocallyPathCovered.of_isOpenQuotientMap`: local path coverage transfers along an open
  quotient map.
* `TauCeti.LocallyPathCovered.pathConnectedSpace`: a preconnected nonempty locally path-covered
  space is path-connected.
* `TauCeti.LocallyPathCovered.exists_surjective_loop`: a compact preconnected nonempty locally
  path-covered space admits a surjective loop.
* `TauCeti.pathConnectedSpace_of_isOpen_pathComponent`: a nonempty preconnected space whose path
  components are open is path-connected.
* `Topology.IsOpenEmbedding.locallyPathCovered_of_chartedSpace` and
  `TauCeti.locallyPathCovered_of_chartedSpace_fin_one`: a space modelled on a space admitting an
  open embedding into `ℝ`, in particular on `Fin 1 → ℝ`, is locally path-covered.
* `IsOpen.locallyPathCovered_of_chartedSpace`: an open subset of a space modelled on a space
  admitting an open embedding into `ℝ` is locally path-covered.

## Auxiliary results

* `ContinuousOn.exists_apply_eq_of_le_of_le`: a continuous map from a preconnected space that
  takes a value at or below `y` and a value at or above `y` in an injective continuous real
  coordinate passes through `y`.

## References

* C. Anghel and R. Stan, *Uniformization of Riemann surfaces revisited*, arXiv:2008.12189v2,
  §6 (Theorem 12): the exhaustion argument whose cut-open retraction step, formalized through
  `TauCeti.CutOpenData`, motivates the boundary parametrization here. The finite path-cover and
  surjective-loop results are this library's own topological input for that parametrization.
-/

public section

open Set Topology
open scoped unitInterval

namespace TauCeti

/-- If `g` is continuous and injective on a set `W`, and a continuous map `γ` into `W` from a
preconnected space takes a value at or below `y` and a value at or above `y` in the coordinate
`g`, then `γ` passes through `y`. -/
theorem _root_.ContinuousOn.exists_apply_eq_of_le_of_le {X : Type*} [TopologicalSpace X] {W : Set X}
    {g : X → ℝ} (hg : ContinuousOn g W) (hinj : InjOn g W)
    {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] {γ : Y → X}
    (hγ : Continuous γ) {a b : Y} {y : X}
    (hγW : ∀ t, γ t ∈ W) (hyW : y ∈ W) (h0 : g (γ a) ≤ g y) (h1 : g y ≤ g (γ b)) :
    ∃ t, γ t = y := by
  have hG : Continuous fun t : Y => g (γ t) := hg.comp_continuous hγ hγW
  obtain ⟨t, ht⟩ := intermediate_value_univ a b hG ⟨h0, h1⟩
  exact ⟨t, hinj (hγW t) hyW ht⟩

section PathConnectedCover

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]

/-- **Merging a finite path cover.** If a path-connected space is covered by the ranges of finitely
many paths, then it is the range of a single path. -/
theorem exists_surjective_of_finite_path_cover_of_pathConnectedSpace {ι : Type*} [Finite ι]
    (a : ι → C(I, X)) (hcover : ∀ x : X, ∃ i, x ∈ range (a i)) :
    ∃ f : C(I, X), Function.Surjective f := by
  have : Nonempty C(I, X) :=
    ⟨ContinuousMap.const I (inferInstance : PathConnectedSpace X).nonempty.some⟩
  have hD : Directed (· ⊆ ·) (fun f : C(I, X) => range f) := by
    intro f g
    let P : Path (f 0) (f 1) := ⟨f, rfl, rfl⟩
    let Q : Path (g 0) (g 1) := ⟨g, rfl, rfl⟩
    let R : Path (f 1) (g 0) := PathConnectedSpace.somePath (f 1) (g 0)
    let h : C(I, X) := (P.trans (R.trans Q)).toContinuousMap
    have hh : range h = range P ∪ range R ∪ range Q := by
      change range (P.trans (R.trans Q)) = _
      rw [Path.trans_range, Path.trans_range, union_assoc]
    have hP : range P = range f := by rw [Path.coe_mk']
    have hQ : range Q = range g := by rw [Path.coe_mk']
    refine ⟨h, ?_, ?_⟩
    · change range f ⊆ range h
      rw [hh, ← hP]
      intro x hx
      exact Or.inl (Or.inl hx)
    · change range g ⊆ range h
      rw [hh, ← hQ]
      intro x hx
      exact Or.inr hx
  obtain ⟨f, hf⟩ := hD.finite_le a
  exact ⟨f, fun x => by
    obtain ⟨i, hi⟩ := hcover x
    exact hf i hi⟩

/-- **A path-connected space covered by finitely many paths admits a surjective loop.** -/
theorem exists_surjective_loop_of_finite_path_cover_of_pathConnectedSpace {ι : Type*} [Finite ι]
    (a : ι → C(I, X)) (hcover : ∀ x : X, ∃ i, x ∈ range (a i)) :
    ∃ γ : C(I, X), Function.Surjective γ ∧ γ 0 = γ 1 := by
  obtain ⟨f, hf⟩ := exists_surjective_of_finite_path_cover_of_pathConnectedSpace a hcover
  let P : Path (f 0) (f 1) := ⟨f, rfl, rfl⟩
  refine ⟨(P.trans P.symm).toContinuousMap, ?_, ?_⟩
  · rw [← Set.range_eq_univ, Path.coe_toContinuousMap, Path.trans_range, Path.symm_range]
    have hP : range P = range f := by rw [Path.coe_mk']
    rw [hP, Set.union_self, hf.range_eq]
  · exact (P.trans P.symm).source.trans (P.trans P.symm).target.symm

end PathConnectedCover

section PreconnectedPathComponent

variable {X : Type*} [TopologicalSpace X]

/-- A nonempty preconnected space whose path components are open is path-connected. -/
theorem pathConnectedSpace_of_isOpen_pathComponent [PreconnectedSpace X] [Nonempty X]
    (h : ∀ x : X, IsOpen (pathComponent x)) : PathConnectedSpace X :=
  ⟨‹Nonempty X›, PreconnectedSpace.induction₂ Joined
    (fun x => (h x).mem_nhds (mem_pathComponent_self x)) inferInstance⟩

end PreconnectedPathComponent

section HausdorffPreconnectedCover

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A nonempty Hausdorff preconnected space covered by the ranges of finitely many paths is
path-connected. -/
theorem pathConnectedSpace_of_finite_path_cover [PreconnectedSpace X] [Nonempty X]
    {ι : Type*} [Finite ι] (a : ι → C(I, X))
    (hcover : ∀ x : X, ∃ i, x ∈ range (a i)) : PathConnectedSpace X := by
  -- The path ranges form a locally finite cover by compact, hence closed, sets. Since the space
  -- is preconnected, any two indices are linked by a chain of ranges whose consecutive members
  -- meet, and any two points in a common range are joined by a path.
  have htrans := IsPreconnected.transGen_of_iUnion_of_isClosed (s := fun i => range (a i))
    (locallyFinite_of_finite _)
    (by rw [iUnion_eq_univ_iff.2 hcover]; exact isPreconnected_univ)
    (fun i => (isCompact_range (a i).continuous).isClosed)
  have hjoin : ∀ i, ∀ s t : I, Joined (a i s) (a i t) := fun i s t =>
    (PathConnectedSpace.joined s t).map (a i).continuous
  have hstep : ∀ i j, (range (a i) ∩ range (a j)).Nonempty → Joined (a i 0) (a j 0) := by
    rintro i j ⟨z, ⟨s, hs⟩, ⟨t, ht⟩⟩
    have hmid : a i s = a j t := hs.trans ht.symm
    exact (hjoin i 0 s).trans (by rw [hmid]; exact hjoin j t 0)
  have hchain : ∀ i j, Relation.TransGen (fun i j => (range (a i) ∩ range (a j)).Nonempty) i j →
      Joined (a i 0) (a j 0) := fun i j h => by
    simpa [Relation.transGen_eq_self] using
      Relation.TransGen.lift (p := Joined) (fun i => a i 0) (fun p q hpq => hstep p q hpq) i j h
  refine ⟨‹Nonempty X›, fun x y => ?_⟩
  obtain ⟨i, hi⟩ := hcover x
  obtain ⟨j, hj⟩ := hcover y
  obtain ⟨s, rfl⟩ := hi
  obtain ⟨t, rfl⟩ := hj
  have hbase := hchain i j (htrans i j ⟨a i 0, mem_range_self _⟩
    ⟨a j 0, mem_range_self _⟩)
  exact (hjoin i 0 s).symm.trans (hbase.trans (hjoin j 0 t))

/-- **Merging a finite path cover.** If a nonempty Hausdorff preconnected space is covered by the
ranges of finitely many paths, then it is the range of a single path. -/
theorem exists_surjective_of_finite_path_cover {ι : Type*} [Finite ι]
    [Nonempty X] [PreconnectedSpace X] (a : ι → C(I, X))
    (hcover : ∀ x : X, ∃ i, x ∈ range (a i)) :
    ∃ f : C(I, X), Function.Surjective f := by
  have : PathConnectedSpace X := pathConnectedSpace_of_finite_path_cover a hcover
  exact exists_surjective_of_finite_path_cover_of_pathConnectedSpace a hcover

/-- **A nonempty Hausdorff preconnected space covered by finitely many paths admits a surjective
loop.** -/
theorem exists_surjective_loop_of_finite_path_cover {ι : Type*} [Finite ι]
    [Nonempty X] [PreconnectedSpace X] (a : ι → C(I, X))
    (hcover : ∀ x : X, ∃ i, x ∈ range (a i)) :
    ∃ γ : C(I, X), Function.Surjective γ ∧ γ 0 = γ 1 := by
  have : PathConnectedSpace X := pathConnectedSpace_of_finite_path_cover a hcover
  exact exists_surjective_loop_of_finite_path_cover_of_pathConnectedSpace a hcover

end HausdorffPreconnectedCover

section LocallyPathCovered

variable {X : Type*} [TopologicalSpace X]

/-- A space is locally path-covered if every point has an open neighbourhood contained in the
range of a path. This is the local hypothesis under which compactness produces a finite path
cover. -/
def LocallyPathCovered (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ f : C(I, X), U ⊆ range f

/-- A space is locally path-covered exactly when every point has an open neighbourhood contained
in the range of a path. -/
theorem locallyPathCovered_iff :
    LocallyPathCovered X ↔ ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ f : C(I, X), U ⊆ range f :=
  Iff.rfl

/-- Local path coverage transfers along an open quotient map. -/
theorem LocallyPathCovered.of_isOpenQuotientMap {Y : Type*} [TopologicalSpace Y]
    {p : X → Y} (hX : LocallyPathCovered X) (hp : IsOpenQuotientMap p) : LocallyPathCovered Y := by
  intro y
  obtain ⟨x, rfl⟩ := hp.surjective y
  obtain ⟨U, hUopen, hxU, f, hUf⟩ := hX x
  let g : C(I, Y) := ⟨fun t => p (f t), hp.continuous.comp f.continuous⟩
  refine ⟨p '' U, hp.isOpenMap U hUopen, ⟨x, hxU, rfl⟩, g, ?_⟩
  rintro z ⟨u, huU, rfl⟩
  obtain ⟨t, ht⟩ := hUf huU
  exact ⟨t, by simp [g, ht]⟩

/-- A preconnected nonempty locally path-covered space is path-connected. -/
theorem LocallyPathCovered.pathConnectedSpace [PreconnectedSpace X] [Nonempty X]
    (hX : LocallyPathCovered X) : PathConnectedSpace X := by
  -- Each point of a path component has an open neighbourhood contained in that component, so
  -- every path component is open.
  refine pathConnectedSpace_of_isOpen_pathComponent fun x => ?_
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨U, hUopen, hyU, f, hUf⟩ := hX y
  exact Filter.mem_of_superset (hUopen.mem_nhds hyU) fun z hz =>
    hy.trans ((isPathConnected_range f.continuous).subset_pathComponent (hUf hyU) (hUf hz))

/-- **A compact preconnected nonempty locally path-covered space admits a surjective loop.** -/
theorem LocallyPathCovered.exists_surjective_loop [CompactSpace X] [PreconnectedSpace X]
    [Nonempty X] (hX : LocallyPathCovered X) :
    ∃ γ : C(I, X), Function.Surjective γ ∧ γ 0 = γ 1 := by
  have : PathConnectedSpace X := hX.pathConnectedSpace
  choose U hUopen hxU f hUf using hX
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hUopen
    (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  let b : S → C(I, X) := fun x => f x.val
  have hcover : ∀ y : X, ∃ x : S, y ∈ range (b x) := by
    intro y
    have hy : y ∈ ⋃ x ∈ S, U x := hS (mem_univ y)
    obtain ⟨x, hxS, hyU⟩ := mem_iUnion₂.mp hy
    exact ⟨⟨x, hxS⟩, hUf x hyU⟩
  exact exists_surjective_loop_of_finite_path_cover_of_pathConnectedSpace b hcover

/-- **A space modelled on a space admitting an open embedding into `ℝ` is locally path-covered.** -/
theorem _root_.Topology.IsOpenEmbedding.locallyPathCovered_of_chartedSpace {H : Type*}
    [TopologicalSpace H] [ChartedSpace H X] {φ : H → ℝ} (hφ : IsOpenEmbedding φ) :
    LocallyPathCovered X := by
  intro x
  let e : OpenPartialHomeomorph X H := chartAt H x
  let W : Set X := e.source
  let g : X → ℝ := fun y => φ (e y)
  have hxW : x ∈ W := mem_chart_source H x
  have hg : IsOpenEmbedding (W.domRestrict g) := hφ.comp e.isOpenEmbedding_restrict
  have hgcont : ContinuousOn g W := continuousOn_iff_continuous_domRestrict.2 hg.continuous
  have hginj : InjOn g W := injOn_iff_injective.2 hg.isEmbedding.injective
  obtain ⟨γ, hγW, hγg⟩ := hg.exists_path_forall_lt_and_lt (K := {x})
    isCompact_singleton isPreconnected_singleton (singleton_nonempty x)
    (singleton_subset_iff.2 hxW)
  have hγx := hγg x (mem_singleton x)
  let U : Set X := W ∩ g ⁻¹' Ioo (g (γ 0)) (g (γ 1))
  have hUopen : IsOpen U :=
    e.isOpen_inter_preimage (isOpen_Ioo.preimage hφ.continuous)
  refine ⟨U, hUopen, ⟨hxW, hγx⟩, γ, ?_⟩
  intro y hy
  obtain ⟨hyW, hyIoo⟩ := hy
  obtain ⟨t, ht⟩ := hgcont.exists_apply_eq_of_le_of_le hginj γ.continuous (a := 0) (b := 1)
    hγW hyW hyIoo.1.le hyIoo.2.le
  exact ⟨t, ht⟩

/-- **An open subset of a space modelled on a space admitting an open embedding into `ℝ` is
locally path-covered.** Every point of `C` has a neighbourhood open in `C` and contained in the
range of a path in `C`. -/
theorem _root_.IsOpen.locallyPathCovered_of_chartedSpace {H : Type*} [TopologicalSpace H]
    [ChartedSpace H X]
    {C : Set X} (hC : IsOpen C) {φ : H → ℝ} (hφ : IsOpenEmbedding φ) :
    LocallyPathCovered C :=
  hφ.locallyPathCovered_of_chartedSpace (X := (⟨C, hC⟩ : TopologicalSpace.Opens X))

/-- **A space modelled on `Fin 1 → ℝ` is locally path-covered.** -/
theorem locallyPathCovered_of_chartedSpace_fin_one [ChartedSpace (Fin 1 → ℝ) X] :
    LocallyPathCovered X :=
  (Homeomorph.funUnique (Fin 1) ℝ).isOpenEmbedding.locallyPathCovered_of_chartedSpace

end LocallyPathCovered

end TauCeti
