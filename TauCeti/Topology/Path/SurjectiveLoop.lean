/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Path
import Mathlib.Data.Fin.SuccPred
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.Path.RealCoordinate
import TauCeti.Topology.UnitInterval.PathConnected

/-!
# Surjective loops from finite path covers

A nonempty Hausdorff preconnected space covered by finitely many paths is the image of a single
path, and hence of a single loop. This is the topological input for parametrizing a compact
connected boundary of a noncompact surface by a loop — the `gamma` field of `TauCeti.CutOpenData`
(`TauCeti/Topology/Retraction/CutOpen.lean`) — before cutting the surface open along a proper
ray. The result is intended for the `gamma` field of `CutOpenData` once the boundary is known to
be a compact connected `1`-manifold; this file does not construct that boundary or the map
`gamma` itself. It proves the finite path-cover statement (and its path-connected version, with
no separation assumption), records the local path-cover property `TauCeti.LocallyPathCovered`,
and shows that spaces modelled on `Fin 1 → ℝ` (or on `EuclideanSpace ℝ (Fin 1)`, via its
coordinate homeomorphism to `ℝ`), and open subsets of spaces modelled on a space admitting an
open embedding into `ℝ`, are locally path-covered. In particular the loop theorem applies to
compact, preconnected, nonempty spaces of this kind — for example a one-dimensional regular level
(`TauCeti.regularLevelChartedSpace`), or the boundary of a regular sublevel of a surface,
whenever it is compact, connected and nonempty. No separation assumption is needed for locally
path-covered spaces.

## Main results

* `TauCeti.exists_surjective_of_finite_path_cover`: a nonempty Hausdorff preconnected space
  covered by finitely many paths is the image of a single path.
* `TauCeti.exists_surjective_loop_of_finite_path_cover`: the same statement with a loop.
* `TauCeti.exists_surjective_of_finite_path_cover_of_pathConnected`: the finite path-cover
  statement for path-connected spaces, with no separation assumption.
* `TauCeti.exists_surjective_loop_of_finite_path_cover_of_pathConnected`: the same statement with
  a loop.
* `TauCeti.LocallyPathCovered` and `TauCeti.locallyPathCovered_iff`: a space where every point has
  an open neighbourhood contained in the range of a path.
* `TauCeti.LocallyPathCovered.of_isOpenQuotientMap`: local path coverage transfers along an open
  quotient map.
* `TauCeti.LocallyPathCovered.pathConnectedSpace`: a preconnected nonempty locally path-covered
  space is path-connected.
* `TauCeti.LocallyPathCovered.exists_surjective_loop`: a compact preconnected nonempty locally
  path-covered space admits a surjective loop.
* `Topology.IsOpenEmbedding.locallyPathCovered_of_chartedSpace` and
  `TauCeti.locallyPathCovered_of_chartedSpace_finOne`: a space modelled on a space admitting an
  open embedding into `ℝ`, in particular on `Fin 1 → ℝ`, is locally path-covered.
* `IsOpen.locallyPathCovered`: an open subset of a space modelled on a space admitting an open
  embedding into `ℝ` is locally path-covered.

## Auxiliary results

* `Topology.exists_apply_eq_of_le_of_le`: a path in a set that starts at or below a point and ends
  at or above it in an injective continuous real coordinate passes through it.

## References

* C. Anghel and R. Stan, *Uniformization of Riemann surfaces revisited*,
  arXiv:2008.12189v2, §6 (Theorem 12). Their exhaustion proof cuts a noncompact surface along a
  proper ray and uses a Tietze extension on the cut-open surface to construct a retraction onto a
  compact core. The loop parametrizes the original boundary (`CutOpenData.boundary`, the boundary
  circle) of the surface, not the boundary of the cut-open surface. The finite-path-cover lemmas
  and the local path-cover criterion are general topology and are not taken from the paper.
-/

public section

open Set Topology
open scoped unitInterval

namespace Topology

/-- If `g` is continuous and injective on a set `W`, and a path `γ` in `W` starts at or below `y`
and ends at or above `y` in the coordinate `g`, then `y` lies in the range of `γ`. -/
theorem exists_apply_eq_of_le_of_le {X : Type*} [TopologicalSpace X] {W : Set X}
    {g : X → ℝ} {γ : C(I, X)} {y : X} (hg : ContinuousOn g W) (hinj : InjOn g W)
    (hγW : ∀ t, γ t ∈ W) (hyW : y ∈ W) (h0 : g (γ 0) ≤ g y) (h1 : g y ≤ g (γ 1)) :
    ∃ t : I, γ t = y := by
  have hG : Continuous fun t : I => g (γ t) := hg.comp_continuous γ.continuous hγW
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) (1 : I) hG ⟨h0, h1⟩
  exact ⟨t, hinj (hγW t) hyW ht⟩

end Topology

namespace TauCeti

section PathConnectedCover

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]

/-- Merge the first two paths of a finite cover of a path-connected space, using a connecting path,
and reindex the remaining cover by `Fin (n + 1)`. -/
private theorem exists_fin_path_cover_merge {n : ℕ} (a : Fin (n + 2) → C(I, X))
    (hcover : ∀ x : X, ∃ i, x ∈ range (a i)) :
    ∃ b : Fin (n + 1) → C(I, X), ∀ x : X, ∃ i, x ∈ range (b i) := by
  let P : Path (a 0 0) (a 0 1) := ⟨a 0, rfl, rfl⟩
  let Q : Path (a 1 0) (a 1 1) := ⟨a 1, rfl, rfl⟩
  let R : Path (a 0 1) (a 1 0) := PathConnectedSpace.somePath (a 0 1) (a 1 0)
  let P' : Path (a 0 0) (a 1 0) := P.trans R
  let m : Path (a 0 0) (a 1 1) := P'.trans Q
  have hP_range : range P = range (a 0) := by rw [Path.coe_mk']
  have hQ_range : range Q = range (a 1) := by rw [Path.coe_mk']
  have hP'_range : range P' = range P ∪ range R := Path.trans_range P R
  have hm_range : range (m.toContinuousMap) = range P' ∪ range Q := by
    rw [Path.coe_toContinuousMap, Path.trans_range]
  have hm_sub : range (a 0) ∪ range (a 1) ⊆ range (m.toContinuousMap) := by
    intro x hx
    rw [hm_range, hP'_range]
    rcases hx with hx0 | hx1
    · exact Or.inl (Or.inl (by rwa [hP_range]))
    · exact Or.inr (by rwa [hQ_range])
  let b : Fin (n + 1) → C(I, X) := fun i =>
    Fin.cases m.toContinuousMap (fun k => a k.succ.succ) i
  have hb0 : b 0 = m.toContinuousMap := by simp [b]
  have hb1 : ∀ k : Fin n, b k.succ = a k.succ.succ := by
    intro k
    simp [b]
  have hbk : range (a 0) ∪ range (a 1) ⊆ range (b 0) := by
    rw [hb0]
    exact hm_sub
  refine ⟨b, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := hcover x
  by_cases hi0 : i = 0
  · exact ⟨0, hbk (Or.inl (hi0 ▸ hi))⟩
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi0
    by_cases hj0 : j = 0
    · exact ⟨0, hbk (Or.inr (by simpa [hj0] using hi))⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj0
      exact ⟨k.succ, by rw [hb1 k]; exact hi⟩

/-- **Merging a finite path cover.** A path-connected space covered by the ranges of finitely many
paths is the range of a single path. -/
private theorem exists_surjective_of_finite_path_cover_fin (n : ℕ) :
    ∀ (a : Fin n → C(I, X)), (∀ x : X, ∃ i, x ∈ range (a i)) →
      ∃ f : C(I, X), Function.Surjective f := by
  induction n with
  | zero =>
      intro a hcover
      obtain ⟨x⟩ := (inferInstance : PathConnectedSpace X).nonempty
      obtain ⟨i, _⟩ := hcover x
      exact i.elim0
  | succ n ih =>
      intro a hcover
      cases n with
      | zero =>
          refine ⟨a 0, fun x => ?_⟩
          obtain ⟨i, hi⟩ := hcover x
          fin_cases i
          exact hi
      | succ n =>
          obtain ⟨b, hcover_b⟩ := exists_fin_path_cover_merge a hcover
          exact ih b hcover_b

/-- **Merging a finite path cover.** If a path-connected space is covered by the ranges of finitely
many paths, then it is the range of a single path. -/
theorem exists_surjective_of_finite_path_cover_of_pathConnected {ι : Type*} [Finite ι]
    (a : ι → C(I, X)) (hcover : ∀ x : X, ∃ i, x ∈ range (a i)) :
    ∃ f : C(I, X), Function.Surjective f := by
  have : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let b : Fin (Fintype.card ι) → C(I, X) := fun k => a (e.symm k)
  have hcover_b : ∀ x : X, ∃ k, x ∈ range (b k) := by
    intro x
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨e i, by simpa [b] using hi⟩
  exact exists_surjective_of_finite_path_cover_fin (Fintype.card ι) b hcover_b

/-- **A path-connected space covered by finitely many paths admits a surjective loop.** -/
theorem exists_surjective_loop_of_finite_path_cover_of_pathConnected {ι : Type*} [Finite ι]
    (a : ι → C(I, X)) (hcover : ∀ x : X, ∃ i, x ∈ range (a i)) :
    ∃ γ : C(I, X), Function.Surjective γ ∧ γ 0 = γ 1 := by
  obtain ⟨f, hf⟩ := exists_surjective_of_finite_path_cover_of_pathConnected a hcover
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
private theorem pathConnectedSpace_of_isOpen_pathComponent [PreconnectedSpace X] [Nonempty X]
    (h : ∀ x : X, IsOpen (pathComponent x)) : PathConnectedSpace X :=
  ⟨‹Nonempty X›, PreconnectedSpace.induction₂ Joined
    (fun x => (h x).mem_nhds (mem_pathComponent_self x)) inferInstance⟩

end PreconnectedPathComponent

section HausdorffPreconnectedCover

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A nonempty Hausdorff preconnected space covered by the ranges of finitely many paths is
path-connected. -/
private theorem pathConnectedSpace_of_finite_path_cover [PreconnectedSpace X] [Nonempty X]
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
      Joined (a i 0) (a j 0) := by
    intro i j h
    refine Relation.TransGen.trans_induction_on
      (motive := fun {p q} _ => Joined (a p 0) (a q 0)) h ?_ ?_
    · intro p q hpq
      exact hstep p q hpq
    · intro p q r _ _ ihpq ihqr
      exact ihpq.trans ihqr
  -- Hence every path component is the whole space, in particular open.
  have hcomponent : ∀ x : X, pathComponent x = univ := by
    intro x
    ext y
    simp only [mem_univ, iff_true]
    obtain ⟨i, hi⟩ := hcover x
    obtain ⟨j, hj⟩ := hcover y
    obtain ⟨s, rfl⟩ := hi
    obtain ⟨t, rfl⟩ := hj
    have hbase := hchain i j (htrans i j ⟨a i 0, mem_range_self _⟩
      ⟨a j 0, mem_range_self _⟩)
    exact (hjoin i 0 s).symm.trans (hbase.trans (hjoin j 0 t))
  exact pathConnectedSpace_of_isOpen_pathComponent fun x => by
    rw [hcomponent x]
    exact isOpen_univ

/-- **Merging a finite path cover.** If a nonempty Hausdorff preconnected space is covered by the
ranges of finitely many paths, then it is the range of a single path. -/
theorem exists_surjective_of_finite_path_cover {ι : Type*} [Finite ι]
    [Nonempty X] [PreconnectedSpace X] (a : ι → C(I, X))
    (hcover : ∀ x : X, ∃ i, x ∈ range (a i)) :
    ∃ f : C(I, X), Function.Surjective f := by
  have : PathConnectedSpace X := pathConnectedSpace_of_finite_path_cover a hcover
  exact exists_surjective_of_finite_path_cover_of_pathConnected a hcover

/-- **A nonempty Hausdorff preconnected space covered by finitely many paths admits a surjective
loop.** -/
theorem exists_surjective_loop_of_finite_path_cover {ι : Type*} [Finite ι]
    [Nonempty X] [PreconnectedSpace X] (a : ι → C(I, X))
    (hcover : ∀ x : X, ∃ i, x ∈ range (a i)) :
    ∃ γ : C(I, X), Function.Surjective γ ∧ γ 0 = γ 1 := by
  have : PathConnectedSpace X := pathConnectedSpace_of_finite_path_cover a hcover
  exact exists_surjective_loop_of_finite_path_cover_of_pathConnected a hcover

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
  have hUcomp : U ⊆ pathComponent x := by
    intro z hz
    have hyz : z ∈ pathComponent y := by
      obtain ⟨s, rfl⟩ := hUf hyU
      obtain ⟨t, rfl⟩ := hUf hz
      exact (PathConnectedSpace.joined s t).map f.continuous
    exact hy.trans hyz
  exact Filter.mem_of_superset (hUopen.mem_nhds hyU) hUcomp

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
  exact exists_surjective_loop_of_finite_path_cover_of_pathConnected b hcover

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
  have hginj : InjOn g W := by
    intro x hx y hy hxy
    have h : (W.domRestrict g) ⟨x, hx⟩ = (W.domRestrict g) ⟨y, hy⟩ := hxy
    simpa using hg.isEmbedding.injective h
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
  obtain ⟨t, ht⟩ := exists_apply_eq_of_le_of_le hgcont hginj hγW hyW hyIoo.1.le hyIoo.2.le
  exact ⟨t, ht⟩

/-- **An open subset of a space modelled on a space admitting an open embedding into `ℝ` is
locally path-covered.** Every point of `C` has a neighbourhood open in `C` and contained in the
range of a path in `C`. -/
theorem _root_.IsOpen.locallyPathCovered {H : Type*} [TopologicalSpace H] [ChartedSpace H X]
    {C : Set X} (hC : IsOpen C) {φ : H → ℝ} (hφ : IsOpenEmbedding φ) :
    LocallyPathCovered C :=
  hφ.locallyPathCovered_of_chartedSpace (X := (⟨C, hC⟩ : TopologicalSpace.Opens X))

/-- **A space modelled on `Fin 1 → ℝ` is locally path-covered.** -/
theorem locallyPathCovered_of_chartedSpace_finOne [ChartedSpace (Fin 1 → ℝ) X] :
    LocallyPathCovered X :=
  (Homeomorph.funUnique (Fin 1) ℝ).isOpenEmbedding.locallyPathCovered_of_chartedSpace

end LocallyPathCovered

end TauCeti
