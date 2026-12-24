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
import Mathlib.Topology.Subpath
import TauCeti.Topology.Path.RealCoordinate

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
compact, preconnected, Hausdorff, nonempty spaces of this kind — for example a one-dimensional
regular level (`TauCeti.regularLevelChartedSpace`), or the boundary of a regular sublevel of a
surface, whenever it is compact, connected, Hausdorff and nonempty.

## Main results

* `TauCeti.exists_surjective_of_finite_path_cover`: a nonempty Hausdorff preconnected space
  covered by finitely many paths is the image of a single path.
* `TauCeti.exists_surjective_loop_of_finite_path_cover`: the same statement with a loop.
* `TauCeti.exists_surjective_of_finite_path_cover_of_pathConnected`: the finite path-cover
  statement for path-connected spaces, with no separation assumption.
* `TauCeti.exists_surjective_loop_of_finite_path_cover_of_pathConnected`: the same statement with
  a loop.
* `TauCeti.LocallyPathCovered`: a space where every point has an open neighbourhood contained in
  the range of a path.
* `TauCeti.LocallyPathCovered.of_homeomorph`: local path coverage transfers along a homeomorphism.
* `TauCeti.LocallyPathCovered.pathConnectedSpace`: a preconnected nonempty locally path-covered
  space is path-connected.
* `TauCeti.LocallyPathCovered.exists_surjective_loop`: a compact preconnected nonempty locally
  path-covered space admits a surjective loop.
* `TauCeti.locallyPathCovered_of_chartedSpace` and
  `TauCeti.locallyPathCovered_of_chartedSpace_finOne`: a space modelled on a space admitting an
  open embedding into `ℝ`, in particular on `Fin 1 → ℝ`, is locally path-covered.
* `IsOpen.locallyPathCovered`: an open subset of a space modelled on a space admitting an open
  embedding into `ℝ` is locally path-covered.

## Auxiliary results

* `TauCeti.exists_inter_nonempty_of_isClosed_cover`: in a preconnected space covered by finitely
  many closed sets, a nonempty proper member meets another member.
* `Topology.IsEmbedding.exists_path_eq_of_lt_of_lt`: a path in a set that goes from below to
  above a point in an embedding real coordinate passes through it.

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

namespace Path

/-- **Two paths whose ranges meet combine into one path covering their union.** -/
private theorem exists_range_eq_union_of_inter_nonempty {X : Type*} [TopologicalSpace X]
    {x y x' y' : X} (p : Path x y) (q : Path x' y')
    (h : (range p ∩ range q).Nonempty) :
    ∃ m : Path x y', range m = range p ∪ range q := by
  obtain ⟨z, hzp, hzq⟩ := h
  obtain ⟨s, hs⟩ := hzp
  obtain ⟨t, ht⟩ := hzq
  have hst : p s = q t := hs.trans ht.symm
  let p' : Path x (p s) := p.trans ((p.subpath 1 s).cast p.target.symm rfl)
  let q' : Path (q t) y' := ((q.subpath t 0).cast rfl q.source.symm).trans q
  refine ⟨(p'.cast rfl hst.symm).trans q', ?_⟩
  have hp' : range p' = range p := by
    simp only [p', Path.trans_range, Path.cast_coe, Path.range_subpath]
    exact union_eq_left.mpr (image_subset_range p _)
  have hq' : range q' = range q := by
    simp only [q', Path.trans_range, Path.cast_coe, Path.range_subpath]
    exact union_eq_right.mpr (image_subset_range q _)
  rw [Path.trans_range, Path.cast_coe, hp', hq']

end Path

namespace Topology

/-- If `g` restricts to an embedding of `W` into `ℝ` and a path `γ` in `W` starts below `y`
and ends above `y` in the coordinate `g`, then `y` lies in the range of `γ`. -/
theorem IsEmbedding.exists_path_eq_of_lt_of_lt {X : Type*} [TopologicalSpace X] {W : Set X}
    {g : X → ℝ} (hg : IsEmbedding (W.domRestrict g)) {γ : C(I, X)} (hγW : ∀ t, γ t ∈ W)
    {y : X} (hyW : y ∈ W) (h0 : g (γ 0) < g y) (h1 : g y < g (γ 1)) :
    ∃ t : I, γ t = y := by
  have hG : Continuous fun t : I => g (γ t) :=
    (continuousOn_iff_continuous_domRestrict.2 hg.continuous).comp_continuous γ.continuous hγW
  have hIVT : g y ∈ range (fun t : I => g (γ t)) := by
    apply intermediate_value_univ (0 : I) (1 : I) hG
    exact Ioo_subset_Icc_self ⟨h0, h1⟩
  obtain ⟨t, ht⟩ := hIVT
  exact ⟨t, injOn_iff_injective.2 hg.injective (hγW t) hyW ht⟩

end Topology

namespace TauCeti

section FiniteClosedCover

variable {X : Type*} [TopologicalSpace X]

/-- In a preconnected space covered by finitely many closed sets, a nonempty proper member meets
another member. -/
theorem exists_inter_nonempty_of_isClosed_cover [PreconnectedSpace X] {ι : Type*} [Finite ι]
    (F : ι → Set X) (hclosed : ∀ i, IsClosed (F i)) (hcover : ∀ x : X, ∃ i, x ∈ F i)
    {i : ι} (hne : (F i).Nonempty) (hproper : F i ≠ univ) :
    ∃ j ≠ i, (F i ∩ F j).Nonempty := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hcover_i : (univ : Set X) ⊆ F i ∪ ⋃ j ∈ Finset.univ.erase i, F j := by
    intro x _
    obtain ⟨j, hj⟩ := hcover x
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hj⟩)
  have hnot : ∃ x, x ∉ F i := by
    by_contra h
    exact hproper (Set.eq_univ_of_forall fun x => by
      by_contra hx
      exact h ⟨x, hx⟩)
  obtain ⟨x, hx⟩ := hnot
  obtain ⟨j, hj⟩ := hcover x
  have hji : j ≠ i := fun h => hx (h ▸ hj)
  have hright : (univ ∩ ⋃ j ∈ Finset.univ.erase i, F j).Nonempty :=
    ⟨x, mem_univ x, mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hj⟩⟩
  have hleft : (univ ∩ F i).Nonempty := by simpa using hne
  have h := (isPreconnected_closed_iff.1 isPreconnected_univ) (F i)
    (⋃ j ∈ Finset.univ.erase i, F j) (hclosed i)
    (isClosed_biUnion_finset fun j _ => hclosed j) hcover_i hleft hright
  obtain ⟨z, -, hzFi, hzU⟩ := h
  obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hzU
  exact ⟨j, (Finset.mem_erase.mp hj).1, z, hzFi, hzj⟩

end FiniteClosedCover

section PathRanges

variable {X : Type*} [TopologicalSpace X]

/-- A path in `Y` joins every two points of its range. -/
private theorem joined_of_mem_range {Y : Type*} [TopologicalSpace Y] (f : C(I, Y)) {s t : I} :
    Joined (f s) (f t) :=
  ⟨(show Path (f 0) (f 1) from ⟨f, rfl, rfl⟩).subpath s t⟩

end PathRanges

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
  have hP_range : range P = range (a 0) := by rw [Path.coe_mk']
  have hQ_range : range Q = range (a 1) := by rw [Path.coe_mk']
  have hP'Q : (range P' ∩ range Q).Nonempty := by
    refine ⟨a 1 0, ?_, ?_⟩
    · rw [Path.trans_range]
      exact Or.inr (Path.target_mem_range R)
    · exact Path.source_mem_range Q
  obtain ⟨m, hm⟩ := P'.exists_range_eq_union_of_inter_nonempty Q hP'Q
  have hm_range : range (m.toContinuousMap) = range P' ∪ range Q := hm
  have hm_sub : range (a 0) ∪ range (a 1) ⊆ range (m.toContinuousMap) := by
    intro x hx
    rw [hm_range]
    rcases hx with hx0 | hx1
    · refine Or.inl ?_
      rw [Path.trans_range]
      exact Or.inl (by rwa [hP_range])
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

section HausdorffPreconnectedCover

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- In a Hausdorff space covered by finitely many paths, the path component of a point on one of
the paths is a finite union of compact path ranges, hence closed. -/
private theorem isClosed_pathComponent_of_finite_cover {ι : Type*} [Finite ι]
    (a : ι → C(I, X)) (hcover : ∀ x : X, ∃ i, x ∈ range (a i)) (i : ι) :
    IsClosed (pathComponent (a i 0)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hrange_sub : ∀ j, range (a j) ⊆ pathComponent (a j 0) := by
    intro j x hx
    obtain ⟨t, rfl⟩ := hx
    exact joined_of_mem_range (a j)
  have hCeq : pathComponent (a i 0) =
      ⋃ j ∈ Finset.univ.filter (fun j => Joined (a i 0) (a j 0)), range (a j) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := hcover x
      refine mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, hj⟩
      exact hx.trans (hrange_sub j hj).symm
    · intro hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
      exact (Finset.mem_filter.mp hj).2.trans (hrange_sub j hxj)
  rw [hCeq]
  exact isClosed_biUnion_finset fun j _ => (isCompact_range (a j).continuous).isClosed

/-- In a Hausdorff preconnected space covered by finitely many paths, the finitely many path
components meeting the cover are closed, so preconnectedness leaves only one. -/
private theorem pathConnectedSpace_of_finite_path_cover [PreconnectedSpace X] [Nonempty X]
    {ι : Type*} [Finite ι] (a : ι → C(I, X))
    (hcover : ∀ x : X, ∃ i, x ∈ range (a i)) : PathConnectedSpace X := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let C : ι → Set X := fun i => pathComponent (a i 0)
  have hC_closed : ∀ i, IsClosed (C i) := isClosed_pathComponent_of_finite_cover a hcover
  have hC_cover : ∀ x : X, ∃ i, x ∈ C i := by
    intro x
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨i, by
      obtain ⟨t, rfl⟩ := hi
      exact joined_of_mem_range (a i)⟩
  let S : Finset (Set X) := Finset.univ.image C
  have hS_mem : ∀ i : ι, C i ∈ S := fun i =>
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨i₀, -⟩ := hC_cover x₀
  have hclosedS : ∀ s : ↥S, IsClosed (s : Set X) := by
    intro s
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp s.property
    simpa [← hi] using hC_closed i
  have hcoverS : ∀ x : X, ∃ s : ↥S, x ∈ (s : Set X) := by
    intro x
    obtain ⟨i, hi⟩ := hC_cover x
    exact ⟨⟨C i, hS_mem i⟩, hi⟩
  by_cases hCuniv : C i₀ = univ
  · refine ⟨‹Nonempty X›, fun x y => ?_⟩
    have hx : x ∈ C i₀ := by rw [hCuniv]; exact mem_univ x
    have hy : y ∈ C i₀ := by rw [hCuniv]; exact mem_univ y
    exact hx.symm.trans hy
  · exfalso
    let iS : ↥S := ⟨C i₀, hS_mem i₀⟩
    have hne : (iS : Set X).Nonempty := pathComponent.nonempty (a i₀ 0)
    obtain ⟨jS, hjS, z, hz1, hz2⟩ :=
      exists_inter_nonempty_of_isClosed_cover (fun s : ↥S => (s : Set X)) hclosedS hcoverS
        hne hCuniv
    obtain ⟨i', -, hi'⟩ := Finset.mem_image.mp jS.property
    have hz2' : z ∈ C i' := by rw [← hi'] at hz2; exact hz2
    have hcomp : C i₀ = C i' := by
      apply pathComponent_congr
      exact (hz1.trans hz2'.symm).symm
    exact hjS (Subtype.ext (show jS.val = iS.val from (hcomp.trans hi').symm))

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

/-- A space is locally covered by paths if every point has an open neighbourhood contained in the
range of a path. This is the local hypothesis under which compactness produces a finite path
cover. -/
def LocallyPathCovered (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ f : C(I, X), U ⊆ range f

/-- Local path coverage transfers along a homeomorphism. -/
theorem LocallyPathCovered.of_homeomorph {Y : Type*} [TopologicalSpace Y]
    (hX : LocallyPathCovered X) (e : X ≃ₜ Y) : LocallyPathCovered Y := by
  intro y
  obtain ⟨U, hUopen, hxU, f, hUf⟩ := hX (e.symm y)
  refine ⟨e '' U, e.isOpenMap U hUopen, ⟨e.symm y, hxU, e.apply_symm_apply y⟩,
    e.toContinuousMap.comp f, ?_⟩
  rintro z ⟨u, huU, rfl⟩
  obtain ⟨t, ht⟩ := hUf huU
  exact ⟨t, by simp [ht]⟩

/-- A preconnected nonempty locally path-covered space is path-connected: each path component is
a union of path ranges, hence open, and preconnectedness leaves only one component. -/
theorem LocallyPathCovered.pathConnectedSpace [PreconnectedSpace X] [Nonempty X]
    (hX : LocallyPathCovered X) : PathConnectedSpace X := by
  have hopen : ∀ x : X, IsOpen (pathComponent x) := by
    intro x
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨U, hUopen, hyU, f, hUf⟩ := hX y
    have hUcomp : U ⊆ pathComponent x := by
      intro z hz
      have hyz : z ∈ pathComponent y := by
        obtain ⟨s, rfl⟩ := hUf hyU
        obtain ⟨t, rfl⟩ := hUf hz
        exact joined_of_mem_range f
      exact hy.trans hyz
    exact Filter.mem_of_superset (hUopen.mem_nhds hyU) hUcomp
  have hclosed : ∀ x : X, IsClosed (pathComponent x) := by
    intro x
    rw [← isOpen_compl_iff]
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hsub : pathComponent y ⊆ (pathComponent x)ᶜ := by
      intro z hz hzx
      exact hy (hzx.trans hz.symm)
    exact Filter.mem_of_superset ((hopen y).mem_nhds (mem_pathComponent_self y)) hsub
  refine ⟨‹Nonempty X›, fun x y => ?_⟩
  have hx : pathComponent x = univ :=
    IsClopen.eq_univ ⟨hclosed x, hopen x⟩ (pathComponent.nonempty x)
  have hy : y ∈ pathComponent x := by rw [hx]; exact mem_univ y
  exact hy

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
theorem locallyPathCovered_of_chartedSpace {H : Type*} [TopologicalSpace H] [ChartedSpace H X]
    {φ : H → ℝ} (hφ : IsOpenEmbedding φ) : LocallyPathCovered X := by
  intro x
  let e : OpenPartialHomeomorph X H := chartAt H x
  let W : Set X := e.source
  let g : X → ℝ := fun y => φ (e y)
  have hxW : x ∈ W := mem_chart_source H x
  have hg : IsOpenEmbedding (W.domRestrict g) := hφ.comp e.isOpenEmbedding_restrict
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
  obtain ⟨t, ht⟩ := hg.isEmbedding.exists_path_eq_of_lt_of_lt hγW hyW hyIoo.1 hyIoo.2
  exact ⟨t, ht⟩

/-- **An open subset of a space modelled on a space admitting an open embedding into `ℝ` is
locally path-covered.** Every point of `C` has a neighbourhood open in `C` and contained in the
range of a path in `C`. -/
theorem _root_.IsOpen.locallyPathCovered {H : Type*} [TopologicalSpace H] [ChartedSpace H X]
    {C : Set X} (hC : IsOpen C) {φ : H → ℝ} (hφ : IsOpenEmbedding φ) :
    LocallyPathCovered C :=
  locallyPathCovered_of_chartedSpace (X := (⟨C, hC⟩ : TopologicalSpace.Opens X)) hφ

/-- **A space modelled on `Fin 1 → ℝ` is locally path-covered.** -/
theorem locallyPathCovered_of_chartedSpace_finOne [ChartedSpace (Fin 1 → ℝ) X] :
    LocallyPathCovered X :=
  locallyPathCovered_of_chartedSpace (Homeomorph.funUnique (Fin 1) ℝ).isOpenEmbedding

end LocallyPathCovered

end TauCeti
