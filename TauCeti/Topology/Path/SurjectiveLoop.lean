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
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Topology.Path.RealCoordinate
import TauCeti.Topology.UnitInterval.PathConnected

/-!
# Surjective loops from finite path covers

A nonempty Hausdorff preconnected space covered by finitely many paths is the image of a single
path, and hence of a single loop. The finite path-cover and loop results are general topological
input for parametrizing a compact connected 1-manifold by a loop. The file proves the finite
path-cover statement (and its path-connected version, with no separation assumption), records the
local path-cover property `TauCeti.LocallyPathCovered`, and shows that spaces modelled on
`Fin 1 → ℝ`, and open subsets of spaces modelled on a space admitting an open embedding into `ℝ`,
are locally path-covered. The `IsOpenEmbedding` version also covers spaces modelled on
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
* `Topology.IsOpenEmbedding.locallyPathCovered_of_chartedSpace` and
  `TauCeti.locallyPathCovered_of_chartedSpace_fin_one`: a space modelled on a space admitting an
  open embedding into `ℝ`, in particular on `Fin 1 → ℝ`, is locally path-covered.
* `IsOpen.locallyPathCovered_of_chartedSpace`: an open subset of a space modelled on a space
  admitting an open embedding into `ℝ` is locally path-covered.

## References

* C. Anghel and R. Stan, *Uniformization of Riemann surfaces revisited*, arXiv:2008.12189v2,
  §6 (Theorem 12): application context (surface exhaustion); the finite path-cover, local
  path-cover and charted-space results proved here are general topology.
-/

public section

open Set Topology
open scoped unitInterval

namespace TauCeti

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

section HausdorffPreconnectedCover

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A nonempty Hausdorff preconnected space covered by the ranges of finitely many paths is
path-connected. -/
theorem pathConnectedSpace_of_finite_path_cover [PreconnectedSpace X] [Nonempty X]
    {ι : Type*} [Finite ι] (a : ι → C(I, X))
    (hcover : ∀ x : X, ∃ i, x ∈ range (a i)) : PathConnectedSpace X := by
  -- The map `(i, t) ↦ a i t` from the compact, locally path-connected disjoint union
  -- `Σ _ : ι, I` is continuous and surjective, hence a quotient map, as `X` is Hausdorff.
  -- Therefore `X` is locally path-connected, and a connected locally path-connected space is
  -- path-connected.
  have hF : Continuous (fun p : (Σ _ : ι, I) => a p.1 p.2) :=
    continuous_sigma fun i => (a i).continuous
  have hs : Function.Surjective (fun p : (Σ _ : ι, I) => a p.1 p.2) := fun x => by
    obtain ⟨i, hi⟩ := hcover x
    obtain ⟨t, ht⟩ := hi
    exact ⟨⟨i, t⟩, ht⟩
  have : LocallyPathConnectedSpace X :=
    (IsQuotientMap.of_surjective_continuous hs hF).locallyPathConnectedSpace
  have : ConnectedSpace X :=
    { toPreconnectedSpace := inferInstance, toNonempty := ‹Nonempty X› }
  exact PathConnectedSpace.of_locallyPathConnectedSpace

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
    (hX : LocallyPathCovered X) : PathConnectedSpace X :=
  ⟨‹Nonempty X›, fun x y => PreconnectedSpace.induction₂' Joined (fun x => by
    -- Every point has a neighbourhood inside the range of a path, which is path-connected.
    obtain ⟨U, hUopen, hxU, f, hUf⟩ := hX x
    filter_upwards [hUopen.mem_nhds hxU] with z hz
    have hxz : JoinedIn (range f) x z :=
      (isPathConnected_range f.continuous).joinedIn x (hUf hxU) z (hUf hz)
    have hzx : JoinedIn (range f) z x :=
      (isPathConnected_range f.continuous).joinedIn z (hUf hz) x (hUf hxU)
    exact ⟨⟨hxz.somePath⟩, ⟨hzx.somePath⟩⟩) inferInstance x y⟩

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
  have hginj : InjOn g W := injOn_iff_injective.2 hg.isEmbedding.injective
  -- Enlarge the point `g x` to a closed interval `[c, d]` inside the open image `g '' W`.
  have himg : IsOpen (g '' W) := range_domRestrict (s := W) g ▸ hg.isOpen_range
  have hIcc : uIcc (g x) (g x) ⊆ g '' W := by
    rw [uIcc_self]
    exact singleton_subset_iff.2 (mem_image_of_mem g hxW)
  obtain ⟨c₀, d₀, hgxIoo, hcdW₀⟩ := himg.exists_Ioo_subset_of_uIcc_subset hIcc
  rw [uIcc_self] at hgxIoo
  obtain ⟨c, d, hcd, hcd₀⟩ :=
    isCompact_singleton.exists_Icc_between (singleton_nonempty (g x)) hgxIoo
  have hcx : c < g x := (hcd (mem_singleton (g x))).1
  have hxd : g x < d := (hcd (mem_singleton (g x))).2
  obtain ⟨γ, hγW, hγg⟩ :=
    hg.isEmbedding.exists_path_apply_eq (le_of_lt (lt_trans hcx hxd)) (hcd₀.trans hcdW₀)
  let U : Set X := W ∩ g ⁻¹' Ioo c d
  have hUopen : IsOpen U :=
    e.isOpen_inter_preimage (isOpen_Ioo.preimage hφ.continuous)
  refine ⟨U, hUopen, ⟨hxW, hcx, hxd⟩, γ, ?_⟩
  rintro y ⟨hyW, hyIoo⟩
  obtain ⟨hgyc, hgyd⟩ := hyIoo
  have hcd_lt : c < d := lt_trans hcx hxd
  have hdc : d - c ≠ 0 := sub_ne_zero.2 (ne_of_gt hcd_lt)
  -- Read the parameter off the linear coordinate: `γ t = y` for `t = (g y - c) / (d - c)`.
  let t : I := ⟨(g y - c) / (d - c), by
    constructor
    · exact div_nonneg (sub_nonneg.2 hgyc.le) (sub_nonneg.2 hcd_lt.le)
    · rw [div_le_one (sub_pos.2 hcd_lt)]
      exact sub_le_sub_right hgyd.le c⟩
  refine ⟨t, hginj (hγW t) hyW ?_⟩
  rw [hγg t]
  have ht : (t : ℝ) = (g y - c) / (d - c) := rfl
  rw [ht, div_mul_cancel₀ (g y - c) hdc]
  ring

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
