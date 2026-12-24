/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Path
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Subpath
import TauCeti.Topology.Path.RealCoordinate

/-!
# Surjective loops from finite path covers

A compact preconnected space covered by finitely many paths is the image of a single path, and
hence of a single loop: this is the topological input needed to parametrize the boundary of a
noncompact surface by a loop (`TauCeti.BoundaryParametrization`) before cutting it open along a
proper ray. The file proves this for an arbitrary finite path cover, records the local path-cover
property `TauCeti.LocallyPathCovered`, and instantiates it for compact connected spaces modelled
on `Fin 1 → ℝ`, the model of a one-dimensional regular level (`TauCeti.regularLevelChartedSpace`)
and of the boundary of a regular sublevel of a surface.

The proof of the finite-cover step is an induction on the number of paths: if the ranges of two
paths meet, they can be merged into one path covering their union; if no two ranges meet, a range
is a nonempty proper clopen set of the preconnected space.

## Main results

* `Path.exists_range_eq_union_of_inter_nonempty`: two paths whose ranges meet are combined into
  one path covering the union of their ranges.
* `TauCeti.exists_surjective_of_finite_path_cover`: a compact preconnected space covered by
  finitely many paths is the image of a single path.
* `TauCeti.exists_surjective_loop_of_finite_path_cover`: the same statement with a loop.
* `TauCeti.LocallyPathCovered`: a space where every point has an open neighbourhood contained in
  the range of a path.
* `TauCeti.exists_surjective_loop_of_compact_connected`: a compact preconnected locally
  path-covered space admits a surjective loop.
* `TauCeti.locallyPathCovered_of_isOpen`: an open subset of a space modelled on `Fin 1 → ℝ` is
  locally path-covered.
-/

public section

open Set Topology
open scoped unitInterval

namespace Path

/-- **Two paths whose ranges meet combine into one path covering their union.** -/
theorem exists_range_eq_union_of_inter_nonempty {X : Type*} [TopologicalSpace X] {x y x' y' : X}
    (p : Path x y) (q : Path x' y') (h : (range p ∩ range q).Nonempty) :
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

namespace TauCeti

section FiniteCover

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **Merging a finite path cover.** If a nonempty preconnected space is covered by the ranges of
finitely many paths, then it is the range of a single path. -/
private theorem exists_surjective_of_finite_path_cover_fin (n : ℕ) :
    ∀ [Nonempty X] (a : Fin n → C(I, X)), IsPreconnected (univ : Set X) →
      (∀ x : X, ∃ i, x ∈ range (a i)) → ∃ f : C(I, X), Function.Surjective f := by
  induction n with
  | zero =>
      intro _ a _ hcover
      obtain ⟨x⟩ := ‹Nonempty X›
      obtain ⟨i, _⟩ := hcover x
      exact i.elim0
  | succ n ih =>
      intro _ a hpre hcover
      by_cases hone : ∃ i, range (a i) = univ
      · obtain ⟨i, hi⟩ := hone
        refine ⟨a i, fun x => ?_⟩
        have hx : x ∈ range (a i) := hi ▸ mem_univ x
        exact hx
      · -- Two ranges must meet: otherwise the first range is a nonempty proper clopen set.
        obtain ⟨j, hj0, hjinter⟩ :
            ∃ j, j ≠ 0 ∧ (range (a 0) ∩ range (a j)).Nonempty := by
          by_contra hno
          have hAclosed : IsClosed (range (a 0)) :=
            (isCompact_range (a 0).continuous).isClosed
          have hcover_compl : (range (a 0))ᶜ = ⋃ j ∈ Finset.univ.erase 0, range (a j) := by
            ext x
            constructor
            · intro hx
              obtain ⟨i, hi⟩ := hcover x
              have hi0 : i ≠ 0 := fun h => hx (h ▸ hi)
              exact mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩, hi⟩
            · intro hx
              obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp hx
              have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
              intro hx0
              exact hno ⟨i, hi0, x, hx0, hix⟩
          have hAcomp_closed : IsClosed (range (a 0))ᶜ := by
            rw [hcover_compl]
            exact isClosed_biUnion_finset fun i _ =>
              (isCompact_range (a i).continuous).isClosed
          have hAopen : IsOpen (range (a 0)) := by
            simpa using hAcomp_closed.isOpen_compl
          have : PreconnectedSpace X := ⟨hpre⟩
          exact hone ⟨0, IsClopen.eq_univ ⟨hAclosed, hAopen⟩ (range_nonempty (a 0))⟩
        -- Merge the paths `a 0` and `a j`.
        let P : Path (a 0 0) (a 0 1) := ⟨a 0, rfl, rfl⟩
        let Q : Path (a j 0) (a j 1) := ⟨a j, rfl, rfl⟩
        have hPQ : (range P ∩ range Q).Nonempty := by
          obtain ⟨z, hzP, hzQ⟩ := hjinter
          exact ⟨z, hzP, hzQ⟩
        obtain ⟨m, hm⟩ := P.exists_range_eq_union_of_inter_nonempty Q hPQ
        have hm_range : range (m.toContinuousMap) = range (a 0) ∪ range (a j) := by
          simpa [P, Q] using hm
        let b : Fin n → C(I, X) := fun k =>
          if k.succ = j then m.toContinuousMap else a k.succ
        have hcover_b : ∀ x : X, ∃ k : Fin n, x ∈ range (b k) := by
          intro x
          obtain ⟨i, hi⟩ := hcover x
          by_cases hi0 : i = 0
          · have hxm : x ∈ range (m.toContinuousMap) := by
              rw [hm_range]
              exact Or.inl (by rw [hi0] at hi; exact hi)
            obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := j) (y := (0 : Fin (n + 1)))
              (by simpa using hj0)
            simp only [Fin.zero_succAbove] at hk
            refine ⟨k, ?_⟩
            have hb : b k = m.toContinuousMap := by simp [b, hk]
            rwa [hb]
          · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := i) (y := (0 : Fin (n + 1)))
              (by simpa using hi0)
            simp only [Fin.zero_succAbove] at hk
            refine ⟨k, ?_⟩
            by_cases hkj : k.succ = j
            · have hxm : x ∈ range (m.toContinuousMap) := by
                rw [hm_range]
                have hij : i = j := hk.symm.trans hkj
                exact Or.inr (by rw [hij] at hi; exact hi)
              have hb : b k = m.toContinuousMap := by simp [b, hkj]
              rwa [hb]
            · have hb : b k = a k.succ := by simp [b, hkj]
              rw [hb, hk]
              exact hi
        exact ih b hpre hcover_b

/-- **Merging a finite path cover.** If a nonempty preconnected space is covered by the ranges of
finitely many paths, then it is the range of a single path. -/
theorem exists_surjective_of_finite_path_cover {ι : Type*} [Finite ι]
    [Nonempty X] (a : ι → C(I, X)) (hcover : ∀ x : X, ∃ i, x ∈ range (a i))
    (hpre : IsPreconnected (univ : Set X)) :
    ∃ f : C(I, X), Function.Surjective f := by
  have : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let b : Fin (Fintype.card ι) → C(I, X) := fun k => a (e.symm k)
  have hcover_b : ∀ x : X, ∃ k, x ∈ range (b k) := by
    intro x
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨e i, by simpa [b] using hi⟩
  exact exists_surjective_of_finite_path_cover_fin (Fintype.card ι) b hpre hcover_b

/-- **A compact preconnected space covered by finitely many paths admits a surjective loop.** -/
theorem exists_surjective_loop_of_finite_path_cover {ι : Type*} [Finite ι]
    [Nonempty X] (a : ι → C(I, X)) (hcover : ∀ x : X, ∃ i, x ∈ range (a i))
    (hpre : IsPreconnected (univ : Set X)) :
    ∃ γ : C(I, X), Function.Surjective γ ∧ γ 0 = γ 1 := by
  obtain ⟨f, hf⟩ := exists_surjective_of_finite_path_cover a hcover hpre
  let P : Path (f 0) (f 1) := ⟨f, rfl, rfl⟩
  refine ⟨(P.trans P.symm).toContinuousMap, ?_, ?_⟩
  · rw [← Set.range_eq_univ, Path.coe_toContinuousMap, Path.trans_range, Path.symm_range]
    have hP : range P = range f := rfl
    rw [hP, Set.union_self, hf.range_eq]
  · exact (P.trans P.symm).source.trans (P.trans P.symm).target.symm

end FiniteCover

section LocallyPathCovered

variable {X : Type*} [TopologicalSpace X]

/-- A space is locally covered by paths if every point has an open neighbourhood contained in the
range of a path. This is the local hypothesis under which compactness produces a finite path
cover. -/
def LocallyPathCovered (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ f : C(I, X), U ⊆ range f

/-- **Compact preconnected locally path-covered spaces admit a surjective loop.** -/
theorem exists_surjective_loop_of_compact_connected [T2Space X] [CompactSpace X]
    [PreconnectedSpace X] [Nonempty X] (hX : LocallyPathCovered X) :
    ∃ γ : C(I, X), Function.Surjective γ ∧ γ 0 = γ 1 := by
  choose U hUopen hxU f hUf using hX
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hUopen
    (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  let b : S → C(I, X) := fun x => f x.val
  have hcover : ∀ y : X, ∃ x : S, y ∈ range (b x) := by
    intro y
    have hy : y ∈ ⋃ x ∈ S, U x := hS (mem_univ y)
    obtain ⟨x, hxS, hyU⟩ := mem_iUnion₂.mp hy
    exact ⟨⟨x, hxS⟩, hUf x hyU⟩
  exact exists_surjective_loop_of_finite_path_cover b hcover isPreconnected_univ

section FinOne

variable [ChartedSpace (Fin 1 → ℝ) X]

/-- **An open subset of a space modelled on `Fin 1 → ℝ` is locally path-covered.** Around a point
of the subset, a chart identifies a small coordinate interval with a path contained in the open
subset. -/
theorem locallyPathCovered_of_isOpen {C : Set X} (hC : IsOpen C) : LocallyPathCovered C := by
  intro x
  let e : OpenPartialHomeomorph X (Fin 1 → ℝ) := chartAt (Fin 1 → ℝ) x.val
  have hxsrc : (x : X) ∈ e.source := mem_chart_source (Fin 1 → ℝ) x.val
  have hxmem : x.val ∈ e.source ∩ C := ⟨hxsrc, x.property⟩
  have hopen : IsOpen (e '' (e.source ∩ C)) :=
    e.isOpen_image_of_subset_source (e.open_source.inter hC) inter_subset_left
  have hxopen : e x.val ∈ e '' (e.source ∩ C) := ⟨x.val, hxmem, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (e x.val) hxopen
  set δ := r / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; exact half_pos hr
  have hδr : δ < r := by rw [hδdef]; linarith
  -- Identify the model `Fin 1 → ℝ` isometrically with `ℝ`, so that the chart becomes a real
  -- coordinate `g` on `W := e.source ∩ C`; `exists_path_apply_eq` then gives a path along which
  -- `g` runs linearly across `[c - δ, c + δ]`.
  let Φ : (Fin 1 → ℝ) ≃ᵢ ℝ := IsometryEquiv.funUnique (Fin 1) ℝ
  let W : Set X := e.source ∩ C
  let g : X → ℝ := fun y => Φ (e y)
  let c : ℝ := Φ (e x.val)
  have hclosed : Metric.closedBall (e x.val) δ ⊆ e '' W := fun y hy => by
    apply hball
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hy) hδr
  have hIcc : Icc (c - δ) (c + δ) ⊆ g '' W := by
    intro z hz
    have hzcb : z ∈ Metric.closedBall c δ := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [hz.1, hz.2]
    have hsymm : Φ.symm z ∈ Metric.closedBall (e x.val) δ := by
      rw [Metric.mem_closedBall]
      have hdist : dist (Φ.symm z) (e x.val) = dist z c := by
        rw [← Φ.dist_eq (Φ.symm z) (e x.val), Φ.apply_symm_apply]
      rw [hdist]
      exact Metric.mem_closedBall.mp hzcb
    obtain ⟨y, hyW, hye⟩ := hclosed hsymm
    refine ⟨y, hyW, ?_⟩
    change Φ (e y) = z
    rw [hye, Φ.apply_symm_apply]
  have hg : IsEmbedding (W.domRestrict g) :=
    Φ.toHomeomorph.isOpenEmbedding.isEmbedding.comp
      (e.isOpenEmbedding_restrict.isEmbedding.comp
        (IsEmbedding.inclusion (inter_subset_left : W ⊆ e.source)))
  obtain ⟨γ, hγW, hγg⟩ := hg.exists_path_apply_eq (a := c - δ) (b := c + δ)
    (by linarith) hIcc
  let p : C(I, C) :=
    ⟨Set.codRestrict γ C fun t => (hγW t).2, γ.continuous.codRestrict fun t => (hγW t).2⟩
  let U : Set C := {y : C | (y : X) ∈ e.source ∧ Φ (e y.val) ∈ Metric.ball c δ}
  have hUopen : IsOpen U := by
    have hpre : U = Subtype.val ⁻¹' (e.source ∩ e ⁻¹' (Φ ⁻¹' Metric.ball c δ)) := by
      ext y
      simp only [U, mem_ofPred_eq, mem_preimage, mem_inter_iff]
    rw [hpre]
    exact (e.isOpen_inter_preimage (Metric.isOpen_ball.preimage Φ.continuous)).preimage
      continuous_subtypeVal
  refine ⟨U, hUopen, ?_, p, ?_⟩
  · refine ⟨hxsrc, ?_⟩
    exact Metric.mem_ball_self (x := c) hδ
  intro y hy
  obtain ⟨hysrc, hyball⟩ := hy
  have hyW : y.val ∈ W := ⟨hysrc, y.property⟩
  have hs : Φ (e y.val) ∈ Icc (c - δ) (c + δ) := by
    have hcb := Metric.ball_subset_closedBall hyball
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hcb
    constructor <;> linarith [hcb.1, hcb.2]
  let s : ℝ := Φ (e y.val)
  have h2δ : 0 < 2 * δ := by linarith
  let t : I :=
    ⟨(s - (c - δ)) / (2 * δ), by
      constructor
      · exact div_nonneg (by linarith [hs.1]) h2δ.le
      · rw [div_le_iff₀ h2δ]
        linarith [hs.2]⟩
  refine ⟨t, ?_⟩
  apply Subtype.ext
  change γ t = y.val
  have hgy : g (γ t) = g y.val := by
    rw [hγg t]
    change (c - δ) + (t : ℝ) * ((c + δ) - (c - δ)) = s
    have ht : (t : ℝ) = (s - (c - δ)) / (2 * δ) := rfl
    rw [ht, show (c + δ) - (c - δ) = 2 * δ by ring, div_mul_cancel₀ _ h2δ.ne']
    ring
  have hEq : (⟨γ t, hγW t⟩ : W) = ⟨y.val, hyW⟩ :=
    hg.injective (show W.domRestrict g ⟨γ t, hγW t⟩ = W.domRestrict g ⟨y.val, hyW⟩ from hgy)
  exact congrArg Subtype.val hEq

end FinOne

end LocallyPathCovered

end TauCeti
