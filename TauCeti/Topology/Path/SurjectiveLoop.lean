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
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Subpath
import TauCeti.Topology.Path.Basic
import TauCeti.Topology.Path.RealCoordinate

/-!
# Surjective loops from finite path covers

A nonempty Hausdorff preconnected space covered by finitely many paths is the image of a single
path, and hence of a single loop. This is the topological input that parametrizes the boundary of
a noncompact surface by a loop — the `gamma` field of `TauCeti.CutOpenData`
(`TauCeti/Topology/Retraction/CutOpen.lean`) — before cutting it open along a proper ray. The
file proves this finite path-cover statement, records the local path-cover property
`TauCeti.LocallyPathCovered`, and shows that spaces modelled on `Fin 1 → ℝ` (or on
`EuclideanSpace ℝ (Fin 1)`, via its coordinate homeomorphism to `ℝ`), and open subsets of spaces
modelled on any space homeomorphic to `ℝ`, are locally path-covered. In particular the loop
theorem applies to compact, preconnected, Hausdorff, nonempty spaces of this kind, such as a
one-dimensional regular level (`TauCeti.regularLevelChartedSpace`) and the boundary of a regular
sublevel of a surface.

## Main results

* `Path.exists_range_eq_union_of_inter_nonempty`: two paths whose ranges meet are combined into
  one path covering the union of their ranges.
* `TauCeti.exists_surjective_of_finite_path_cover`: a nonempty Hausdorff preconnected space
  covered by finitely many paths is the image of a single path.
* `TauCeti.exists_surjective_loop_of_finite_path_cover`: the same statement with a loop.
* `TauCeti.LocallyPathCovered` and `TauCeti.locallyPathCovered_iff`: a space where every point has
  an open neighbourhood contained in the range of a path.
* `TauCeti.LocallyPathCovered.of_homeomorph`: local path coverage transfers along a homeomorphism.
* `TauCeti.LocallyPathCovered.exists_surjective_loop`: a compact Hausdorff preconnected nonempty
  locally path-covered space admits a surjective loop.
* `TauCeti.locallyPathCovered_of_chartedSpace` and `TauCeti.locallyPathCovered_finOne`: a space
  modelled on a space homeomorphic to `ℝ`, in particular on `Fin 1 → ℝ`, is locally path-covered.
* `IsOpen.locallyPathCovered`: an open subset of a space modelled on a space homeomorphic to `ℝ`
  is locally path-covered.

## References

* C. Anghel and R. Stan, *Uniformization of Riemann surfaces revisited*,
  arXiv:2008.12189v2, §6 (Theorem 12). Their exhaustion proof cuts a noncompact surface along a
  proper ray and parametrizes the boundary of the cut-open surface by a loop; this file supplies
  that boundary-loop input. The finite-path-cover lemmas and the local path-cover criterion are
  general topology and are not taken from the paper.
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

section FiniteClosedCover

variable {X : Type*} [TopologicalSpace X]

/-- If a preconnected space is covered by finitely many closed sets, then a nonempty member that
is not everything meets another member. -/
private theorem exists_inter_nonempty_of_isClosed_cover {n : ℕ} (F : Fin (n + 1) → Set X)
    (hclosed : ∀ i, IsClosed (F i)) (hcover : ∀ x : X, ∃ i, x ∈ F i)
    (hpre : IsPreconnected (univ : Set X)) (h0 : (F 0).Nonempty) (h0ne : F 0 ≠ univ) :
    ∃ j ≠ 0, (F 0 ∩ F j).Nonempty := by
  by_contra hno
  have hcover_compl : (F 0)ᶜ = ⋃ j ∈ Finset.univ.erase 0, F j := by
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
  have hAcomp_closed : IsClosed (F 0)ᶜ := by
    rw [hcover_compl]
    exact isClosed_biUnion_finset fun i _ => hclosed i
  have hAopen : IsOpen (F 0) := by
    simpa using hAcomp_closed.isOpen_compl
  have : PreconnectedSpace X := ⟨hpre⟩
  exact h0ne (IsClopen.eq_univ ⟨hclosed 0, hAopen⟩ h0)

end FiniteClosedCover

section FiniteCover

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Merge two overlapping paths in a finite cover of a preconnected space of length `n + 1` and
reindex the remaining cover by `Fin n`. -/
private theorem exists_fin_path_cover_merge {n : ℕ} (a : Fin (n + 1) → C(I, X))
    (hpre : IsPreconnected (univ : Set X)) (hcover : ∀ x : X, ∃ i, x ∈ range (a i))
    (hone : ¬ ∃ i, range (a i) = univ) :
    ∃ b : Fin n → C(I, X), ∀ x : X, ∃ i, x ∈ range (b i) := by
  obtain ⟨j, hj0, hjinter⟩ :=
    exists_inter_nonempty_of_isClosed_cover (fun i => range (a i))
      (fun i => (isCompact_range (a i).continuous).isClosed) hcover hpre
      (range_nonempty (a 0)) (fun h => hone ⟨0, h⟩)
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj0
  -- Merge the paths `a 0` and `a k.succ`.
  let P : Path (a 0 0) (a 0 1) := ⟨a 0, rfl, rfl⟩
  let Q : Path (a k.succ 0) (a k.succ 1) := ⟨a k.succ, rfl, rfl⟩
  have hPQ : (range P ∩ range Q).Nonempty := by
    obtain ⟨z, hzP, hzQ⟩ := hjinter
    exact ⟨z, hzP, hzQ⟩
  obtain ⟨m, hm⟩ := P.exists_range_eq_union_of_inter_nonempty Q hPQ
  have hm_range : range (m.toContinuousMap) = range (a 0) ∪ range (a k.succ) := by
    simpa [P, Q] using hm
  let b : Fin n → C(I, X) := fun i =>
    if i = k then m.toContinuousMap else a i.succ
  have hcover_b : ∀ x : X, ∃ i : Fin n, x ∈ range (b i) := by
    intro x
    obtain ⟨i, hi⟩ := hcover x
    by_cases hi0 : i = 0
    · have hxm : x ∈ range (m.toContinuousMap) := by
        rw [hm_range]
        exact Or.inl (by rwa [hi0] at hi)
      refine ⟨k, ?_⟩
      have hb : b k = m.toContinuousMap := by simp [b]
      rwa [hb]
    · obtain ⟨k', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi0
      by_cases hkj : k' = k
      · have hxm : x ∈ range (m.toContinuousMap) := by
          rw [hm_range]
          exact Or.inr (by rwa [hkj] at hi)
        refine ⟨k', ?_⟩
        have hb : b k' = m.toContinuousMap := by simp [b, hkj]
        rwa [hb]
      · refine ⟨k', ?_⟩
        have hb : b k' = a k'.succ := by simp [b, hkj]
        rw [hb]
        exact hi
  exact ⟨b, hcover_b⟩

/-- **Merging a finite path cover.** If a nonempty Hausdorff preconnected space is covered by the
ranges of finitely many paths, then it is the range of a single path. -/
private theorem exists_surjective_of_finite_path_cover_fin (n : ℕ) :
    ∀ [Nonempty X] (a : Fin n → C(I, X)), IsPreconnected (univ : Set X) →
      (∀ x : X, ∃ i, x ∈ range (a i)) → ∃ f : C(I, X), Function.Surjective f := by
  -- Induct on the number of paths: merge two ranges that meet; if none meet, a nonempty range
  -- is a nonempty proper clopen set of the preconnected space.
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
      · obtain ⟨b, hcover_b⟩ := exists_fin_path_cover_merge a hpre hcover hone
        exact ih b hpre hcover_b

/-- **Merging a finite path cover.** If a nonempty Hausdorff preconnected space is covered by the
ranges of finitely many paths, then it is the range of a single path. -/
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

/-- **A nonempty Hausdorff preconnected space covered by finitely many paths admits a surjective
loop.** -/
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

/-- A space is locally path-covered exactly when every point has an open neighbourhood contained
in the range of a path. -/
theorem locallyPathCovered_iff :
    LocallyPathCovered X ↔ ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ f : C(I, X), U ⊆ range f :=
  Iff.rfl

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

/-- **A compact Hausdorff preconnected nonempty locally path-covered space admits a surjective
loop.** -/
theorem LocallyPathCovered.exists_surjective_loop [T2Space X] [CompactSpace X]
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

/-- If `g` restricts to an open embedding of `W` into `ℝ` and a path `γ` in `W` starts below `y`
and ends above `y` in the coordinate `g`, then `y` lies in the range of `γ`. -/
private theorem exists_eq_path_of_coord_lt {W : Set X} {g : X → ℝ}
    (hg : IsOpenEmbedding (W.domRestrict g)) {γ : C(I, X)} (hγW : ∀ t, γ t ∈ W) {y : X}
    (hyW : y ∈ W) (h0 : g (γ 0) < g y) (h1 : g y < g (γ 1)) :
    ∃ t : I, γ t = y := by
  have hG : Continuous fun t : I => g (γ t) := by
    have hγW' : Continuous fun t : I => (⟨γ t, hγW t⟩ : W) :=
      γ.continuous.subtype_mk hγW
    have hG' : Continuous fun t : I => (W.domRestrict g) ⟨γ t, hγW t⟩ :=
      hg.continuous.comp hγW'
    simpa only [Set.domRestrict_apply] using hG'
  have hIVT : g y ∈ range (fun t : I => g (γ t)) := by
    apply intermediate_value_univ (0 : I) (1 : I) hG
    exact Ioo_subset_Icc_self ⟨h0, h1⟩
  obtain ⟨t, ht⟩ := hIVT
  have hEq : (⟨γ t, hγW t⟩ : W) = ⟨y, hyW⟩ :=
    hg.injective (by simpa only [Set.domRestrict_apply] using ht)
  exact ⟨t, congrArg Subtype.val hEq⟩

/-- **An open subset of a space modelled on a space homeomorphic to `ℝ` is locally path-covered.**
Every point of `C` has a neighbourhood open in `C` and contained in the range of a path in `C`. -/
theorem _root_.IsOpen.locallyPathCovered {H : Type*} [TopologicalSpace H] [ChartedSpace H X]
    {C : Set X} (hC : IsOpen C) (φ : H ≃ₜ ℝ) : LocallyPathCovered C := by
  intro x
  let e : OpenPartialHomeomorph X H := chartAt H x.val
  have hxsrc : (x : X) ∈ e.source := mem_chart_source H x.val
  let W : Set X := e.source ∩ C
  let g : X → ℝ := fun y => φ (e y)
  have hxW : x.val ∈ W := ⟨hxsrc, x.property⟩
  have hincl : IsOpenEmbedding (inclusion (inter_subset_left : W ⊆ e.source)) :=
    IsOpenEmbedding.inclusion _ (by simpa [W] using hC.preimage_val (s := e.source))
  -- `g` is `φ ∘ e`, and both sides restrict to `W ⊆ e.source`.
  have hg_eq : W.domRestrict g =
      (φ : H → ℝ) ∘ (e.source.domRestrict e ∘ inclusion (inter_subset_left : W ⊆ e.source)) :=
    rfl
  have hg : IsOpenEmbedding (W.domRestrict g) := by
    rw [hg_eq]
    exact φ.isOpenEmbedding.comp (e.isOpenEmbedding_restrict.comp hincl)
  obtain ⟨γ, hγW, hγg⟩ := hg.exists_path_forall_lt_and_lt (K := {x.val})
    isCompact_singleton isPreconnected_singleton (singleton_nonempty x.val)
    (singleton_subset_iff.2 hxW)
  have hγx := hγg x.val (mem_singleton x.val)
  let p : C(I, C) :=
    ⟨fun t => ⟨γ t, (hγW t).2⟩, γ.continuous.subtype_mk fun t => (hγW t).2⟩
  let U : Set C := {y : C | y.val ∈ e.source ∧ g y.val ∈ Ioo (g (γ 0)) (g (γ 1))}
  have hUopen : IsOpen U := by
    have hpre : U = Subtype.val ⁻¹'
        (e.source ∩ e ⁻¹' (φ ⁻¹' Ioo (g (γ 0)) (g (γ 1)))) := by
      ext y
      simp only [U, g, mem_ofPred_eq, mem_preimage, mem_inter_iff]
    rw [hpre]
    exact (e.isOpen_inter_preimage (isOpen_Ioo.preimage φ.continuous)).preimage
      continuous_subtypeVal
  refine ⟨U, hUopen, ?_, p, ?_⟩
  · exact ⟨hxsrc, hγx⟩
  intro y hy
  obtain ⟨hysrc, hyIoo⟩ := hy
  have hyW : y.val ∈ W := ⟨hysrc, y.property⟩
  obtain ⟨t, ht⟩ := exists_eq_path_of_coord_lt hg hγW hyW hyIoo.1 hyIoo.2
  refine ⟨t, ?_⟩
  -- `p` is defined by `t ↦ ⟨γ t, _⟩`, so its underlying point is `γ t`.
  have hp : (p t : C) = ⟨γ t, (hγW t).2⟩ := rfl
  rw [hp]
  exact Subtype.ext ht

/-- **A space modelled on a space homeomorphic to `ℝ` is locally path-covered.** -/
theorem locallyPathCovered_of_chartedSpace {H : Type*} [TopologicalSpace H] [ChartedSpace H X]
    (φ : H ≃ₜ ℝ) : LocallyPathCovered X :=
  ((isOpen_univ : IsOpen (univ : Set X)).locallyPathCovered φ).of_homeomorph
    (Homeomorph.Set.univ X)

/-- **A space modelled on `Fin 1 → ℝ` is locally path-covered.** -/
theorem locallyPathCovered_finOne [ChartedSpace (Fin 1 → ℝ) X] : LocallyPathCovered X :=
  locallyPathCovered_of_chartedSpace (Homeomorph.funUnique (Fin 1) ℝ)

end LocallyPathCovered

end TauCeti
