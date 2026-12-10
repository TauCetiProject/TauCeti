/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.Topology.MetricSpace.Length
import TauCeti.Topology.Path.Basic

/-!
# Real trees, segments and most recent common ancestors

A *real tree* is a nonempty metric space in which any two points `a, b` are joined by a unique
isometry `f : [0, d(a, b)] → T` from `a` to `b`, and in which every injective path from `a` to `b`
has the range of that isometry (Le Gall, Definition 2.1, without the compactness clause). This
file sets up real trees, their segments and the ancestral order of a rooted real tree.

## Main definitions

* `TauCeti.IsRealTree T`: `T` is a real tree.
* `TauCeti.treeSegment a b`: the points `x` with `d(a, x) + d(x, b) = d(a, b)`; in a real tree
  this is the segment `[[a, b]]`.
* `TauCeti.RealTree.IsAncestor ρ a b`: `a ∈ [[ρ, b]]`, the ancestral relation of the tree rooted
  at `ρ`.

## Main results

* `TauCeti.IsRealTree.range_eq_treeSegment`: the range of the isometry from `a` to `b` is
  `treeSegment a b`.
* `TauCeti.IsRealTree.exists_path_injective_range_eq` and
  `TauCeti.IsRealTree.range_eq_treeSegment_of_injective`: two distinct points are joined by an
  injective path, and every injective path between them has range `treeSegment a b`.
* `TauCeti.IsRealTree.pathConnectedSpace`, `TauCeti.IsRealTree.locallyPathConnectedSpace` and
  `TauCeti.IsRealTree.isGeodesicSpace`.
* `TauCeti.IsRealTree.treeSegment_subset_of_isPreconnected`: a preconnected set containing `a` and
  `b` contains `[[a, b]]`; hence `TauCeti.IsRealTree.subtype`, a nonempty preconnected subset is a
  real tree, and `TauCeti.IsRealTree.subtype_of_isClosed` for compact real trees.
* `TauCeti.RealTree.isPartialOrder_isAncestor`: the ancestral relation is a partial order in every
  metric space.
* `TauCeti.IsRealTree.existsUnique_treeSegment_inter`: the most recent common ancestor, the unique
  `c` with `[[ρ, a]] ∩ [[ρ, b]] = [[ρ, c]]`, and
  `TauCeti.IsRealTree.dist_eq_of_treeSegment_inter_eq`, the formula
  `d(a, b) = d(ρ, a) + d(ρ, b) - 2 d(ρ, c)`.

## Implementation notes

The proofs work with the arclength parametrization of the segment from `a` to `b`, extended to
`ℝ` by constants. Concatenating the segments from `a` to `x` and from `x` to `b`, for `x` between
`a` and `b`, gives an isometry, which by uniqueness is the segment from `a` to `b`; this identifies
the range of the segment with `treeSegment a b`. The most recent common ancestor is the point of
`[[ρ, a]]` at the largest distance from `ρ` where the parametrizations of `[[ρ, a]]` and `[[ρ, b]]`
still agree. The distance formula concatenates the two segments from `a` to `c` and from `c` to
`b` into an injective path from `a` to `b`, whose range is then `[[a, b]]`. A preconnected set
containing `a` and `b` contains every interior point `c` of `[[a, b]]`, since otherwise the open
sets `{x | c ∈ [[a, x]], x ≠ c}` and `{x | c ∉ [[a, x]]}` would separate it (Le Gall, proof of
Theorem 2.2).

## References

* J.-F. Le Gall, *Random trees and applications*, Probability Surveys 2 (2005), 245–311.
-/

public section

open Set Metric Topology

namespace TauCeti

variable {T : Type*} [MetricSpace T]

/-- A **real tree** (Le Gall, Definition 2.1, without the compactness clause): a nonempty metric
space in which any two points `a, b` are joined by a unique isometry `f : [0, d(a, b)] → T` from
`a` to `b`, and in which every injective path from `a` to `b` has the range of that isometry. -/
structure IsRealTree (T : Type*) [MetricSpace T] : Prop where
  /-- A real tree is nonempty. -/
  nonempty : Nonempty T
  /-- Any two points are joined by a unique isometry from `[0, d(a, b)]`. -/
  existsUnique_isometry (a b : T) :
    ∃! f : Icc (0 : ℝ) (dist a b) → T, Isometry f ∧ f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a ∧
      f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b
  /-- Every injective path from `a` to `b` has the range of the isometry from `a` to `b`. -/
  range_eq_of_injective (a b : T) (q : Path a b) (hq : Function.Injective q)
    (f : Icc (0 : ℝ) (dist a b) → T) (hf : Isometry f)
    (hf0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (hf1 : f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) : range q = range f

/-- The points between `a` and `b`, those `x` with `d(a, x) + d(x, b) = d(a, b)`; in a real tree
this is the segment `[[a, b]]`. -/
def treeSegment (a b : T) : Set T :=
  {x | dist a x + dist x b = dist a b}

/-- Membership in `treeSegment a b`. -/
@[simp]
theorem mem_treeSegment {a b x : T} : x ∈ treeSegment a b ↔ dist a x + dist x b = dist a b :=
  Iff.rfl

/-- The starting point lies in every segment. -/
theorem left_mem_treeSegment (a b : T) : a ∈ treeSegment a b := by
  simp

/-- The end point lies in every segment. -/
theorem right_mem_treeSegment (a b : T) : b ∈ treeSegment a b := by
  simp

/-- Segments are symmetric. -/
theorem treeSegment_comm (a b : T) : treeSegment a b = treeSegment b a := by
  ext x
  simp only [mem_treeSegment, dist_comm, add_comm]

/-- The segment from a point to itself is that point. -/
@[simp]
theorem treeSegment_self (a : T) : treeSegment a a = {a} := by
  ext x
  simp only [mem_treeSegment, dist_self, mem_singleton_iff]
  constructor
  · intro h
    exact dist_eq_zero.1 (by linarith [dist_nonneg (x := a) (y := x), dist_comm a x])
  · rintro rfl
    simp

/-- A point of `[[a, b]]` lies at distance at most `d(a, b)` from `a`. -/
theorem dist_le_of_mem_treeSegment {a b x : T} (hx : x ∈ treeSegment a b) :
    dist a x ≤ dist a b := by
  rw [mem_treeSegment] at hx
  linarith [dist_nonneg (x := x) (y := b)]

/-- If `x ∈ [[a, b]]`, then `[[a, x]] ⊆ [[a, b]]`; this holds in every metric space. -/
theorem treeSegment_subset_treeSegment {a b x : T} (hx : x ∈ treeSegment a b) :
    treeSegment a x ⊆ treeSegment a b := fun y hy => by
  rw [mem_treeSegment] at hx hy ⊢
  linarith [dist_triangle a y b, dist_triangle y x b]

/-- If `x ∈ [[a, b]]`, then `[[x, b]] ⊆ [[a, b]]`; this holds in every metric space. -/
theorem treeSegment_subset_treeSegment_right {a b x : T} (hx : x ∈ treeSegment a b) :
    treeSegment x b ⊆ treeSegment a b := by
  rw [treeSegment_comm x, treeSegment_comm a]
  rw [treeSegment_comm] at hx
  exact treeSegment_subset_treeSegment hx

/-- If `[[ρ, a]] ∩ [[ρ, b]] = [[ρ, c]]`, then `[[a, c]]` and `[[c, b]]` meet only at `c`; this
holds in every metric space. -/
theorem treeSegment_inter_treeSegment_eq_singleton {ρ a b c : T}
    (h : treeSegment ρ a ∩ treeSegment ρ b = treeSegment ρ c) :
    treeSegment a c ∩ treeSegment c b = {c} := by
  have hc : c ∈ treeSegment ρ a ∩ treeSegment ρ b := h ▸ right_mem_treeSegment ρ c
  refine Subset.antisymm (fun x hx => ?_) (by simp)
  have hxa : x ∈ treeSegment c a := treeSegment_comm a c ▸ hx.1
  -- `x ∈ [[ρ, c]]` and `x ∈ [[c, a]]` with `c ∈ [[ρ, a]]` force `x = c`
  have hρ : x ∈ treeSegment ρ c := h ▸ ⟨treeSegment_subset_treeSegment_right hc.1 hxa,
    treeSegment_subset_treeSegment_right hc.2 hx.2⟩
  have hca := hc.1
  rw [mem_treeSegment] at hρ hxa hca
  rw [mem_singleton_iff, ← dist_le_zero]
  linarith [dist_triangle ρ x a, dist_comm x c]

namespace RealTree

/-- `a` is an **ancestor** of `b` in the tree rooted at `ρ`: `a ∈ [[ρ, b]]`. -/
def IsAncestor (ρ a b : T) : Prop :=
  a ∈ treeSegment ρ b

/-- Unfolding `IsAncestor`. -/
theorem isAncestor_iff {ρ a b : T} : IsAncestor ρ a b ↔ a ∈ treeSegment ρ b :=
  Iff.rfl

/-- The root is an ancestor of every point. -/
theorem isAncestor_root (ρ a : T) : IsAncestor ρ ρ a :=
  left_mem_treeSegment ρ a

/-- The ancestor relation based at `ρ` is a partial order in every metric space, with least
element `ρ` (`isAncestor_root`). -/
theorem isPartialOrder_isAncestor (ρ : T) : IsPartialOrder T (IsAncestor ρ) where
  refl a := by
    rw [isAncestor_iff, mem_treeSegment, dist_self, add_zero]
  trans a b c hab hbc := by
    rw [isAncestor_iff, mem_treeSegment] at hab hbc ⊢
    linarith [dist_triangle ρ a c, dist_triangle a b c]
  antisymm a b hab hba := by
    rw [isAncestor_iff, mem_treeSegment] at hab hba
    rw [dist_comm b a] at hba
    exact eq_of_dist_eq_zero (by linarith)

end RealTree

namespace IsRealTree

variable (hT : IsRealTree T)
include hT

/-! ### The parametrized segment -/

/-- The isometry from `[0, d(a, b)]` from `a` to `b`. -/
private noncomputable def iso (a b : T) : Icc (0 : ℝ) (dist a b) → T :=
  (hT.existsUnique_isometry a b).exists.choose

private theorem iso_spec (a b : T) : Isometry (hT.iso a b) ∧
    hT.iso a b ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a ∧
      hT.iso a b ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b :=
  (hT.existsUnique_isometry a b).exists.choose_spec

/-- Every isometry from `[0, d(a, b)]` from `a` to `b` is the chosen one. -/
private theorem eq_iso {a b : T} {f : Icc (0 : ℝ) (dist a b) → T} (hf : Isometry f)
    (hf0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (hf1 : f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) : f = hT.iso a b :=
  (hT.existsUnique_isometry a b).unique ⟨hf, hf0, hf1⟩ (hT.iso_spec a b)

/-- The segment from `a` to `b` parametrized by arclength, extended to `ℝ` by constants. -/
private noncomputable def geod (a b : T) (s : ℝ) : T :=
  hT.iso a b (projIcc 0 (dist a b) dist_nonneg s)

private theorem geod_zero (a b : T) : hT.geod a b 0 = a := by
  rw [geod, projIcc_left]
  exact (hT.iso_spec a b).2.1

private theorem geod_dist (a b : T) : hT.geod a b (dist a b) = b := by
  rw [geod, projIcc_right]
  exact (hT.iso_spec a b).2.2

private theorem geod_eq_iso {a b : T} {s : ℝ} (hs : s ∈ Icc 0 (dist a b)) :
    hT.geod a b s = hT.iso a b ⟨s, hs⟩ := by
  rw [geod, projIcc_of_mem _ hs]

private theorem dist_geod {a b : T} {s t : ℝ} (hs : s ∈ Icc 0 (dist a b))
    (ht : t ∈ Icc 0 (dist a b)) : dist (hT.geod a b s) (hT.geod a b t) = |s - t| := by
  rw [hT.geod_eq_iso hs, hT.geod_eq_iso ht, (hT.iso_spec a b).1.dist_eq, Subtype.dist_eq,
    Real.dist_eq]

private theorem dist_geod_left {a b : T} {s : ℝ} (hs : s ∈ Icc 0 (dist a b)) :
    dist a (hT.geod a b s) = s := by
  have h := hT.dist_geod (left_mem_Icc.2 dist_nonneg) hs
  rwa [hT.geod_zero, zero_sub, abs_neg, abs_of_nonneg hs.1] at h

private theorem dist_geod_right {a b : T} {s : ℝ} (hs : s ∈ Icc 0 (dist a b)) :
    dist (hT.geod a b s) b = dist a b - s := by
  have h := hT.dist_geod hs (right_mem_Icc.2 dist_nonneg)
  rwa [hT.geod_dist, abs_of_nonpos (by linarith [hs.2]), neg_sub] at h

private theorem continuous_geod (a b : T) : Continuous (hT.geod a b) :=
  (hT.iso_spec a b).1.continuous.comp continuous_projIcc

/-- An isometric parametrization of `[0, d(a, b)]` from `a` to `b` is the chosen one. -/
private theorem eqOn_geod {a b : T} {φ : ℝ → T} (h0 : φ 0 = a) (h1 : φ (dist a b) = b)
    (hφ : ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (φ s) (φ t) = |s - t|) :
    EqOn φ (hT.geod a b) (Icc 0 (dist a b)) := by
  have hg : Isometry fun x : Icc (0 : ℝ) (dist a b) => φ x :=
    Isometry.of_dist_eq fun x y => by
      rw [hφ x x.property y y.property, Subtype.dist_eq, Real.dist_eq]
  have := hT.eq_iso hg h0 h1
  intro s hs
  rw [hT.geod_eq_iso hs, ← this]

/-- Concatenating the segments from `a` to `x` and from `x` to `b`, for `x` between `a` and
`b`, gives the segment from `a` to `b`; in particular it passes through `x` at time `d(a, x)`. -/
private theorem geod_dist_of_mem {a b x : T} (hx : x ∈ treeSegment a b) :
    hT.geod a b (dist a x) = x := by
  rw [mem_treeSegment] at hx
  set e := dist a x with he
  have he0 : 0 ≤ e := dist_nonneg
  have hxb : 0 ≤ dist x b := dist_nonneg
  let φ : ℝ → T := fun s => if s ≤ e then hT.geod a x s else hT.geod x b (s - e)
  have h1 : ∀ s ≤ e, φ s = hT.geod a x s := fun s hs => by simp [φ, hs]
  have h2 : ∀ s, e ≤ s → φ s = hT.geod x b (s - e) := fun s hs => by
    rcases hs.lt_or_eq with h | h
    · simp [φ, not_le.2 h]
    · rw [← h, sub_self, hT.geod_zero, h1 e le_rfl, he, hT.geod_dist]
  have hsplit : ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), s ≤ e → e ≤ t →
      dist (φ s) (φ t) = t - s := by
    intro s hs t ht hse het
    rw [h1 s hse, h2 t het]
    refine le_antisymm ?_ ?_
    · calc dist (hT.geod a x s) (hT.geod x b (t - e))
          ≤ dist (hT.geod a x s) x + dist x (hT.geod x b (t - e)) := dist_triangle _ _ _
        _ = (e - s) + (t - e) := by
          rw [hT.dist_geod_right ⟨hs.1, hse⟩, hT.dist_geod_left ⟨by linarith, by linarith [ht.2]⟩]
        _ = t - s := by ring
    · have h4 := dist_triangle4 a (hT.geod a x s) (hT.geod x b (t - e)) b
      rw [hT.dist_geod_left ⟨hs.1, hse⟩] at h4
      have h5 := hT.dist_geod_right (a := x) (b := b) (s := t - e)
        ⟨by linarith, by linarith [ht.2]⟩
      linarith
  have hle : ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), s ≤ t →
      dist (φ s) (φ t) = t - s := by
    intro s hs t ht hst
    rcases le_total t e with hte | hte
    · rw [h1 s (hst.trans hte), h1 t hte, hT.dist_geod ⟨hs.1, hst.trans hte⟩ ⟨ht.1, hte⟩,
        abs_of_nonpos (by linarith)]
      ring
    rcases le_total e s with hes | hse
    · rw [h2 s hes, h2 t hte, hT.dist_geod ⟨by linarith, by linarith [hs.2]⟩
        ⟨by linarith, by linarith [ht.2]⟩, abs_of_nonpos (by linarith)]
      ring
    · exact hsplit s hs t ht hse hte
  have hφ : ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (φ s) (φ t) = |s - t| := by
    intro s hs t ht
    rcases le_total s t with hst | hts
    · rw [hle s hs t ht hst, abs_of_nonpos (by linarith)]
      ring
    · rw [dist_comm, hle t ht s hs hts, abs_of_nonneg (by linarith)]
  have h0 : φ 0 = a := by rw [h1 0 he0, hT.geod_zero]
  have hb : φ (dist a b) = b := by
    rw [h2 _ (by linarith), show dist a b - e = dist x b by linarith, hT.geod_dist]
  have := hT.eqOn_geod h0 hb hφ ⟨he0, by linarith⟩
  rw [← this, h1 e le_rfl, hT.geod_dist]

/-- **The segment of a real tree is the range of the isometry.** In a real tree, the range of
an isometry `f : [0, d(a, b)] → T` from `a` to `b` is `treeSegment a b`. -/
theorem range_eq_treeSegment {a b : T} {f : Icc (0 : ℝ) (dist a b) → T} (hf : Isometry f)
    (hf0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (hf1 : f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) :
    range f = treeSegment a b := by
  rw [hT.eq_iso hf hf0 hf1]
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨s, rfl⟩
    rw [← hT.geod_eq_iso s.property, mem_treeSegment, hT.dist_geod_left s.property,
      hT.dist_geod_right s.property]
    ring
  · have hmem : dist a x ∈ Icc 0 (dist a b) := ⟨dist_nonneg, dist_le_of_mem_treeSegment hx⟩
    exact ⟨⟨dist a x, hmem⟩, by rw [← hT.geod_eq_iso hmem, hT.geod_dist_of_mem hx]⟩

private theorem geod_mem_treeSegment {a b : T} {s : ℝ} (hs : s ∈ Icc 0 (dist a b)) :
    hT.geod a b s ∈ treeSegment a b := by
  rw [← hT.range_eq_treeSegment (hT.iso_spec a b).1 (hT.iso_spec a b).2.1
    (hT.iso_spec a b).2.2, hT.geod_eq_iso hs]
  exact mem_range_self _

/-- Two points `c, w` of `[[a, x]]` with `d(a, c) ≤ d(a, w)` satisfy `c ∈ [[a, w]]`: the segment
is ordered by the distance from `a`. -/
theorem mem_treeSegment_of_dist_le {a x c w : T} (hc : c ∈ treeSegment a x)
    (hw : w ∈ treeSegment a x) (h : dist a c ≤ dist a w) : c ∈ treeSegment a w := by
  have hc' := hT.geod_dist_of_mem hc
  have hw' := hT.geod_dist_of_mem hw
  rw [mem_treeSegment]
  have hcw : dist c w = dist a w - dist a c := by
    rw [← hc', ← hw', hT.dist_geod ⟨dist_nonneg, dist_le_of_mem_treeSegment hc⟩
      ⟨dist_nonneg, dist_le_of_mem_treeSegment hw⟩, abs_of_nonpos (by linarith), hc', hw']
    ring
  rw [hcw]
  ring

/-! ### Injective paths -/

/-- The affine reparametrization `t ↦ γ(u + (v - u) t)` of the segment from `a` to `b`. -/
private noncomputable def geodPath (a b : T) (u v : ℝ) :
    Path (hT.geod a b u) (hT.geod a b v) where
  toFun t := hT.geod a b (u + (t : ℝ) • (v - u))
  continuous_toFun := (hT.continuous_geod a b).comp (by fun_prop)
  source' := by simp
  target' := by simp

private theorem geodPath_apply (a b : T) (u v : ℝ) (t : unitInterval) :
    hT.geodPath a b u v t = hT.geod a b (u + (t : ℝ) • (v - u)) :=
  rfl

private theorem injective_geodPath {a b : T} {u v : ℝ} (hu : u ∈ Icc 0 (dist a b))
    (hv : v ∈ Icc 0 (dist a b)) (huv : u ≠ v) : Function.Injective (hT.geodPath a b u v) := by
  intro t t' h
  rw [geodPath_apply, geodPath_apply] at h
  have := hT.dist_geod ((convex_Icc _ _).add_smul_sub_mem hu hv t.property)
    ((convex_Icc _ _).add_smul_sub_mem hu hv t'.property)
  rw [h, dist_self, eq_comm, abs_eq_zero, smul_eq_mul, smul_eq_mul,
    show u + t * (v - u) - (u + t' * (v - u)) = (v - u) * (t - t') by ring, mul_eq_zero,
    sub_eq_zero, sub_eq_zero] at this
  exact Subtype.ext (this.resolve_left (Ne.symm huv))

private theorem range_geodPath (a b : T) :
    range (hT.geodPath a b 0 (dist a b)) = treeSegment a b := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨t, rfl⟩
    exact hT.geod_mem_treeSegment ((convex_Icc _ _).add_smul_sub_mem
      (left_mem_Icc.2 dist_nonneg) (right_mem_Icc.2 dist_nonneg) t.property)
  · rcases eq_or_ne a b with rfl | hab
    · rw [treeSegment_self, mem_singleton_iff] at hx
      exact ⟨0, by rw [geodPath_apply, hx, dist_self, sub_zero, smul_zero, add_zero,
        hT.geod_zero]⟩
    have hd : 0 < dist a b := dist_pos.2 hab
    have hx1 := dist_le_of_mem_treeSegment hx
    refine ⟨⟨dist a x / dist a b, div_nonneg dist_nonneg hd.le, (div_le_one hd).2 hx1⟩, ?_⟩
    rw [geodPath_apply, zero_add, sub_zero, smul_eq_mul, div_mul_cancel₀ _ hd.ne',
      hT.geod_dist_of_mem hx]

/-- In a real tree, two distinct points are joined by an injective path whose range is
`treeSegment a b`. -/
theorem exists_path_injective_range_eq {a b : T} (hab : a ≠ b) :
    ∃ q : Path a b, Function.Injective q ∧ range q = treeSegment a b := by
  refine ⟨(hT.geodPath a b 0 (dist a b)).cast (hT.geod_zero a b).symm (hT.geod_dist a b).symm,
    ?_, ?_⟩
  · exact hT.injective_geodPath (left_mem_Icc.2 dist_nonneg) (right_mem_Icc.2 dist_nonneg)
      (dist_pos.2 hab).ne
  · exact hT.range_geodPath a b

/-- In a real tree, every injective path from `a` to `b` has range `treeSegment a b`. -/
theorem range_eq_treeSegment_of_injective {a b : T} (q : Path a b)
    (hq : Function.Injective q) : range q = treeSegment a b := by
  rw [hT.range_eq_of_injective a b q hq _ (hT.iso_spec a b).1 (hT.iso_spec a b).2.1
    (hT.iso_spec a b).2.2]
  exact hT.range_eq_treeSegment (hT.iso_spec a b).1 (hT.iso_spec a b).2.1 (hT.iso_spec a b).2.2

/-- A real tree is path connected. -/
theorem pathConnectedSpace : PathConnectedSpace T where
  nonempty := hT.nonempty
  joined a b := ⟨(hT.geodPath a b 0 (dist a b)).cast (hT.geod_zero a b).symm
    (hT.geod_dist a b).symm⟩

/-- In a real tree the segment from the centre of a ball to any of its points stays in the ball,
so balls are path connected. -/
theorem isPathConnected_ball (x : T) {r : ℝ} (hr : 0 < r) : IsPathConnected (ball x r) := by
  refine ⟨x, mem_ball_self hr, fun {y} hy => ⟨(hT.geodPath x y 0 (dist x y)).cast
    (hT.geod_zero x y).symm (hT.geod_dist x y).symm, fun t => ?_⟩⟩
  have hmem := (convex_Icc (0 : ℝ) (dist x y)).add_smul_sub_mem (left_mem_Icc.2 dist_nonneg)
    (right_mem_Icc.2 dist_nonneg) t.property
  rw [mem_ball, Path.cast_coe, geodPath_apply, dist_comm, hT.dist_geod_left hmem]
  exact lt_of_le_of_lt hmem.2 (by rwa [mem_ball, dist_comm] at hy)

/-- A real tree is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace T :=
  LocallyPathConnectedSpace.of_bases (fun _ => nhds_basis_ball) fun x _ hr =>
    hT.isPathConnected_ball x hr

/-- A real tree is a geodesic space: `s ↦ γ(s d(a, b))`, with `γ` the arclength parametrization
of the segment, is a geodesic segment from `a` to `b`. -/
theorem isGeodesicSpace : IsGeodesicSpace T where
  exists_isGeodesicSegment a b := by
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s * dist a b ∈ Icc 0 (dist a b) := fun s hs =>
      ⟨mul_nonneg hs.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg hs.2⟩
    refine ⟨fun s => hT.geod a b (s * dist a b), ⟨?_, ?_, fun s hs t ht => ?_⟩⟩
    · rw [zero_mul, hT.geod_zero]
    · rw [one_mul, hT.geod_dist]
    · rw [hT.dist_geod (hmem s hs) (hmem t ht), ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]

/-! ### Most recent common ancestors -/

/-- **Most recent common ancestors.** In a real tree, for all `ρ, a, b` there is a unique `c`
with `[[ρ, a]] ∩ [[ρ, b]] = [[ρ, c]]`. -/
theorem existsUnique_treeSegment_inter (ρ a b : T) :
    ∃! c : T, treeSegment ρ a ∩ treeSegment ρ b = treeSegment ρ c := by
  set M := min (dist ρ a) (dist ρ b)
  set A := {s ∈ Icc 0 M | hT.geod ρ a s = hT.geod ρ b s}
  have hAc : IsClosed A :=
    isClosed_Icc.inter (isClosed_eq (hT.continuous_geod ρ a) (hT.continuous_geod ρ b))
  have hA0 : (0 : ℝ) ∈ A :=
    ⟨left_mem_Icc.2 (le_min dist_nonneg dist_nonneg), by rw [hT.geod_zero, hT.geod_zero]⟩
  have hAb : BddAbove A := ⟨M, fun s hs => hs.1.2⟩
  have hm : sSup A ∈ A := hAc.csSup_mem ⟨0, hA0⟩ hAb
  have hma : sSup A ∈ Icc 0 (dist ρ a) := ⟨hm.1.1, hm.1.2.trans (min_le_left _ _)⟩
  have hmb : sSup A ∈ Icc 0 (dist ρ b) := ⟨hm.1.1, hm.1.2.trans (min_le_right _ _)⟩
  have hca : hT.geod ρ a (sSup A) ∈ treeSegment ρ a := hT.geod_mem_treeSegment hma
  have hcb : hT.geod ρ a (sSup A) ∈ treeSegment ρ b := by
    rw [hm.2]
    exact hT.geod_mem_treeSegment hmb
  have heq : treeSegment ρ a ∩ treeSegment ρ b = treeSegment ρ (hT.geod ρ a (sSup A)) := by
    refine Subset.antisymm (fun x hx => hT.mem_treeSegment_of_dist_le hx.1 hca ?_)
      fun x hx => ⟨treeSegment_subset_treeSegment hca hx, treeSegment_subset_treeSegment hcb hx⟩
    -- `d(ρ, x)` lies in `A`, so it is at most `sup A = d(ρ, c)`
    rw [hT.dist_geod_left hma]
    refine le_csSup hAb ⟨⟨dist_nonneg, le_min (dist_le_of_mem_treeSegment hx.1)
      (dist_le_of_mem_treeSegment hx.2)⟩, ?_⟩
    rw [hT.geod_dist_of_mem hx.1, hT.geod_dist_of_mem hx.2]
  refine ⟨_, heq, fun c' hc' => ?_⟩
  have h1 : c' ∈ treeSegment ρ (hT.geod ρ a (sSup A)) := heq ▸ hc' ▸ right_mem_treeSegment ρ c'
  have h2 : hT.geod ρ a (sSup A) ∈ treeSegment ρ c' :=
    hc' ▸ heq.symm ▸ right_mem_treeSegment ρ _
  exact (RealTree.isPartialOrder_isAncestor ρ).antisymm _ _ h1 h2

/-- **The distance formula.** In a real tree, if `[[ρ, a]] ∩ [[ρ, b]] = [[ρ, c]]`, then
`d(a, b) = d(ρ, a) + d(ρ, b) - 2 d(ρ, c)`. -/
theorem dist_eq_of_treeSegment_inter_eq {ρ a b c : T}
    (h : treeSegment ρ a ∩ treeSegment ρ b = treeSegment ρ c) :
    dist a b = dist ρ a + dist ρ b - 2 * dist ρ c := by
  have hc : c ∈ treeSegment ρ a ∩ treeSegment ρ b := h ▸ right_mem_treeSegment ρ c
  suffices hmid : c ∈ treeSegment a b by
    have hca := hc.1
    have hcb := hc.2
    rw [mem_treeSegment] at hca hcb hmid
    linarith [dist_comm a c]
  rcases eq_or_ne c a with rfl | hca
  · exact left_mem_treeSegment _ _
  rcases eq_or_ne c b with rfl | hcb
  · exact right_mem_treeSegment _ _
  have hma : dist ρ c ∈ Icc 0 (dist ρ a) := ⟨dist_nonneg, dist_le_of_mem_treeSegment hc.1⟩
  have hmb : dist ρ c ∈ Icc 0 (dist ρ b) := ⟨dist_nonneg, dist_le_of_mem_treeSegment hc.2⟩
  have hne : ∀ {x}, c ∈ treeSegment ρ x → c ≠ x → dist ρ c ≠ dist ρ x := fun hcx hne heq =>
    hne (dist_eq_zero.1 (by rw [mem_treeSegment] at hcx; linarith))
  -- the path from `a` to `c` along `[[ρ, a]]`, then from `c` to `b` along `[[ρ, b]]`
  let p₁ : Path a c := (hT.geodPath ρ a (dist ρ a) (dist ρ c)).cast (hT.geod_dist ρ a).symm
    (hT.geod_dist_of_mem hc.1).symm
  let p₂ : Path c b := (hT.geodPath ρ b (dist ρ c) (dist ρ b)).cast
    (hT.geod_dist_of_mem hc.2).symm (hT.geod_dist ρ b).symm
  have hp₁ : Function.Injective p₁ := hT.injective_geodPath (right_mem_Icc.2 dist_nonneg) hma
    (hne hc.1 hca).symm
  have hp₂ : Function.Injective p₂ := hT.injective_geodPath hmb (right_mem_Icc.2 dist_nonneg)
    (hne hc.2 hcb)
  have hinj : Function.Injective (p₁.trans p₂) := Path.injective_trans hp₁ hp₂ (by
    rw [hT.range_eq_treeSegment_of_injective _ hp₁, hT.range_eq_treeSegment_of_injective _ hp₂]
    exact treeSegment_inter_treeSegment_eq_singleton h)
  rw [← hT.range_eq_treeSegment_of_injective _ hinj, Path.trans_range]
  exact Or.inr ⟨0, p₂.source⟩

/-! ### Connected subsets -/

/-- If `c ∈ [[a, x]]` and `d(x, y) < d(c, x)`, then `c ∈ [[a, y]]`. -/
private theorem mem_treeSegment_of_dist_lt {a x y c : T} (hc : c ∈ treeSegment a x)
    (hxy : dist x y < dist c x) : c ∈ treeSegment a y := by
  obtain ⟨w, hw, -⟩ := hT.existsUnique_treeSegment_inter a x y
  have hw' : w ∈ treeSegment a x ∩ treeSegment a y := hw ▸ right_mem_treeSegment a w
  have hd := hT.dist_eq_of_treeSegment_inter_eq hw
  refine treeSegment_subset_treeSegment hw'.2 (hT.mem_treeSegment_of_dist_le hc hw'.1 ?_)
  have hwy := hw'.2
  rw [mem_treeSegment] at hc hwy
  linarith [dist_nonneg (x := w) (y := y)]

/-- In a real tree, a preconnected set that contains `a` and `b` contains `[[a, b]]`. -/
theorem treeSegment_subset_of_isPreconnected {S : Set T} (hS : IsPreconnected S) {a b : T}
    (ha : a ∈ S) (hb : b ∈ S) : treeSegment a b ⊆ S := by
  intro c hc
  by_contra hcS
  have hca : c ≠ a := fun h => hcS (h ▸ ha)
  have hcb : c ≠ b := fun h => hcS (h ▸ hb)
  -- removing `c` separates `a` from `b`
  have hU : IsOpen {x | c ∈ treeSegment a x ∧ x ≠ c} := by
    refine Metric.isOpen_iff.2 fun x hx => ⟨dist c x, dist_pos.2 hx.2.symm, fun y hy =>
      ⟨hT.mem_treeSegment_of_dist_lt hx.1 (by rwa [mem_ball, dist_comm] at hy), ?_⟩⟩
    rintro rfl
    rw [mem_ball, dist_comm] at hy
    exact lt_irrefl _ hy
  have hV : IsOpen {x | c ∉ treeSegment a x} := by
    refine Metric.isOpen_iff.2 fun x hx => ?_
    have hxc : x ≠ c := fun h => hx (h ▸ right_mem_treeSegment a x)
    refine ⟨dist c x / 2, half_pos (dist_pos.2 hxc.symm), fun y hy hcy => hx ?_⟩
    rw [mem_ball] at hy
    refine hT.mem_treeSegment_of_dist_lt hcy ?_
    linarith [dist_triangle c y x, dist_comm x y]
  obtain ⟨x, -, hxU, hxV⟩ := hS _ _ hU hV
    (fun x hx => (em (c ∈ treeSegment a x)).imp (fun h => ⟨h, fun hxc => hcS (hxc ▸ hx)⟩) id)
    ⟨b, hb, hc, hcb.symm⟩ ⟨a, ha, by rwa [mem_ofPred_eq, treeSegment_self, mem_singleton_iff]⟩
  exact hxV hxU.1

/-- **Subtrees.** A nonempty preconnected subset of a real tree, with the restricted metric, is a
real tree. -/
theorem subtype {S : Set T} (hS : IsPreconnected S) (hne : S.Nonempty) : IsRealTree S where
  nonempty := hne.to_subtype
  existsUnique_isometry a b := by
    obtain ⟨f, hf, huniq⟩ := hT.existsUnique_isometry a b
    have hrange : ∀ s, f s ∈ S := fun s =>
      hT.treeSegment_subset_of_isPreconnected hS a.property b.property
        (hT.range_eq_treeSegment hf.1 hf.2.1 hf.2.2 ▸ mem_range_self s)
    refine ⟨fun s => ⟨f s, hrange s⟩, ⟨Isometry.of_dist_eq fun s t => hf.1.dist_eq s t,
      Subtype.ext hf.2.1, Subtype.ext hf.2.2⟩, fun g hg => funext fun s => Subtype.ext ?_⟩
    exact congrFun (huniq (fun s => (g s : T)) ⟨Isometry.of_dist_eq fun s t => hg.1.dist_eq s t,
      congrArg Subtype.val hg.2.1, congrArg Subtype.val hg.2.2⟩) s
  range_eq_of_injective a b q hq f hf hf0 hf1 := by
    have h := hT.range_eq_of_injective a b (q.map continuous_subtypeVal)
      (Subtype.val_injective.comp hq) (Subtype.val ∘ f)
      (Isometry.of_dist_eq fun s t => hf.dist_eq s t) (congrArg Subtype.val hf0)
      (congrArg Subtype.val hf1)
    rw [Path.map_coe, range_comp, range_comp] at h
    exact Subtype.val_injective.image_injective h

/-- A nonempty closed connected subset of a compact real tree is a compact real tree. -/
theorem subtype_of_isClosed [CompactSpace T] {S : Set T} (hS : IsClosed S)
    (hconn : IsConnected S) : IsRealTree S ∧ CompactSpace S :=
  ⟨hT.subtype hconn.isPreconnected hconn.nonempty, isCompact_iff_compactSpace.1 hS.isCompact⟩

end IsRealTree

end TauCeti
