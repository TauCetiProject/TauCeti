/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.CantorSet

import TauCeti.Topology.Instances.CantorSet
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.OpenSetCondition
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.SymmetricCantor

/-!
# The gaps of the middle-thirds Cantor set

The open middle thirds removed in the construction of the Cantor set are the intervals
`Ioo (cantorGapLeft w) (cantorGapRight w)`, indexed by the finite binary words `w`: the word lists
the choices of the left or right third that lead to the interval whose middle third is removed.

The maps `x ↦ x / 3` and `x ↦ (2 + x) / 3` onto the outer thirds are the two maps of the iterated
function system `TauCeti.cantorIFS (1 / 3)`, and the gap at `w` is the image of `(1/3, 2/3)` under
the composite of the maps along `w`. Mathlib builds the stages `preCantorSet n` from the same two
maps (`preCantorSet_succ`); this recursion gives the gaps removed in the first `n` steps. Mathlib's
`cantorSet_eq_union_halves` says that the Cantor set is the attractor of the system, so the
composites map it into itself; hence the endpoints of the gaps lie in it.

## Main definitions

* `TauCeti.cantorGapLeft`, `TauCeti.cantorGapRight`: the endpoints of the gap at a word.

## Main results

* `TauCeti.cantorGapLeft_mem_cantorSet`, `TauCeti.cantorGapRight_mem_cantorSet`: the endpoints of
  the gaps lie in the Cantor set.
* `TauCeti.pairwise_disjoint_Icc_cantorGap`: the closures of the gaps are pairwise disjoint.
* `TauCeti.iUnion_Ioo_cantorGap_of_length_lt`: the gaps at the words of length less than `n` are
  together the complement of `preCantorSet n` in the unit interval.
* `TauCeti.iUnion_Ioo_cantorGap`: all gaps are together the complement of the Cantor set in the unit
  interval.
* `TauCeti.existsUnique_cantorGap_iff`: two points are the endpoints of a gap, for a unique word,
  exactly when they are consecutive points of the Cantor set.
-/

public section

open Function Set

namespace TauCeti

/-! ### The maps onto the outer thirds -/

/-- The iterated function system of the maps `x ↦ x / 3` and `x ↦ (2 + x) / 3`. -/
private noncomputable def thirdsIFS : IFS Bool ℝ :=
  cantorIFS (1 / 3) (by norm_num) (by norm_num)

private lemma thirdsIFS_false (x : ℝ) : thirdsIFS false x = x / 3 := by
  rw [thirdsIFS, cantorIFS_apply_false]
  ring

private lemma thirdsIFS_true (x : ℝ) : thirdsIFS true x = (2 + x) / 3 := by
  rw [thirdsIFS, cantorIFS_apply_true]
  ring

private lemma isSimilarity_thirdsIFS : thirdsIFS.IsSimilarity :=
  isSimilarity_cantorIFS _ _

private lemma coe_wordRatio_thirdsIFS (w : List Bool) :
    (thirdsIFS.wordRatio w : ℝ) = (1 / 3) ^ w.length := by
  induction w with
  | nil => simp
  | cons b w ih =>
    have hb : (thirdsIFS.ratio b : ℝ) = 1 / 3 := by
      rw [thirdsIFS, cantorIFS_ratio, Real.coe_toNNReal _ (by norm_num)]
    rw [IFS.wordRatio_cons, NNReal.coe_mul, hb, ih, List.length_cons, pow_succ']

private lemma strictMono_wordMap_thirdsIFS (w : List Bool) : StrictMono (thirdsIFS.wordMap w) := by
  induction w with
  | nil => rw [IFS.wordMap_nil]; exact strictMono_id
  | cons b w ih =>
    have hb : StrictMono (thirdsIFS b) := fun x y hxy ↦ by
      cases b <;> simp only [thirdsIFS_false, thirdsIFS_true] <;> linarith
    rw [IFS.wordMap_cons]
    exact hb.comp ih

private lemma mapsTo_Ioo_thirdsIFS (b : Bool) : MapsTo (thirdsIFS b) (Ioo 0 1) (Ioo 0 1) := by
  rintro x ⟨h0, h1⟩
  cases b <;> simp only [thirdsIFS_false, thirdsIFS_true] <;> constructor <;> linarith

private lemma mapsTo_wordMap_cantorSet (w : List Bool) :
    MapsTo (thirdsIFS.wordMap w) cantorSet cantorSet :=
  thirdsIFS.mapsTo_wordMap isAttractor_cantorSet.mapsTo w

/-! ### The endpoints of the gaps -/

/-- The left endpoint of the middle third removed at the binary word `w` in the construction of the
Cantor set. The empty word gives the middle third `(1/3, 2/3)` of the unit interval; prefixing
`false` or `true` shrinks a gap into the left or the right third of the unit interval. -/
noncomputable def cantorGapLeft (w : List Bool) : ℝ :=
  thirdsIFS.wordMap w (1 / 3)

/-- The right endpoint of the middle third removed at the binary word `w` in the construction of the
Cantor set; see `TauCeti.cantorGapLeft`. -/
noncomputable def cantorGapRight (w : List Bool) : ℝ :=
  thirdsIFS.wordMap w (2 / 3)

/-- The left endpoint of the first gap, the middle third of the unit interval. -/
@[simp]
theorem cantorGapLeft_nil : cantorGapLeft [] = 1 / 3 := by
  rw [cantorGapLeft, IFS.wordMap_nil, id]

/-- Prefixing `false` shrinks the left endpoint of a gap into the left third. -/
@[simp]
theorem cantorGapLeft_false_cons (w : List Bool) :
    cantorGapLeft (false :: w) = cantorGapLeft w / 3 := by
  rw [cantorGapLeft, IFS.wordMap_cons, comp_apply, thirdsIFS_false, cantorGapLeft]

/-- Prefixing `true` shrinks the left endpoint of a gap into the right third. -/
@[simp]
theorem cantorGapLeft_true_cons (w : List Bool) :
    cantorGapLeft (true :: w) = (2 + cantorGapLeft w) / 3 := by
  rw [cantorGapLeft, IFS.wordMap_cons, comp_apply, thirdsIFS_true, cantorGapLeft]

/-- The right endpoint of the first gap, the middle third of the unit interval. -/
@[simp]
theorem cantorGapRight_nil : cantorGapRight [] = 2 / 3 := by
  rw [cantorGapRight, IFS.wordMap_nil, id]

/-- Prefixing `false` shrinks the right endpoint of a gap into the left third. -/
@[simp]
theorem cantorGapRight_false_cons (w : List Bool) :
    cantorGapRight (false :: w) = cantorGapRight w / 3 := by
  rw [cantorGapRight, IFS.wordMap_cons, comp_apply, thirdsIFS_false, cantorGapRight]

/-- Prefixing `true` shrinks the right endpoint of a gap into the right third. -/
@[simp]
theorem cantorGapRight_true_cons (w : List Bool) :
    cantorGapRight (true :: w) = (2 + cantorGapRight w) / 3 := by
  rw [cantorGapRight, IFS.wordMap_cons, comp_apply, thirdsIFS_true, cantorGapRight]

/-- Every gap of the Cantor set has positive length. -/
theorem cantorGapLeft_lt_cantorGapRight (w : List Bool) : cantorGapLeft w < cantorGapRight w :=
  strictMono_wordMap_thirdsIFS w (by norm_num)

/-- The gap removed at a word of length `n` has length `3⁻ⁿ⁻¹`. -/
theorem cantorGapRight_sub_cantorGapLeft (w : List Bool) :
    cantorGapRight w - cantorGapLeft w = (1 / 3) ^ (w.length + 1) := by
  rw [← abs_of_pos (sub_pos.2 (cantorGapLeft_lt_cantorGapRight w)), ← Real.dist_eq, cantorGapLeft,
    cantorGapRight, isSimilarity_thirdsIFS.dist_wordMap, coe_wordRatio_thirdsIFS, pow_succ,
    Real.dist_eq]
  norm_num

/-- No gap of the Cantor set reaches the left end `0` of the unit interval. -/
theorem cantorGapLeft_pos (w : List Bool) : 0 < cantorGapLeft w :=
  (thirdsIFS.mapsTo_wordMap mapsTo_Ioo_thirdsIFS w (by norm_num)).1

/-- No gap of the Cantor set reaches the right end `1` of the unit interval. -/
theorem cantorGapRight_lt_one (w : List Bool) : cantorGapRight w < 1 :=
  (thirdsIFS.mapsTo_wordMap mapsTo_Ioo_thirdsIFS w (by norm_num)).2

/-- The left endpoint of each gap lies in the Cantor set. -/
theorem cantorGapLeft_mem_cantorSet (w : List Bool) : cantorGapLeft w ∈ cantorSet :=
  mapsTo_wordMap_cantorSet w <| by
    rw [cantorSet_eq_union_halves]
    exact Or.inl ⟨1, one_mem_cantorSet, rfl⟩

/-- The right endpoint of each gap lies in the Cantor set. -/
theorem cantorGapRight_mem_cantorSet (w : List Bool) : cantorGapRight w ∈ cantorSet :=
  mapsTo_wordMap_cantorSet w <| by
    rw [cantorSet_eq_union_halves]
    exact Or.inr ⟨0, zero_mem_cantorSet, by norm_num⟩

/-! ### Membership in a gap -/

/-- A point lies in the open gap at `false :: w` exactly when the map of the left third onto the
unit interval sends it to the open gap at `w`. -/
theorem mem_Ioo_cantorGap_false_cons {w : List Bool} {x : ℝ} :
    x ∈ Ioo (cantorGapLeft (false :: w)) (cantorGapRight (false :: w)) ↔
      3 * x ∈ Ioo (cantorGapLeft w) (cantorGapRight w) := by
  rw [cantorGapLeft_false_cons, cantorGapRight_false_cons, mem_Ioo, mem_Ioo,
    div_lt_iff₀' three_pos, lt_div_iff₀' three_pos]

/-- A point lies in the open gap at `true :: w` exactly when the map of the right third onto the
unit interval sends it to the open gap at `w`. -/
theorem mem_Ioo_cantorGap_true_cons {w : List Bool} {x : ℝ} :
    x ∈ Ioo (cantorGapLeft (true :: w)) (cantorGapRight (true :: w)) ↔
      3 * x - 2 ∈ Ioo (cantorGapLeft w) (cantorGapRight w) := by
  rw [cantorGapLeft_true_cons, cantorGapRight_true_cons, mem_Ioo, mem_Ioo,
    div_lt_iff₀' three_pos, lt_div_iff₀' three_pos, lt_sub_iff_add_lt', sub_lt_iff_lt_add']

/-- A point lies in the closed gap at `false :: w` exactly when the map of the left third onto the
unit interval sends it to the closed gap at `w`. -/
theorem mem_Icc_cantorGap_false_cons {w : List Bool} {x : ℝ} :
    x ∈ Icc (cantorGapLeft (false :: w)) (cantorGapRight (false :: w)) ↔
      3 * x ∈ Icc (cantorGapLeft w) (cantorGapRight w) := by
  rw [cantorGapLeft_false_cons, cantorGapRight_false_cons, mem_Icc, mem_Icc,
    div_le_iff₀' three_pos, le_div_iff₀' three_pos]

/-- A point lies in the closed gap at `true :: w` exactly when the map of the right third onto the
unit interval sends it to the closed gap at `w`. -/
theorem mem_Icc_cantorGap_true_cons {w : List Bool} {x : ℝ} :
    x ∈ Icc (cantorGapLeft (true :: w)) (cantorGapRight (true :: w)) ↔
      3 * x - 2 ∈ Icc (cantorGapLeft w) (cantorGapRight w) := by
  rw [cantorGapLeft_true_cons, cantorGapRight_true_cons, mem_Icc, mem_Icc,
    div_le_iff₀' three_pos, le_div_iff₀' three_pos, le_sub_iff_add_le', sub_le_iff_le_add']

/-! ### The gaps are disjoint and exhaust the complement of the Cantor set -/

private lemma Icc_cantorGap_eq_image (w : List Bool) :
    Icc (cantorGapLeft w) (cantorGapRight w) = thirdsIFS.wordMap w '' Icc (1 / 3) (2 / 3) :=
  (((strictMono_wordMap_thirdsIFS w).orderIsoOfSurjective _ <|
    thirdsIFS.wordMap_surjective (fun b y ↦ by
      cases b
      · exact ⟨3 * y, by rw [thirdsIFS_false]; ring⟩
      · exact ⟨3 * y - 2, by rw [thirdsIFS_true]; ring⟩) w).image_Icc _ _).symm

/-- The closed gap at a proper extension of a word is disjoint from the closed gap at the word. -/
private lemma disjoint_Icc_cantorGap_append (v : List Bool) {u : List Bool} (hu : u ≠ []) :
    Disjoint (Icc (cantorGapLeft v) (cantorGapRight v))
      (Icc (cantorGapLeft (v ++ u)) (cantorGapRight (v ++ u))) := by
  rw [Icc_cantorGap_eq_image, Icc_cantorGap_eq_image, IFS.wordMap_append, image_comp,
    ← Icc_cantorGap_eq_image u]
  refine disjoint_image_of_injective (strictMono_wordMap_thirdsIFS v).injective <|
    disjoint_left.2 fun x hx hxu ↦ ?_
  obtain ⟨b, u, rfl⟩ := List.exists_cons_of_ne_nil hu
  have := cantorGapLeft_pos u
  have := cantorGapRight_lt_one u
  cases b
  · linarith [hx.1, (mem_Icc_cantorGap_false_cons.1 hxu).2]
  · linarith [hx.2, (mem_Icc_cantorGap_true_cons.1 hxu).1]

/-- The closures of the gaps of the Cantor set are pairwise disjoint. -/
theorem pairwise_disjoint_Icc_cantorGap :
    Pairwise (Disjoint on fun w ↦ Icc (cantorGapLeft w) (cantorGapRight w)) := by
  intro v w hvw
  by_cases h : v <+: w
  · obtain ⟨u, rfl⟩ := h
    exact disjoint_Icc_cantorGap_append v fun hu ↦ hvw (by rw [hu, List.append_nil])
  by_cases h' : w <+: v
  · obtain ⟨u, rfl⟩ := h'
    exact (disjoint_Icc_cantorGap_append w fun hu ↦ hvw (by rw [hu, List.append_nil])).symm
  have hsub (w : List Bool) :
      Icc (cantorGapLeft w) (cantorGapRight w) ⊆ thirdsIFS.wordMap w '' Ioo 0 1 :=
    (Icc_cantorGap_eq_image w).trans_subset <|
      image_mono (Icc_subset_Ioo (by norm_num) (by norm_num))
  have hlr : Disjoint (thirdsIFS false '' Ioo 0 1) (thirdsIFS true '' Ioo 0 1) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    rw [thirdsIFS_false, thirdsIFS_true] at hxy
    linarith [hx.2, hy.1]
  refine (IFS.disjoint_wordMap_image (fun b ↦ (isSimilarity_thirdsIFS.injective b).injOn)
    mapsTo_Ioo_thirdsIFS ?_ h h').mono (hsub v) (hsub w)
  intro b c hbc
  cases b <;> cases c
  exacts [absurd rfl hbc, hlr, hlr.symm, absurd rfl hbc]

/-- Mathlib's recursion `preCantorSet_succ`, in terms of the maps of the two outer thirds onto the
unit interval. -/
private lemma mem_preCantorSet_succ_iff {n : ℕ} {x : ℝ} : x ∈ preCantorSet (n + 1) ↔
    3 * x ∈ preCantorSet n ∨ 3 * x - 2 ∈ preCantorSet n := by
  rw [preCantorSet_succ, mem_union]
  refine or_congr ⟨?_, fun h ↦ ⟨_, h, by ring⟩⟩ ⟨?_, fun h ↦ ⟨_, h, by ring⟩⟩ <;>
  · rintro ⟨y, hy, rfl⟩
    convert hy using 1
    ring

/-- The gaps removed in the first `n` steps, those at the words of length less than `n`, are
together the complement of the stage `preCantorSet n` in the unit interval. -/
theorem iUnion_Ioo_cantorGap_of_length_lt (n : ℕ) :
    ⋃ (w : List Bool) (_ : w.length < n), Ioo (cantorGapLeft w) (cantorGapRight w) =
      Icc 0 1 \ preCantorSet n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hgap (y : ℝ) : y ∈ Icc 0 1 \ preCantorSet n ↔
        ∃ w : List Bool, w.length < n ∧ y ∈ Ioo (cantorGapLeft w) (cantorGapRight w) := by
      simp only [← ih, mem_iUnion, exists_prop]
    ext x
    -- A gap is the middle third, or it comes from a gap of the previous stage in an outer third.
    trans x ∈ Ioo (1 / 3) (2 / 3) ∨ 3 * x ∈ Icc 0 1 \ preCantorSet n ∨
      3 * x - 2 ∈ Icc 0 1 \ preCantorSet n
    · simp only [mem_iUnion, exists_prop, hgap]
      constructor
      · rintro ⟨_ | ⟨_ | _, w⟩, hw, hx⟩
        · exact .inl (by simpa using hx)
        · exact .inr (.inl ⟨w, by simpa using hw, mem_Ioo_cantorGap_false_cons.1 hx⟩)
        · exact .inr (.inr ⟨w, by simpa using hw, mem_Ioo_cantorGap_true_cons.1 hx⟩)
      · rintro (hx | ⟨w, hw, hx⟩ | ⟨w, hw, hx⟩)
        · exact ⟨[], by simp, by simpa using hx⟩
        · exact ⟨false :: w, by simpa using hw, mem_Ioo_cantorGap_false_cons.2 hx⟩
        · exact ⟨true :: w, by simpa using hw, mem_Ioo_cantorGap_true_cons.2 hx⟩
    · have hl := @preCantorSet_subset_unitInterval n (3 * x)
      have hr := @preCantorSet_subset_unitInterval n (3 * x - 2)
      simp only [mem_sdiff, mem_preCantorSet_succ_iff, mem_Icc, mem_Ioo] at hl hr ⊢
      grind

/-- **The gaps exhaust the complement of the Cantor set**: the open middle thirds removed from the
unit interval are together the complement of the Cantor set in it. -/
theorem iUnion_Ioo_cantorGap :
    ⋃ w, Ioo (cantorGapLeft w) (cantorGapRight w) = Icc 0 1 \ cantorSet := by
  rw [cantorSet, sdiff_iInter]
  simp_rw [← iUnion_Ioo_cantorGap_of_length_lt]
  rw [iUnion_comm]
  refine iUnion_congr fun w ↦ ext fun x ↦ ?_
  simp only [mem_iUnion, exists_prop, exists_and_right]
  exact (and_iff_right ⟨_, w.length.lt_succ_self⟩).symm

/-- A point of a gap does not lie in the Cantor set. -/
theorem notMem_cantorSet_of_mem_Ioo_cantorGap {w : List Bool} {x : ℝ}
    (hx : x ∈ Ioo (cantorGapLeft w) (cantorGapRight w)) : x ∉ cantorSet :=
  (iUnion_Ioo_cantorGap.subset (mem_iUnion_of_mem w hx)).2

/-- Two points are the endpoints of a gap of the Cantor set, for a unique word, exactly when they
are consecutive points of the Cantor set. -/
theorem existsUnique_cantorGap_iff {s t : ℝ} :
    (∃! w, cantorGapLeft w = s ∧ cantorGapRight w = t) ↔
      s ∈ cantorSet ∧ t ∈ cantorSet ∧ s < t ∧ Ioo s t ∩ cantorSet = ∅ := by
  constructor
  · rintro ⟨w, ⟨rfl, rfl⟩, -⟩
    exact ⟨cantorGapLeft_mem_cantorSet w, cantorGapRight_mem_cantorSet w,
      cantorGapLeft_lt_cantorGapRight w,
      disjoint_iff_inter_eq_empty.1 <|
        disjoint_left.2 fun _ ↦ notMem_cantorSet_of_mem_Ioo_cantorGap⟩
  · rintro ⟨hs, ht, hst, hempty⟩
    have hgap {x : ℝ} (hx : x ∈ cantorSet) : x ≤ s ∨ t ≤ x := by
      by_contra! h
      exact (hempty.subset ⟨h, hx⟩).elim
    -- The gap containing a point `x` strictly between `s` and `t` ends at `s` and `t`.
    obtain ⟨x, hsx, hxt⟩ := exists_between hst
    obtain ⟨w, hlx, hxr⟩ := mem_iUnion.1 <| iUnion_Ioo_cantorGap.superset
      ⟨⟨(cantorSet_subset_unitInterval hs).1.trans hsx.le,
        hxt.le.trans (cantorSet_subset_unitInterval ht).2⟩,
        fun hx ↦ (hgap hx).elim hsx.not_ge hxt.not_ge⟩
    have hl : cantorGapLeft w = s :=
      ((hgap (cantorGapLeft_mem_cantorSet w)).resolve_right (hlx.trans hxt).not_ge).antisymm <|
        not_lt.1 fun h ↦ notMem_cantorSet_of_mem_Ioo_cantorGap ⟨h, hsx.trans hxr⟩ hs
    have hr : cantorGapRight w = t :=
      (not_lt.1 fun h ↦ notMem_cantorSet_of_mem_Ioo_cantorGap ⟨hlx.trans hxt, h⟩ ht).antisymm <|
        (hgap (cantorGapRight_mem_cantorSet w)).resolve_left (hsx.trans hxr).not_ge
    refine ⟨w, ⟨hl, hr⟩, fun v ⟨hv, _⟩ ↦ by_contra fun hvw ↦ ?_⟩
    exact (disjoint_left.1 (pairwise_disjoint_Icc_cantorGap hvw)
      (left_mem_Icc.2 (cantorGapLeft_lt_cantorGapRight v).le))
      (hv.trans hl.symm ▸ left_mem_Icc.2 (cantorGapLeft_lt_cantorGapRight w).le)

end TauCeti
