/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Order
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Iterated function systems and their attractors

An iterated function system `F : TauCeti.IFS ι X` on a metric space `X` is a family of maps
`F i : X → X`, indexed by `i : ι`, together with numbers `F.ratio i` in the open interval `(0, 1)`
such that `F i` is Lipschitz with constant `F.ratio i`. The ratio is data: it is a prescribed upper
bound for the Lipschitz constant, not the Lipschitz constant itself. An attractor of `F` is a
nonempty compact set `K` with `⋃ i, F i '' K = K` (`TauCeti.IFS.IsAttractor`). A system restricts
to every set that each of its maps sends into itself (`TauCeti.IFS.restrict`), keeping its ratios.

A word `w = [i₁, …, iₙ]` has the composite `F.wordMap w = F i₁ ∘ ⋯ ∘ F iₙ` (the first letter is
applied last) and the ratio `F.wordRatio w = F.ratio i₁ * ⋯ * F.ratio iₙ`; the empty word has the
identity and the ratio `1`. The composite of a word is Lipschitz with the ratio of the word
(`TauCeti.IFS.lipschitzWith_wordMap`), and the ratio of a word of length `n` is at most
`F.maxRatio ^ n`, where `F.maxRatio` is the supremum of the ratios
(`TauCeti.IFS.wordRatio_le_maxRatio_pow`). A family of nonempty words is itself an iterated function
system, `TauCeti.IFS.wordSystem`, with the composites of the words as maps and the ratios of the
words as ratios.

An attractor is the union of its images under the words of each fixed length
(`TauCeti.IFS.IsAttractor.iUnion_wordMap_image_eq`), and the image of a set under the word `w`
has extended diameter at most `F.wordRatio w` times that of the set
(`TauCeti.IFS.ediam_wordMap_image_le`; `TauCeti.IFS.diam_wordMap_image_le` is the version for the
real-valued diameter of a bounded set). A fixed point of
one of the maps lies in every attractor (`TauCeti.IFS.IsAttractor.mem_of_isFixedPt`), and for
finitely many maps the images of a point of an attractor under all words are dense in it
(`TauCeti.IFS.IsAttractor.closure_range_wordMap`). If the `δ`-thickenings of the images of an
attractor are pairwise disjoint, then a set of extended diameter less than `δ` meets the attractor
inside one image (`TauCeti.IFS.IsAttractor.exists_inter_subset_image`).
A map that semiconjugates the maps of one system to those of another semiconjugates the composites
along words (`TauCeti.IFS.semiconj_wordMap`); if it is continuous and every map of the second system
is reached, it sends attractors to attractors (`TauCeti.IFS.IsAttractor.image`).
An empty index type has no attractor (`TauCeti.IFS.not_isAttractor_of_isEmpty`), and a singleton
is an attractor exactly when its point is fixed by every map
(`TauCeti.IFS.isAttractor_singleton_iff`).

## References

* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747,
  section 3.1.
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, section 2.1.
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal ENNReal

namespace TauCeti

/-- An iterated function system on a metric space `X` indexed by `ι`: a family of maps
`toFun i : X → X`, each Lipschitz with a prescribed constant `ratio i` in the open interval
`(0, 1)`. -/
structure IFS (ι X : Type*) [MetricSpace X] where
  /-- The maps of the system. -/
  toFun : ι → X → X
  /-- The prescribed contraction ratios, upper bounds for the Lipschitz constants of the maps. -/
  ratio : ι → ℝ≥0
  /-- Every ratio is positive. -/
  ratio_pos : ∀ i, 0 < ratio i
  /-- Every ratio is less than one. -/
  ratio_lt_one : ∀ i, ratio i < 1
  /-- Each map is Lipschitz with its prescribed ratio. -/
  lipschitz : ∀ i, LipschitzWith (ratio i) (toFun i)

namespace IFS

variable {ι X : Type*} [MetricSpace X] (F : IFS ι X)

attribute [coe] toFun

/-- An iterated function system is used as the family of its maps. -/
instance : CoeFun (IFS ι X) fun _ ↦ ι → X → X := ⟨toFun⟩

/-- Two iterated function systems with the same maps and the same ratios are equal. -/
@[ext]
theorem ext {F G : IFS ι X} (h : ∀ i, F i = G i) (hr : ∀ i, F.ratio i = G.ratio i) : F = G := by
  cases F
  cases G
  congr
  · exact funext h
  · exact funext hr

/-- Each map of an iterated function system is a contraction with its prescribed ratio. -/
theorem contractingWith (i : ι) : ContractingWith (F.ratio i) (F i) :=
  ⟨F.ratio_lt_one i, F.lipschitz i⟩

/-- Each map of an iterated function system is continuous. -/
protected theorem continuous (i : ι) : Continuous (F i) :=
  (F.lipschitz i).continuous

theorem ratio_ne_zero (i : ι) : F.ratio i ≠ 0 :=
  (F.ratio_pos i).ne'

theorem ratio_le_one (i : ι) : F.ratio i ≤ 1 :=
  (F.ratio_lt_one i).le

/-! ### The largest ratio -/

/-- The largest ratio of an iterated function system: the supremum of the ratios, which is `0` for
an empty index type. -/
noncomputable def maxRatio : ℝ≥0 :=
  ⨆ i, F.ratio i

theorem bddAbove_range_ratio : BddAbove (range F.ratio) :=
  ⟨1, forall_mem_range.2 F.ratio_le_one⟩

theorem ratio_le_maxRatio (i : ι) : F.ratio i ≤ F.maxRatio :=
  le_ciSup F.bddAbove_range_ratio i

theorem maxRatio_le_iff {c : ℝ≥0} : F.maxRatio ≤ c ↔ ∀ i, F.ratio i ≤ c :=
  ciSup_le_iff' F.bddAbove_range_ratio

theorem maxRatio_le_one : F.maxRatio ≤ 1 :=
  F.maxRatio_le_iff.2 F.ratio_le_one

theorem maxRatio_pos [Nonempty ι] : 0 < F.maxRatio :=
  (F.ratio_pos (Classical.arbitrary ι)).trans_le (F.ratio_le_maxRatio _)

theorem maxRatio_eq_zero [IsEmpty ι] : F.maxRatio = 0 := by
  simp [maxRatio]

/-- For a finite index type the largest ratio is less than one; this fails for infinitely many
ratios accumulating at `1`. -/
theorem maxRatio_lt_one [Finite ι] : F.maxRatio < 1 := by
  cases isEmpty_or_nonempty ι
  · simp [F.maxRatio_eq_zero]
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := F.ratio)
    rw [maxRatio, ← hi]
    exact F.ratio_lt_one i

/-- For finitely many maps, `F.maxRatio ^ n * c` tends to `0`. -/
theorem tendsto_maxRatio_pow_mul [Finite ι] (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (F.maxRatio : ℝ) ^ n * c) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one F.maxRatio.coe_nonneg
    (by exact_mod_cast F.maxRatio_lt_one)).mul_const c

/-- For finitely many maps, the least ratio is positive. -/
theorem iInf_ratio_pos [Finite ι] [Nonempty ι] : 0 < ⨅ i, F.ratio i :=
  Finite.lt_ciInf_iff.2 F.ratio_pos

/-! ### Words -/

/-- The composite `F i₁ ∘ ⋯ ∘ F iₙ` of the maps along the word `w = [i₁, …, iₙ]`; the first letter
is applied last, and the empty word gives the identity. -/
def wordMap (w : List ι) : X → X :=
  w.foldr (fun i g ↦ F i ∘ g) id

/-- The ratio `F.ratio i₁ * ⋯ * F.ratio iₙ` of the word `w = [i₁, …, iₙ]`; the empty word has ratio
`1`. -/
def wordRatio (w : List ι) : ℝ≥0 :=
  (w.map F.ratio).prod

@[simp]
theorem wordMap_nil : F.wordMap [] = id :=
  (rfl)

@[simp]
theorem wordMap_cons (i : ι) (w : List ι) : F.wordMap (i :: w) = F i ∘ F.wordMap w :=
  (rfl)

@[simp]
theorem wordMap_append (v w : List ι) : F.wordMap (v ++ w) = F.wordMap v ∘ F.wordMap w := by
  induction v with
  | nil => simp
  | cons i v ih => simp [ih, comp_assoc]

/-- Splitting a word after `m` letters splits its composite. -/
theorem wordMap_take_wordMap_drop (m : ℕ) (w : List ι) (x : X) :
    F.wordMap (w.take m) (F.wordMap (w.drop m) x) = F.wordMap w x := by
  rw [← Function.comp_apply (f := F.wordMap _), ← wordMap_append, List.take_append_drop]

/-- A set preserved by every map of the system is preserved by every word. -/
theorem mapsTo_wordMap {s : Set X} (hs : ∀ i, MapsTo (F i) s s) (w : List ι) :
    MapsTo (F.wordMap w) s s := by
  induction w with
  | nil => rw [wordMap_nil]; exact mapsTo_id _
  | cons i w ih => rw [wordMap_cons]; exact (hs i).comp ih

/-- If every map of the system is injective, so is the composite along every word. -/
theorem wordMap_injective (hF : ∀ i, Injective (F i)) (w : List ι) : Injective (F.wordMap w) := by
  induction w with
  | nil => exact injective_id
  | cons i w ih => rw [wordMap_cons]; exact (hF i).comp ih

/-- If every map of the system is surjective, so is the composite along every word. -/
theorem wordMap_surjective (hF : ∀ i, Surjective (F i)) (w : List ι) :
    Surjective (F.wordMap w) := by
  induction w with
  | nil => exact surjective_id
  | cons i w ih => rw [wordMap_cons]; exact (hF i).comp ih

/-- If `σ` semiconjugates each map `F i` to `G (π i)`, then it semiconjugates the composite of `F`
along a word `w` to that of `G` along the word `π w`. -/
theorem semiconj_wordMap {κ Y : Type*} [MetricSpace Y] {G : IFS κ Y} {σ : X → Y} {π : ι → κ}
    (h : ∀ i, Semiconj σ (F i) (G (π i))) (w : List ι) :
    Semiconj σ (F.wordMap w) (G.wordMap (w.map π)) := by
  induction w with
  | nil => exact Semiconj.id_right
  | cons i w ih => simpa only [List.map_cons, wordMap_cons] using (h i).comp_right ih

/-- A fixed point of a map is fixed by every constant word in that map. -/
theorem isFixedPt_wordMap_replicate {i : ι} {x : X} (hx : IsFixedPt (F i) x) (m : ℕ) :
    IsFixedPt (F.wordMap (List.replicate m i)) x := by
  induction m with
  | zero => simp [IsFixedPt]
  | succ m ih =>
    rw [List.replicate_succ, wordMap_cons]
    exact hx.comp ih

@[simp]
theorem wordRatio_nil : F.wordRatio [] = 1 :=
  (rfl)

@[simp]
theorem wordRatio_cons (i : ι) (w : List ι) : F.wordRatio (i :: w) = F.ratio i * F.wordRatio w :=
  List.prod_cons

@[simp]
theorem wordRatio_append (v w : List ι) : F.wordRatio (v ++ w) = F.wordRatio v * F.wordRatio w := by
  simp [wordRatio]

/-- The ratio of the word `[v 0, …, v (n - 1)]` is the product of the ratios of its letters. -/
@[simp]
theorem wordRatio_ofFn {n : ℕ} (v : Fin n → ι) :
    F.wordRatio (List.ofFn v) = ∏ k, F.ratio (v k) := by
  simp [wordRatio, List.map_ofFn, List.prod_ofFn]

theorem wordRatio_pos (w : List ι) : 0 < F.wordRatio w := by
  induction w with
  | nil => simp
  | cons i w ih => simpa using mul_pos (F.ratio_pos i) ih

theorem wordRatio_le_one (w : List ι) : F.wordRatio w ≤ 1 := by
  induction w with
  | nil => simp
  | cons i w ih => simpa using mul_le_one (F.ratio_le_one i) ih

/-- The ratio of a nonempty word is less than one. -/
theorem wordRatio_lt_one {w : List ι} (hw : w ≠ []) : F.wordRatio w < 1 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons i w =>
    rw [wordRatio_cons]
    exact mul_lt_one_of_lt_of_le (F.ratio_lt_one i) (F.wordRatio_le_one w)

/-- The ratio of a word of length `n` is at most the `n`-th power of the largest ratio. -/
theorem wordRatio_le_maxRatio_pow (w : List ι) : F.wordRatio w ≤ F.maxRatio ^ w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simpa [pow_succ'] using mul_le_mul' (F.ratio_le_maxRatio i) ih

/-- The ratio of a word is at most that of each of its prefixes. -/
theorem wordRatio_le_of_prefix {v w : List ι} (h : v <+: w) : F.wordRatio w ≤ F.wordRatio v := by
  obtain ⟨u, rfl⟩ := h
  rw [wordRatio_append]
  exact mul_le_of_le_one_right' (F.wordRatio_le_one u)

/-- The composite of the maps along a word is Lipschitz with the ratio of the word. -/
theorem lipschitzWith_wordMap (w : List ι) : LipschitzWith (F.wordRatio w) (F.wordMap w) := by
  induction w with
  | nil => simpa using LipschitzWith.id
  | cons i w ih => simpa using (F.lipschitz i).comp ih

/-- The image of a set under the composite of a word has extended diameter at most the ratio of
the word times the extended diameter of the set. -/
theorem ediam_wordMap_image_le (w : List ι) (s : Set X) :
    ediam (F.wordMap w '' s) ≤ F.wordRatio w * ediam s :=
  (F.lipschitzWith_wordMap w).ediam_image_le s

/-- The image of a bounded set under the composite of a word has diameter at most the ratio of the
word times the diameter of the set. -/
theorem diam_wordMap_image_le (w : List ι) {s : Set X} (hs : Bornology.IsBounded s) :
    diam (F.wordMap w '' s) ≤ F.wordRatio w * diam s :=
  (F.lipschitzWith_wordMap w).diam_image_le s hs

/-! ### The system of a family of words -/

/-- The iterated function system of a family `u` of nonempty words: its maps are the composites
`F.wordMap (u k)`, with the ratios `F.wordRatio (u k)`. -/
def wordSystem {κ : Type*} (u : κ → List ι) (hu : ∀ k, u k ≠ []) : IFS κ X where
  toFun k := F.wordMap (u k)
  ratio k := F.wordRatio (u k)
  ratio_pos k := F.wordRatio_pos (u k)
  ratio_lt_one k := F.wordRatio_lt_one (hu k)
  lipschitz k := F.lipschitzWith_wordMap (u k)

@[simp]
theorem wordSystem_apply {κ : Type*} (u : κ → List ι) (hu : ∀ k, u k ≠ []) (k : κ) :
    F.wordSystem u hu k = F.wordMap (u k) :=
  (rfl)

@[simp]
theorem wordSystem_ratio {κ : Type*} (u : κ → List ι) (hu : ∀ k, u k ≠ []) (k : κ) :
    (F.wordSystem u hu).ratio k = F.wordRatio (u k) :=
  (rfl)

/-- The composite of the system of a family of words along the word `l` is the composite of the
original system along the concatenation of the words `u k`, for the letters `k` of `l`. -/
@[simp]
theorem wordMap_wordSystem {κ : Type*} (u : κ → List ι) (hu : ∀ k, u k ≠ []) (l : List κ) :
    (F.wordSystem u hu).wordMap l = F.wordMap (l.flatMap u) := by
  induction l with
  | nil => simp
  | cons k l ih => rw [wordMap_cons, ih, wordSystem_apply, List.flatMap_cons, wordMap_append]

/-- The ratio of the word `l` in the system of a family of words is the ratio, in the original
system, of the concatenation of the words `u k`, for the letters `k` of `l`. -/
@[simp]
theorem wordRatio_wordSystem {κ : Type*} (u : κ → List ι) (hu : ∀ k, u k ≠ []) (l : List κ) :
    (F.wordSystem u hu).wordRatio l = F.wordRatio (l.flatMap u) := by
  induction l with
  | nil => simp
  | cons k l ih => simp [ih]

/-! ### Restriction to an invariant set -/

/-- The restriction of an iterated function system to a set `s` that every map sends into itself:
the system on the subtype `s` with the restricted maps and the same ratios. -/
def restrict (s : Set X) (hs : ∀ i, MapsTo (F i) s s) : IFS ι s where
  toFun i := (hs i).restrict
  ratio := F.ratio
  ratio_pos := F.ratio_pos
  ratio_lt_one := F.ratio_lt_one
  lipschitz i := ((F.lipschitz i).comp (LipschitzWith.subtypeVal s)).subtype_mk _ |>.weaken
    (by simp)

@[simp]
theorem coe_restrict_apply (s : Set X) (hs : ∀ i, MapsTo (F i) s s) (i : ι) (x : s) :
    (F.restrict s hs i x : X) = F i x :=
  (rfl)

@[simp]
theorem ratio_restrict (s : Set X) (hs : ∀ i, MapsTo (F i) s s) :
    (F.restrict s hs).ratio = F.ratio :=
  (rfl)

@[simp]
theorem wordRatio_restrict (s : Set X) (hs : ∀ i, MapsTo (F i) s s) :
    (F.restrict s hs).wordRatio = F.wordRatio :=
  (rfl)

@[simp]
theorem maxRatio_restrict (s : Set X) (hs : ∀ i, MapsTo (F i) s s) :
    (F.restrict s hs).maxRatio = F.maxRatio :=
  (rfl)

@[simp]
theorem coe_wordMap_restrict (s : Set X) (hs : ∀ i, MapsTo (F i) s s) (w : List ι) (x : s) :
    ((F.restrict s hs).wordMap w x : X) = F.wordMap w x := by
  induction w with
  | nil => simp
  | cons i w ih => simp [ih]

/-! ### Attractors -/

/-- An attractor of an iterated function system `F` is a nonempty compact set `K` equal to the
union `⋃ i, F i '' K` of its images under the maps of the system. -/
structure IsAttractor (K : Set X) : Prop where
  /-- An attractor is compact. -/
  isCompact : IsCompact K
  /-- An attractor is nonempty. -/
  nonempty : K.Nonempty
  /-- An attractor is the union of its images under the maps of the system. -/
  iUnion_image_eq : ⋃ i, F i '' K = K

variable {F} {K : Set X}

theorem isAttractor_iff : F.IsAttractor K ↔ IsCompact K ∧ K.Nonempty ∧ ⋃ i, F i '' K = K :=
  ⟨fun h ↦ ⟨h.isCompact, h.nonempty, h.iUnion_image_eq⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

namespace IsAttractor

/-- An iterated function system with an attractor has a nonempty index type. -/
theorem nonempty_index (hK : F.IsAttractor K) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hK.iUnion_image_eq
  rw [iUnion_of_empty] at this
  exact hK.nonempty.ne_empty this.symm

theorem image_subset (hK : F.IsAttractor K) (i : ι) : F i '' K ⊆ K := by
  conv_rhs => rw [← hK.iUnion_image_eq]
  exact subset_iUnion (fun i ↦ F i '' K) i

theorem mapsTo (hK : F.IsAttractor K) (i : ι) : MapsTo (F i) K K :=
  mapsTo_iff_image_subset.2 (hK.image_subset i)

/-- Let `σ` semiconjugate each map `F i` to `G (π i)`, where `π` is surjective. If `σ` is continuous
on an attractor `K` of `F`, then `σ '' K` is an attractor of `G`. -/
protected theorem image {κ Y : Type*} [MetricSpace Y] {G : IFS κ Y} {σ : X → Y} {π : ι → κ}
    (hK : F.IsAttractor K) (hσ : ContinuousOn σ K) (hπ : Surjective π)
    (h : ∀ i, Semiconj σ (F i) (G (π i))) : G.IsAttractor (σ '' K) where
  isCompact := hK.isCompact.image_of_continuousOn hσ
  nonempty := hK.nonempty.image σ
  iUnion_image_eq := by
    conv_rhs => rw [← hK.iUnion_image_eq, image_iUnion]
    rw [← hπ.iUnion_comp]
    exact iUnion_congr fun i ↦ ((h i).set_image K).symm

/-- If the `δ`-thickenings of the images `F i '' K` of an attractor `K` are pairwise disjoint,
then every set of extended diameter less than `δ` meets `K` inside one image `F i '' K`. -/
theorem exists_inter_subset_image (hK : F.IsAttractor K) {δ : ℝ}
    (hδ : Pairwise fun i j ↦ Disjoint (thickening δ (F i '' K)) (thickening δ (F j '' K)))
    {t : Set X} (ht : ediam t < ENNReal.ofReal δ) : ∃ i, t ∩ K ⊆ F i '' K := by
  have hδ₀ : 0 < δ := ENNReal.ofReal_pos.1 (pos_of_gt ht)
  have hmem (y : X) (hy : y ∈ K) : ∃ i, y ∈ F i '' K := mem_iUnion.1 (hK.iUnion_image_eq.ge hy)
  rcases (t ∩ K).eq_empty_or_nonempty with h | ⟨x, hxt, hxK⟩
  · obtain ⟨i⟩ := hK.nonempty_index
    exact ⟨i, by simp [h]⟩
  obtain ⟨i, hxi⟩ := hmem x hxK
  refine ⟨i, fun y ⟨hyt, hyK⟩ ↦ ?_⟩
  obtain ⟨j, hyj⟩ := hmem y hyK
  obtain rfl | hji := eq_or_ne j i
  · exact hyj
  exact (disjoint_left.1 (hδ hji) (self_subset_thickening hδ₀ _ hyj)
    ((mem_thickening_iff_exists_edist_lt _ y).2
      ⟨x, hxi, (edist_le_ediam_of_mem hyt hxt).trans_lt ht⟩)).elim

/-- The image of an attractor under any word is contained in the attractor. -/
theorem wordMap_image_subset (hK : F.IsAttractor K) (w : List ι) : F.wordMap w '' K ⊆ K :=
  (F.mapsTo_wordMap hK.mapsTo w).image_subset

/-- If the images of an attractor under a family of nonempty words cover it, then it is an attractor
of the system of these words. -/
protected theorem wordSystem {κ : Type*} (hK : F.IsAttractor K) {u : κ → List ι}
    (hu : ∀ k, u k ≠ []) (hcover : K ⊆ ⋃ k, F.wordMap (u k) '' K) :
    (F.wordSystem u hu).IsAttractor K where
  isCompact := hK.isCompact
  nonempty := hK.nonempty
  iUnion_image_eq := (iUnion_subset fun k ↦ hK.wordMap_image_subset (u k)).antisymm hcover

/-- An attractor lies in every nonempty closed set preserved by all maps of the system. -/
theorem subset_of_isClosed (hK : F.IsAttractor K) {s : Set X} (hs : IsClosed s)
    (hne : s.Nonempty) (hinv : ∀ i, MapsTo (F i) s s) : K ⊆ s := by
  -- A positive maximum distance to `s` would strictly decrease from a preimage.
  obtain ⟨x, hx, hmax⟩ := hK.isCompact.exists_isMaxOn hK.nonempty
    (continuous_infDist_pt s).continuousOn
  obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 (hK.iUnion_image_eq.ge hx)
  intro z hz
  by_contra hzs
  have hpos := ((hs.notMem_iff_infDist_pos hne).1 hzs).trans_le (hmax hz)
  have hlt : (F.ratio i : ℝ) < 1 := by exact_mod_cast F.ratio_lt_one i
  exact (lt_irrefl (infDist (F i y) s)) <| calc
    infDist (F i y) s ≤ F.ratio i * infDist y s :=
      (F.lipschitz i).infDist_le_mul_infDist_of_mapsTo (hinv i) hne y
    _ ≤ F.ratio i * infDist (F i y) s := mul_le_mul_of_nonneg_left (hmax hy) (F.ratio i).coe_nonneg
    _ < infDist (F i y) s := mul_lt_of_lt_one_left hpos hlt

/-- Every point of an attractor lies in the image of the attractor under some word of each given
length. -/
theorem exists_mem_wordMap_image (hK : F.IsAttractor K) {x : X} (hx : x ∈ K) (n : ℕ) :
    ∃ w : List ι, w.length = n ∧ x ∈ F.wordMap w '' K := by
  induction n generalizing x with
  | zero => exact ⟨[], rfl, by simpa using hx⟩
  | succ n ih =>
    rw [← hK.iUnion_image_eq, mem_iUnion] at hx
    obtain ⟨i, y, hy, rfl⟩ := hx
    obtain ⟨w, hw, hyw⟩ := ih hy
    refine ⟨i :: w, by simp [hw], ?_⟩
    rw [wordMap_cons, image_comp]
    exact mem_image_of_mem _ hyw

/-- An attractor is the union of its images under the words of each fixed length
(Hutchinson 1981, 3.1(1)). -/
theorem iUnion_wordMap_image_eq (hK : F.IsAttractor K) (n : ℕ) :
    ⋃ (w : List ι) (_ : w.length = n), F.wordMap w '' K = K := by
  refine (iUnion₂_subset fun w _ ↦ hK.wordMap_image_subset w).antisymm fun x hx ↦ ?_
  obtain ⟨w, hw, hxw⟩ := hK.exists_mem_wordMap_image hx n
  exact mem_iUnion₂.2 ⟨w, hw, hxw⟩

/-- The image of an attractor under a word has diameter at most the ratio of the word times the
diameter of the attractor (Hutchinson 1981, 3.1(1)). -/
theorem diam_wordMap_image_le (hK : F.IsAttractor K) (w : List ι) :
    diam (F.wordMap w '' K) ≤ F.wordRatio w * diam K :=
  F.diam_wordMap_image_le w hK.isCompact.isBounded

/-- A fixed point of one of the maps of the system lies in every attractor. -/
theorem mem_of_isFixedPt (hK : F.IsAttractor K) {i : ι} {x : X} (hx : IsFixedPt (F i) x) :
    x ∈ K := by
  obtain ⟨y, hy⟩ := hK.nonempty
  obtain ⟨z, hzK, hz, -⟩ := ContractingWith.exists_fixedPoint' hK.isCompact.isComplete
    (hK.mapsTo i) ((F.contractingWith i).restrict _) hy (edist_ne_top _ _)
  exact (F.contractingWith i).fixedPoint_unique' hx hz ▸ hzK

/-- For finitely many maps, the images of any point `p` of an attractor under all words are dense in
the attractor. This is a consequence of Hutchinson 1981, 3.1(3)(viii), for the set `{p}`. -/
theorem closure_range_wordMap [Finite ι] (hK : F.IsAttractor K) {p : X} (hp : p ∈ K) :
    closure (range fun w : List ι ↦ F.wordMap w p) = K := by
  refine (closure_minimal (range_subset_iff.2 fun w ↦ hK.wordMap_image_subset w
    (mem_image_of_mem _ hp)) hK.isCompact.isClosed).antisymm fun x hx ↦ ?_
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := ((F.tendsto_maxRatio_pow_mul (diam K)).eventually (gt_mem_nhds hε)).exists
  obtain ⟨w, rfl, z, hz, rfl⟩ := hK.exists_mem_wordMap_image hx n
  refine ⟨_, mem_range_self w, lt_of_le_of_lt ?_ hn⟩
  calc dist (F.wordMap w z) (F.wordMap w p) ≤ F.wordRatio w * dist z p :=
        (F.lipschitzWith_wordMap w).dist_le_mul z p
    _ ≤ (F.maxRatio : ℝ) ^ w.length * diam K := by
        gcongr
        · exact_mod_cast F.wordRatio_le_maxRatio_pow w
        · exact dist_le_diam_of_mem hK.isCompact.isBounded hz hp

end IsAttractor

/-- For an empty index type the union of the images is empty, so there is no attractor. -/
theorem not_isAttractor_of_isEmpty [IsEmpty ι] (F : IFS ι X) (K : Set X) : ¬ F.IsAttractor K :=
  fun hK ↦ have := hK.nonempty_index; not_isEmpty_of_nonempty ι ‹_›

/-- For a nonempty index type, a singleton `{x}` is an attractor exactly when `x` is a fixed point
of every map of the system. -/
theorem isAttractor_singleton_iff [Nonempty ι] {x : X} :
    F.IsAttractor {x} ↔ ∀ i, F i x = x := by
  simp only [isAttractor_iff, isCompact_singleton, singleton_nonempty, image_singleton,
    iUnion_singleton_eq_range, true_and, Set.ext_iff, mem_range, mem_singleton_iff]
  refine ⟨fun h i ↦ (h (F i x)).1 ⟨i, rfl⟩, fun h y ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    exact h i
  · rintro rfl
    exact ⟨Classical.arbitrary ι, h _⟩

end IFS

end TauCeti
