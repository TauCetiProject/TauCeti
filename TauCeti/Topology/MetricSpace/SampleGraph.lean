/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Topology.MetricSpace.Length
import TauCeti.Topology.MetricSpace.TourLength

/-!
# Graph approximation of geodesic distances

Let `S` be a sample of points of a space `M` and `ι : M → E` a map into a pseudometric space.
In a normed group, `dist_eq_norm` gives the usual step length `‖ι u - ι v‖`.
The Isomap estimate `sampleGraphEDist ι S ε a b` is the infimum of walk lengths from `a` to `b`
with each step of embedded length at most `ε`. Only interior vertices must belong to `S`.
The endpoints may lie outside the sample.

If a geodesic segment joins `a` to `b`, `ι` is `1`-Lipschitz and `S` is a
`δ`-net of `M` with `4 δ ≤ ε` and `0 < ε`, then the graph distance is at most
`(1 + 4 δ / ε) d(a, b)`. If `d(x, y) ≤ C d(ι x, ι y)` whenever `d(ι x, ι y) ≤ ε`, with `C > 0`,
then `d(a, b)` is at most `C` times the graph distance; on a geodesic space, with `ι`
`1`-Lipschitz and `0 < ε`, the condition cannot hold with `C ≤ 0` unless `d(a, b) = 0`.

## Main definitions

* `TauCeti.walkLength ι a b l`: the length of the walk `a, l₀, …, lₘ, b`, measured by `ι`.
* `TauCeti.sampleGraphEDist ι S ε a b`: the infimum of the lengths of the walks from `a` to `b`
  with interior vertices in `S` and every step of embedded length at most `ε`; `∞` if there is
  none.

## Main results

* `TauCeti.walkLength_def`, `TauCeti.walkLength_nil`, `TauCeti.walkLength_cons`,
  `TauCeti.walkLength_nonneg`: the defining formula, the recursion and nonnegativity of the walk
  length.
* `TauCeti.sampleGraphEDist_def`, `TauCeti.le_sampleGraphEDist_iff`,
  `TauCeti.sampleGraphEDist_le_ofReal_walkLength`: the graph distance as an infimum over
  admissible walks.
* `TauCeti.sampleGraphEDist_le_ofReal_sum`: a discrete path `p 0, …, p (n + 1)` with interior
  points in `S` and steps of embedded length at most `ε` bounds the graph distance by its length.
* `TauCeti.dist_le_mul_walkLength`, `LT.lt.ofReal_dist_le_mul_sampleGraphEDist`: the lower
  bound under a local chord–arc condition.
* `LipschitzWith.sampleGraphEDist_le_ofReal_of_dist_le`: the graph distance along a path that stays
  within `δ` of a path with steps at most `h`.
* `LipschitzWith.sampleGraphEDist_le_ofReal_mul_dist`: the upper bound along a segment for
  a `δ`-net. Supply `IsGeodesicSpace.exists_isGeodesicSegment a b` in a geodesic space.
* `LipschitzWith.sampleGraphEDist_bounds`: both bounds together.

## References

* M. Bernstein, V. de Silva, J. C. Langford and J. B. Tenenbaum, *Graph approximations to
  geodesics on embedded manifolds*, 2000.
* J. Wang, *Geometric Structure of High-Dimensional Data and Dimensionality Reduction*,
  Springer, 2012, Theorem 8.2, p. 176.
-/

public section

noncomputable section

open Finset
open scoped ENNReal

namespace TauCeti

variable {M E : Type*} [PseudoMetricSpace E]

/-! ### Walks and the sample graph distance -/

/-- The length of the walk `a, l₀, …, lₘ, b`, measured by the distances of the images under
`ι` of consecutive points. -/
def walkLength (ι : M → E) (a b : M) (l : List M) : ℝ :=
  (((a :: l).zip (l ++ [b])).map fun p ↦ dist (ι p.1) (ι p.2)).sum

/-- The defining formula of `walkLength`. -/
theorem walkLength_def (ι : M → E) (a b : M) (l : List M) :
    walkLength ι a b l = (((a :: l).zip (l ++ [b])).map fun p ↦ dist (ι p.1) (ι p.2)).sum := (rfl)

/-- The walk without interior points is the single step from `a` to `b`. -/
@[simp]
theorem walkLength_nil (ι : M → E) (a b : M) : walkLength ι a b [] = dist (ι a) (ι b) := by
  simp [walkLength_def]

/-- The walk `a, c, l₀, …, b` is the step from `a` to `c` followed by the walk `c, l₀, …, b`. -/
@[simp]
theorem walkLength_cons (ι : M → E) (a b c : M) (l : List M) :
    walkLength ι a b (c :: l) = dist (ι a) (ι c) + walkLength ι c b l := by
  simp [walkLength_def]

/-- Joining two walks at a common endpoint adds their lengths. -/
@[simp]
theorem walkLength_append_cons (ι : M → E) (a b c : M) (l r : List M) :
    walkLength ι a b (l ++ c :: r) = walkLength ι a c l + walkLength ι c b r := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [ih, add_assoc]

/-- Reversing a walk preserves its length. -/
@[simp]
theorem walkLength_reverse (ι : M → E) (a b : M) (l : List M) :
    walkLength ι b a l.reverse = walkLength ι a b l := by
  induction l generalizing a with
  | nil => simp [dist_comm]
  | cons x l ih => simp [ih, dist_comm, add_comm]

/-- The embedded chord between the endpoints is no longer than any walk joining them. -/
theorem dist_le_walkLength (ι : M → E) (a b : M) (l : List M) :
    dist (ι a) (ι b) ≤ walkLength ι a b l := by
  rw [walkLength_def, List.map_zip_eq_zipWith]
  unfold Function.curry
  rw [← List.zipWith_map (f := dist) (g := ι) (h := ι)]
  simpa using (List.nil_sublist (l.map ι)).sum_zipWith_dist_le (ι a) (ι b)

/-- The length of a walk is nonnegative. -/
@[simp]
theorem walkLength_nonneg (ι : M → E) (a b : M) (l : List M) : 0 ≤ walkLength ι a b l :=
  dist_nonneg.trans (dist_le_walkLength ι a b l)

/-- The infimum of embedded lengths of walks from `a` to `b` with each embedded step at most
`ε`. Only the interior vertices must belong to `S`. The infimum is `∞` if no such walk exists. -/
def sampleGraphEDist (ι : M → E) (S : Set M) (ε : ℝ) (a b : M) : ℝ≥0∞ :=
  ⨅ (l : List M) (_ : (∀ u ∈ l, u ∈ S) ∧
      List.IsChain (fun u v ↦ dist (ι u) (ι v) ≤ ε) (a :: l ++ [b])),
    ENNReal.ofReal (walkLength ι a b l)

/-- The defining formula of `sampleGraphEDist`. -/
theorem sampleGraphEDist_def (ι : M → E) (S : Set M) (ε : ℝ) (a b : M) :
    sampleGraphEDist ι S ε a b = ⨅ (l : List M) (_ : (∀ u ∈ l, u ∈ S) ∧
      List.IsChain (fun u v ↦ dist (ι u) (ι v) ≤ ε) (a :: l ++ [b])),
        ENNReal.ofReal (walkLength ι a b l) := (rfl)

/-- A lower bound for the sample graph distance is a lower bound for the length of every
admissible walk. -/
theorem le_sampleGraphEDist_iff {ι : M → E} {S : Set M} {ε : ℝ} {a b : M} {c : ℝ≥0∞} :
    c ≤ sampleGraphEDist ι S ε a b ↔ ∀ l : List M, (∀ u ∈ l, u ∈ S) →
      List.IsChain (fun u v ↦ dist (ι u) (ι v) ≤ ε) (a :: l ++ [b]) →
        c ≤ ENNReal.ofReal (walkLength ι a b l) := by
  simp only [sampleGraphEDist_def, le_iInf_iff, and_imp]

/-- A strict upper bound on the graph distance is witnessed by an admissible walk. -/
theorem sampleGraphEDist_lt_iff {ι : M → E} {S : Set M} {ε : ℝ} {a b : M} {c : ℝ≥0∞} :
    sampleGraphEDist ι S ε a b < c ↔ ∃ l : List M, (∀ u ∈ l, u ∈ S) ∧
      List.IsChain (fun u v ↦ dist (ι u) (ι v) ≤ ε) (a :: l ++ [b]) ∧
        ENNReal.ofReal (walkLength ι a b l) < c := by
  simp only [sampleGraphEDist_def, iInf_lt_iff, exists_prop, and_assoc]

/-- The sample graph distance is at most the length of every admissible walk. -/
theorem sampleGraphEDist_le_ofReal_walkLength {ι : M → E} {S : Set M} {ε : ℝ} {a b : M}
    {l : List M} (hl : ∀ u ∈ l, u ∈ S)
    (hchain : List.IsChain (fun u v ↦ dist (ι u) (ι v) ≤ ε) (a :: l ++ [b])) :
    sampleGraphEDist ι S ε a b ≤ ENNReal.ofReal (walkLength ι a b l) :=
  iInf₂_le l ⟨hl, hchain⟩

/-- The graph distance is infinite exactly when there is no admissible walk. -/
theorem sampleGraphEDist_eq_top_iff {ι : M → E} {S : Set M} {ε : ℝ} {a b : M} :
    sampleGraphEDist ι S ε a b = ∞ ↔ ¬ ∃ l : List M, (∀ u ∈ l, u ∈ S) ∧
      List.IsChain (fun u v ↦ dist (ι u) (ι v) ≤ ε) (a :: l ++ [b]) := by
  simp [sampleGraphEDist_def, iInf_eq_top]

/-- Enlarging the sample and increasing the step bound can only shorten the distance. -/
theorem sampleGraphEDist_le_of_subset_of_le (ι : M → E) {S T : Set M} {ε ε' : ℝ}
    (hST : S ⊆ T) (hε : ε ≤ ε') (a b : M) :
    sampleGraphEDist ι T ε' a b ≤ sampleGraphEDist ι S ε a b := by
  refine le_sampleGraphEDist_iff.2 fun l hl h ↦ ?_
  exact sampleGraphEDist_le_ofReal_walkLength (fun u hu ↦ hST (hl u hu))
    (h.imp fun _ _ huv ↦ huv.trans hε)

/-- Reversing admissible walks exchanges the endpoints of the graph distance. -/
theorem sampleGraphEDist_comm (ι : M → E) (S : Set M) (ε : ℝ) (a b : M) :
    sampleGraphEDist ι S ε a b = sampleGraphEDist ι S ε b a := by
  suffices ∀ x y, sampleGraphEDist ι S ε x y ≤ sampleGraphEDist ι S ε y x from
    le_antisymm (this a b) (this b a)
  intro x y
  refine le_sampleGraphEDist_iff.2 fun l hl h ↦ ?_
  rw [← walkLength_reverse]
  refine sampleGraphEDist_le_ofReal_walkLength (fun u hu ↦ hl u (List.mem_reverse.mp hu)) ?_
  have hr : List.IsChain (fun u v ↦ dist (ι u) (ι v) ≤ ε) (y :: l ++ [x]).reverse :=
    List.isChain_reverse.mpr (h.imp fun u v huv ↦ by rwa [dist_comm])
  simpa using hr

/-- The graph distance satisfies the triangle inequality through a sampled vertex. -/
theorem sampleGraphEDist_triangle (ι : M → E) {S : Set M} (ε : ℝ) (a b : M) {c : M}
    (hc : c ∈ S) :
    sampleGraphEDist ι S ε a b ≤ sampleGraphEDist ι S ε a c + sampleGraphEDist ι S ε c b := by
  conv_rhs =>
    simp only [sampleGraphEDist_def, ENNReal.iInf_add]
    simp only [ENNReal.add_iInf]
  simp only [le_iInf_iff, and_imp]
  intro l hl h r hr k
  rw [← ENNReal.ofReal_add (walkLength_nonneg ι a c l) (walkLength_nonneg ι c b r),
    ← walkLength_append_cons]
  apply sampleGraphEDist_le_ofReal_walkLength
  · simp only [List.forall_mem_append, List.forall_mem_cons]
    exact ⟨hl, hc, hr⟩
  · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      h.append_overlap (l₃ := r ++ [b]) k (by simp)

/-- The embedded chord is a lower bound even when no admissible walk exists. -/
theorem ofReal_dist_le_sampleGraphEDist (ι : M → E) (S : Set M) (ε : ℝ) (a b : M) :
    ENNReal.ofReal (dist (ι a) (ι b)) ≤ sampleGraphEDist ι S ε a b :=
  le_sampleGraphEDist_iff.2 fun l _ _ ↦ ENNReal.ofReal_le_ofReal (dist_le_walkLength ι a b l)

/-- An admissible direct edge realizes the graph distance, regardless of the sample. -/
theorem _root_.Set.sampleGraphEDist_eq_of_dist_le {ι : M → E} {ε : ℝ} {a b : M}
    (S : Set M) (hab : dist (ι a) (ι b) ≤ ε) :
    sampleGraphEDist ι S ε a b = ENNReal.ofReal (dist (ι a) (ι b)) := by
  apply le_antisymm
  · rw [← walkLength_nil]
    exact sampleGraphEDist_le_ofReal_walkLength (by simp) (by simpa using hab)
  · exact ofReal_dist_le_sampleGraphEDist ι S ε a b

/-- At nonnegative radius, the graph distance from any point to itself vanishes. -/
@[simp]
theorem sampleGraphEDist_self (ι : M → E) (S : Set M) {ε : ℝ} (hε : 0 ≤ ε) (a : M) :
    sampleGraphEDist ι S ε a a = 0 := by
  rw [S.sampleGraphEDist_eq_of_dist_le (by simpa using hε)]
  simp

/-- A discrete path `p 0, p 1, …, p (n + 1)` whose interior points lie in `S` and whose steps
have embedded length at most `ε` bounds the sample graph distance from `p 0` to `p (n + 1)` by
its embedded length. -/
theorem sampleGraphEDist_le_ofReal_sum (ι : M → E) {S : Set M} {ε : ℝ} (p : ℕ → M) (n : ℕ)
    (hS : ∀ k < n, p (k + 1) ∈ S) (hstep : ∀ k ≤ n, dist (ι (p k)) (ι (p (k + 1))) ≤ ε) :
    sampleGraphEDist ι S ε (p 0) (p (n + 1)) ≤
      ENNReal.ofReal (∑ k ∈ range (n + 1), dist (ι (p k)) (ι (p (k + 1)))) := by
  have hlen : walkLength ι (p 0) (p (n + 1)) ((List.range n).map fun k ↦ p (k + 1)) =
      ∑ k ∈ range (n + 1), dist (ι (p k)) (ι (p (k + 1))) := by
    clear hS hstep
    induction n generalizing p with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ_eq_map, sum_range_succ' _ (n + 1)]
      simp only [List.map_cons, List.map_map, Function.comp_def, walkLength_cons,
        ih (fun k ↦ p (k + 1))]
      exact add_comm _ _
  rw [← hlen]
  apply sampleGraphEDist_le_ofReal_walkLength
  · intro u hu
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
    exact hS k (List.mem_range.1 hk)
  · have hc : List.IsChain (fun u v ↦ dist (ι u) (ι v) ≤ ε) ((List.range (n + 2)).map p) := by
      rw [List.isChain_map, List.isChain_range_succ]
      exact fun k hk ↦ hstep k (Nat.le_of_lt_succ hk)
    rw [List.range_succ, List.range_succ_eq_map] at hc
    simpa only [List.map_append,
      List.map_cons, List.map_nil, List.map_map, Function.comp_def, List.cons_append] using hc

/-! ### The lower bound -/

section PseudoMetricSpace

variable [PseudoMetricSpace M]

/-- **Lower bound along a walk.** If `d(x, y) ≤ C d(ι x, ι y)` whenever `d(ι x, ι y) ≤ ε`,
then along every walk whose steps have embedded length at most `ε`, the distance of the ends is
at most `C` times the embedded length of the walk. -/
theorem dist_le_mul_walkLength {ι : M → E} {ε C : ℝ}
    (hC : ∀ x y, dist (ι x) (ι y) ≤ ε → dist x y ≤ C * dist (ι x) (ι y)) {a b : M} {l : List M}
    (hchain : List.IsChain (fun u v ↦ dist (ι u) (ι v) ≤ ε) (a :: l ++ [b])) :
    dist a b ≤ C * walkLength ι a b l := by
  refine (dist_le_walkLength id a b l).trans ?_
  rw [walkLength_def, walkLength_def, ← List.sum_map_mul_left]
  apply List.sum_le_sum
  rintro ⟨x, y⟩ hxy
  exact hC x y (List.forall₂_zip (List.isChain_cons_append_singleton_iff_forall₂.mp hchain) hxy)

/-- **Lower bound for the sample graph distance.** If `d(x, y) ≤ C d(ι x, ι y)` whenever
`d(ι x, ι y) ≤ ε`, with `C > 0`, then `d(a, b)` is at most `C` times the sample graph distance
from `a` to `b`, for every sample `S`. -/
theorem _root_.LT.lt.ofReal_dist_le_mul_sampleGraphEDist {ι : M → E} {ε C : ℝ} (hC₀ : 0 < C)
    (hC : ∀ x y, dist (ι x) (ι y) ≤ ε → dist x y ≤ C * dist (ι x) (ι y)) (S : Set M) (a b : M) :
    ENNReal.ofReal (dist a b) ≤ ENNReal.ofReal C * sampleGraphEDist ι S ε a b := by
  have h₀ : ENNReal.ofReal C ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hC₀
  simp only [sampleGraphEDist_def, ENNReal.mul_iInf_of_ne h₀ ENNReal.ofReal_ne_top,
    le_iInf_iff, and_imp]
  intro l _ hchain
  rw [← ENNReal.ofReal_mul hC₀.le]
  exact ENNReal.ofReal_le_ofReal (dist_le_mul_walkLength hC hchain)

/-! ### The upper bound -/

/-- **A perturbed path.** Let `x 0, …, x (n + 1)` be points with consecutive distances at most
`h`, and let `p` agree with `x` at both ends and stay within `δ ≥ 0` of `x` at the interior
indices, where it lies in `S`. If `ι` is `1`-Lipschitz and `2 δ + h ≤ ε`, then the sample graph
distance from `p 0` to `p (n + 1)` is at most `(n + 1) h + 2 n δ`. -/
theorem _root_.LipschitzWith.sampleGraphEDist_le_ofReal_of_dist_le {ι : M → E}
    (hι : LipschitzWith 1 ι) {S : Set M}
    {δ ε h : ℝ} (p x : ℕ → M) (n : ℕ) (hS : ∀ k < n, p (k + 1) ∈ S) (hδ : 0 ≤ δ)
    (hpx : ∀ k < n, dist (p (k + 1)) (x (k + 1)) ≤ δ) (h₀ : p 0 = x 0)
    (h₁ : p (n + 1) = x (n + 1)) (hx : ∀ k ≤ n, dist (x k) (x (k + 1)) ≤ h)
    (hε : 2 * δ + h ≤ ε) :
    sampleGraphEDist ι S ε (p 0) (p (n + 1)) ≤ ENNReal.ofReal ((n + 1) * h + 2 * (n * δ)) := by
  -- The deviation `dist (p k) (x k)` is at most `δ` at every index and `0` at both ends.
  have hpx' (k : ℕ) (hk : k ≤ n + 1) : dist (p k) (x k) ≤ δ := by
    rcases k with _ | k
    · simp [h₀, hδ]
    · rcases (show k < n ∨ k = n by omega) with hk | rfl
      · exact hpx k hk
      · simp [h₁, hδ]
  have hstep (k : ℕ) (hk : k ≤ n) :
      dist (ι (p k)) (ι (p (k + 1))) ≤ dist (p k) (x k) + h + dist (p (k + 1)) (x (k + 1)) := by
    refine ((hι.dist_le_mul _ _).trans ?_).trans
      (dist_triangle4 (p k) (x k) (x (k + 1)) (p (k + 1))) |>.trans ?_
    · simp
    · rw [dist_comm (x (k + 1))]
      linarith [hx k hk]
  refine (sampleGraphEDist_le_ofReal_sum ι p n hS fun k hk ↦ (hstep k hk).trans
    (by linarith [hpx' k (by omega), hpx' (k + 1) (by omega)])).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hsum : ∑ k ∈ range n, dist (p (k + 1)) (x (k + 1)) ≤ n * δ := by
    simpa using sum_le_sum fun k (hk : k ∈ range n) ↦ hpx k (mem_range.1 hk)
  calc ∑ k ∈ range (n + 1), dist (ι (p k)) (ι (p (k + 1)))
      ≤ ∑ k ∈ range (n + 1), (dist (p k) (x k) + h + dist (p (k + 1)) (x (k + 1))) :=
        sum_le_sum fun k hk ↦ hstep k (by simpa [Nat.lt_succ_iff] using hk)
    _ ≤ (n + 1) * h + 2 * (n * δ) := by
        simp only [sum_add_distrib]
        rw [sum_range_succ' (fun k ↦ dist (p k) (x k)),
          sum_range_succ (fun k ↦ dist (p (k + 1)) (x (k + 1)))]
        simp only [h₀, h₁, dist_self, sum_const, card_range, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one, add_zero]
        linarith

/-- **Upper bound for the sample graph distance.** Let a geodesic segment join `a` to `b`, let
`ι` be `1`-Lipschitz and let `S` be a `δ`-net of `M` with `4 δ ≤ ε` and `0 < ε`. Then the sample
graph distance from `a` to `b` is at most `(1 + 4 δ / ε) d(a, b)`. -/
theorem _root_.LipschitzWith.sampleGraphEDist_le_ofReal_mul_dist {ι : M → E}
    (hι : LipschitzWith 1 ι)
    {a b : M} (hgeod : ∃ γ, IsGeodesicSegment γ a b)
    {S : Set M} {δ ε : ℝ} (hnet : ∀ x, ∃ s ∈ S, dist x s ≤ δ) (hε : 0 < ε) (hδε : 4 * δ ≤ ε) :
    sampleGraphEDist ι S ε a b ≤ ENNReal.ofReal ((1 + 4 * δ / ε) * dist a b) := by
  obtain ⟨γ, hγ⟩ := hgeod
  choose s hsS hs using hnet
  have hδ : 0 ≤ δ := dist_nonneg.trans (hs a)
  -- Cut the geodesic into `n + 1` pieces of length `h ≤ ε / 2`, with `n ≤ 2 d(a, b) / ε`.
  set n := ⌊2 * dist a b / ε⌋₊
  set h := dist a b / (n + 1)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hd : (n + 1) * h = dist a b := mul_div_cancel₀ _ hn1.ne'
  have hhε : h ≤ ε / 2 := by
    have := Nat.lt_floor_add_one (2 * dist a b / ε)
    rw [div_lt_iff₀ hε] at this
    rw [div_le_iff₀ hn1]
    linarith
  have hnd : n * ε ≤ 2 * dist a b :=
    (le_div_iff₀ hε).1 (Nat.floor_le (by positivity))
  -- The division points `x k`, and the path `p` that replaces the interior ones by net points.
  let x : ℕ → M := fun k ↦ γ (k / (n + 1 : ℝ))
  let p : ℕ → M := fun k ↦ if k = 0 ∨ k = n + 1 then x k else s (x k)
  have hx0 : x 0 = a := by simp [x, hγ.source]
  have hxn : x (n + 1) = b := by simp [x, hn1.ne', hγ.target]
  have hxx (k : ℕ) (hk : k ≤ n) : dist (x k) (x (k + 1)) ≤ h := by
    have hmem (j : ℕ) (hj : j ≤ n + 1) : (j : ℝ) / (n + 1) ∈ Set.Icc 0 1 :=
      ⟨by positivity, (div_le_one hn1).2 (by exact_mod_cast hj)⟩
    rw [hγ.dist_eq _ (hmem k (by omega)) _ (hmem (k + 1) (by omega))]
    rw [← sub_div, abs_div, abs_of_pos hn1]
    simp [h, div_eq_mul_inv, mul_comm]
  have key := hι.sampleGraphEDist_le_ofReal_of_dist_le (S := S) (ε := ε) (h := h) p x n
    (fun k hk ↦ by simpa [p, show k ≠ n by omega] using hsS (x (k + 1))) hδ
    (fun k hk ↦ by simpa [p, show k ≠ n by omega, dist_comm] using hs (x (k + 1)))
    (by simp [p]) (by simp [p]) hxx (by linarith)
  simp only [p, true_or, or_true, ↓reduceIte] at key
  rw [hx0, hxn] at key
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  -- `(n + 1) h + 2 n δ = d(a, b) + 2 n δ ≤ (1 + 4 δ / ε) d(a, b)`.
  rw [hd, add_mul, one_mul, div_mul_eq_mul_div]
  gcongr
  rw [le_div_iff₀ hε]
  nlinarith

/-- **Graph geodesics approximate intrinsic distances.** Let a geodesic segment join `a` to `b`,
let `ι` be `1`-Lipschitz, and let `S` be a `δ`-net of `M` with `4 δ ≤ ε` and `0 < ε`. Then the
sample graph distance from `a` to `b` is at most `(1 + 4 δ / ε) d(a, b)`, and, if
`d(x, y) ≤ (1 + η) d(ι x, ι y)` whenever `d(ι x, ι y) ≤ ε`, then `d(a, b)` is at most `1 + η`
times the sample graph distance. -/
theorem _root_.LipschitzWith.sampleGraphEDist_bounds {ι : M → E}
    (hι : LipschitzWith 1 ι)
    {a b : M} (hgeod : ∃ γ, IsGeodesicSegment γ a b)
    (S : Set M) {δ ε : ℝ} (hε : 0 < ε) (hδε : 4 * δ ≤ ε) (hnet : ∀ x, ∃ s ∈ S, dist x s ≤ δ) :
    sampleGraphEDist ι S ε a b ≤ ENNReal.ofReal ((1 + 4 * δ / ε) * dist a b) ∧
    ∀ η : ℝ, (∀ x y, dist (ι x) (ι y) ≤ ε → dist x y ≤ (1 + η) * dist (ι x) (ι y)) →
      ENNReal.ofReal (dist a b) ≤ ENNReal.ofReal (1 + η) * sampleGraphEDist ι S ε a b := by
  have hub := hι.sampleGraphEDist_le_ofReal_mul_dist hgeod hnet hε hδε
  refine ⟨hub, fun η hC ↦ ?_⟩
  rcases lt_or_ge 0 (1 + η) with hη | hη
  · exact hη.ofReal_dist_le_mul_sampleGraphEDist hC S a b
  -- The finite upper bound supplies a walk, even when the factor is nonpositive.
  have hfin := hub.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨l, _, hl⟩ := not_not.mp (mt sampleGraphEDist_eq_top_iff.mpr hfin.ne)
  have hd := (dist_le_mul_walkLength hC hl).trans
    (mul_nonpos_of_nonpos_of_nonneg hη (walkLength_nonneg ι a b l))
  simp [ENNReal.ofReal_of_nonpos hd]

end PseudoMetricSpace

end TauCeti
