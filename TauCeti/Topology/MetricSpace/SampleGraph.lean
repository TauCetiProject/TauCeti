/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Graph approximation of geodesic distances

Let `S` be a sample of points of a space `M` and `ι : M → E` a map into a seminormed group. The
`ε`-neighbourhood graph on `S` joins two points whose images are at distance at most `ε`, and an
edge is weighted by the distance of the images of its ends. Its shortest-path distance
`sampleGraphEDist ι S ε a b` is the Isomap estimate of the intrinsic distance of `a` and `b`.

If every two points of `M` are joined by a geodesic segment, `ι` is `1`-Lipschitz and `S` is a
`δ`-net of `M` with `4 δ ≤ ε` and `0 < ε`, then the graph distance is at most
`(1 + 4 δ / ε) d(a, b)`. If `d(x, y) ≤ C ‖ι x - ι y‖` whenever `‖ι x - ι y‖ ≤ ε`, with `C > 0`,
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
* `TauCeti.dist_le_mul_walkLength`, `TauCeti.ofReal_dist_le_mul_sampleGraphEDist`: the lower
  bound under a local chord–arc condition.
* `TauCeti.sampleGraphEDist_le_ofReal_of_dist_le`: the graph distance along a path that stays
  within `δ` of a path with steps at most `h`.
* `TauCeti.sampleGraphEDist_le_ofReal_mul_dist`: the upper bound on a geodesic space sampled by
  a `δ`-net.
* `TauCeti.sampleGraphEDist_bounds`: both bounds together.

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

variable {M E : Type*} [SeminormedAddCommGroup E]

/-! ### Walks and the sample graph distance -/

/-- The length of the walk `a, l₀, …, lₘ, b`, measured by the distances of the images under
`ι` of consecutive points. -/
def walkLength (ι : M → E) (a b : M) (l : List M) : ℝ :=
  (((a :: l).zip (l ++ [b])).map fun p ↦ ‖ι p.1 - ι p.2‖).sum

/-- The defining formula of `walkLength`. -/
theorem walkLength_def (ι : M → E) (a b : M) (l : List M) :
    walkLength ι a b l = (((a :: l).zip (l ++ [b])).map fun p ↦ ‖ι p.1 - ι p.2‖).sum := (rfl)

/-- The walk without interior points is the single step from `a` to `b`. -/
@[simp]
theorem walkLength_nil (ι : M → E) (a b : M) : walkLength ι a b [] = ‖ι a - ι b‖ := by
  simp [walkLength_def]

/-- The walk `a, c, l₀, …, b` is the step from `a` to `c` followed by the walk `c, l₀, …, b`. -/
@[simp]
theorem walkLength_cons (ι : M → E) (a b c : M) (l : List M) :
    walkLength ι a b (c :: l) = ‖ι a - ι c‖ + walkLength ι c b l := by
  simp [walkLength_def]

/-- The length of a walk is nonnegative. -/
theorem walkLength_nonneg (ι : M → E) (a b : M) (l : List M) : 0 ≤ walkLength ι a b l := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih => simpa using add_nonneg (norm_nonneg _) (ih c)

/-- The shortest-path distance from `a` to `b` in the `ε`-neighbourhood graph on the sample `S`,
with edges weighted by the distance of the images under `ι`: the infimum of the lengths of the
walks from `a` to `b` with interior vertices in `S` and every step of embedded length at most
`ε`. It is `∞` when there is no such walk. -/
def sampleGraphEDist (ι : M → E) (S : Set M) (ε : ℝ) (a b : M) : ℝ≥0∞ :=
  ⨅ (l : List M) (_ : (∀ u ∈ l, u ∈ S) ∧
      List.IsChain (fun u v ↦ ‖ι u - ι v‖ ≤ ε) (a :: l ++ [b])),
    ENNReal.ofReal (walkLength ι a b l)

/-- The defining formula of `sampleGraphEDist`. -/
theorem sampleGraphEDist_def (ι : M → E) (S : Set M) (ε : ℝ) (a b : M) :
    sampleGraphEDist ι S ε a b = ⨅ (l : List M) (_ : (∀ u ∈ l, u ∈ S) ∧
      List.IsChain (fun u v ↦ ‖ι u - ι v‖ ≤ ε) (a :: l ++ [b])),
        ENNReal.ofReal (walkLength ι a b l) := (rfl)

/-- A lower bound for the sample graph distance is a lower bound for the length of every
admissible walk. -/
theorem le_sampleGraphEDist_iff {ι : M → E} {S : Set M} {ε : ℝ} {a b : M} {c : ℝ≥0∞} :
    c ≤ sampleGraphEDist ι S ε a b ↔ ∀ l : List M, (∀ u ∈ l, u ∈ S) →
      List.IsChain (fun u v ↦ ‖ι u - ι v‖ ≤ ε) (a :: l ++ [b]) →
        c ≤ ENNReal.ofReal (walkLength ι a b l) := by
  simp only [sampleGraphEDist_def, le_iInf_iff, and_imp]

/-- The sample graph distance is at most the length of every admissible walk. -/
theorem sampleGraphEDist_le_ofReal_walkLength {ι : M → E} {S : Set M} {ε : ℝ} {a b : M}
    {l : List M} (hl : ∀ u ∈ l, u ∈ S)
    (hchain : List.IsChain (fun u v ↦ ‖ι u - ι v‖ ≤ ε) (a :: l ++ [b])) :
    sampleGraphEDist ι S ε a b ≤ ENNReal.ofReal (walkLength ι a b l) :=
  iInf₂_le l ⟨hl, hchain⟩

/-- A discrete path `p 0, p 1, …, p (n + 1)` whose interior points lie in `S` and whose steps
have embedded length at most `ε` bounds the sample graph distance from `p 0` to `p (n + 1)` by
its embedded length. -/
theorem sampleGraphEDist_le_ofReal_sum (ι : M → E) {S : Set M} {ε : ℝ} (p : ℕ → M) (n : ℕ)
    (hS : ∀ k < n, p (k + 1) ∈ S) (hstep : ∀ k ≤ n, ‖ι (p k) - ι (p (k + 1))‖ ≤ ε) :
    sampleGraphEDist ι S ε (p 0) (p (n + 1)) ≤
      ENNReal.ofReal (∑ k ∈ range (n + 1), ‖ι (p k) - ι (p (k + 1))‖) := by
  -- The walk through `p 1, …, p n` is admissible and has the stated length.
  suffices key : ∀ (n : ℕ) (p : ℕ → M), (∀ k < n, p (k + 1) ∈ S) →
      (∀ k ≤ n, ‖ι (p k) - ι (p (k + 1))‖ ≤ ε) →
      (∀ u ∈ (List.range n).map (fun k ↦ p (k + 1)), u ∈ S) ∧
      List.IsChain (fun u v ↦ ‖ι u - ι v‖ ≤ ε)
        (p 0 :: (List.range n).map (fun k ↦ p (k + 1)) ++ [p (n + 1)]) ∧
      walkLength ι (p 0) (p (n + 1)) ((List.range n).map fun k ↦ p (k + 1)) =
        ∑ k ∈ range (n + 1), ‖ι (p k) - ι (p (k + 1))‖ by
    obtain ⟨h₁, h₂, h₃⟩ := key n p hS hstep
    rw [← h₃]
    exact sampleGraphEDist_le_ofReal_walkLength h₁ h₂
  intro n
  induction n with
  | zero => intro p _ h; simpa using h 0 le_rfl
  | succ n ih =>
    intro p hS h
    obtain ⟨h₁, h₂, h₃⟩ := ih (fun k ↦ p (k + 1)) (fun k hk ↦ hS (k + 1) (by omega))
      (fun k hk ↦ h (k + 1) (by omega))
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def]
    simp only [Nat.succ_eq_add_one]
    refine ⟨?_, ?_, ?_⟩
    · simpa [hS 0 (by omega)] using h₁
    · exact List.IsChain.cons_cons (h 0 (by omega)) h₂
    · rw [walkLength_cons, sum_range_succ' _ (n + 1), h₃, add_comm]

/-! ### The lower bound -/

section PseudoMetricSpace

variable [PseudoMetricSpace M]

/-- **Lower bound along a walk.** If `d(x, y) ≤ C ‖ι x - ι y‖` whenever `‖ι x - ι y‖ ≤ ε`,
then along every walk whose steps have embedded length at most `ε`, the distance of the ends is
at most `C` times the embedded length of the walk. -/
theorem dist_le_mul_walkLength {ι : M → E} {ε C : ℝ}
    (hC : ∀ x y, ‖ι x - ι y‖ ≤ ε → dist x y ≤ C * ‖ι x - ι y‖) {a b : M} {l : List M}
    (hchain : List.IsChain (fun u v ↦ ‖ι u - ι v‖ ≤ ε) (a :: l ++ [b])) :
    dist a b ≤ C * walkLength ι a b l := by
  induction l generalizing a with
  | nil =>
    rw [List.cons_append, List.nil_append, List.isChain_pair] at hchain
    simpa using hC a b hchain
  | cons c l ih =>
    simp only [List.cons_append, List.isChain_cons_cons] at hchain ih
    rw [walkLength_cons, mul_add]
    exact (dist_triangle a c b).trans (add_le_add (hC a c hchain.1) (ih hchain.2))

/-- **Lower bound for the sample graph distance.** If `d(x, y) ≤ C ‖ι x - ι y‖` whenever
`‖ι x - ι y‖ ≤ ε`, with `C > 0`, then `d(a, b)` is at most `C` times the sample graph distance
from `a` to `b`, for every sample `S`. -/
theorem ofReal_dist_le_mul_sampleGraphEDist {ι : M → E} {ε C : ℝ} (hC₀ : 0 < C)
    (hC : ∀ x y, ‖ι x - ι y‖ ≤ ε → dist x y ≤ C * ‖ι x - ι y‖) (S : Set M) (a b : M) :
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
theorem sampleGraphEDist_le_ofReal_of_dist_le {ι : M → E} (hι : LipschitzWith 1 ι) {S : Set M}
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
      ‖ι (p k) - ι (p (k + 1))‖ ≤ dist (p k) (x k) + h + dist (p (k + 1)) (x (k + 1)) := by
    rw [← dist_eq_norm]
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
  calc ∑ k ∈ range (n + 1), ‖ι (p k) - ι (p (k + 1))‖
      ≤ ∑ k ∈ range (n + 1), (dist (p k) (x k) + h + dist (p (k + 1)) (x (k + 1))) :=
        sum_le_sum fun k hk ↦ hstep k (by simpa [Nat.lt_succ_iff] using hk)
    _ ≤ (n + 1) * h + 2 * (n * δ) := by
        rw [sum_add_distrib, sum_add_distrib, sum_range_succ' (fun k ↦ dist (p k) (x k)),
          sum_range_succ (fun k ↦ dist (p (k + 1)) (x (k + 1))), sum_const, card_range,
          nsmul_eq_mul, Nat.cast_add_one, h₀, h₁, dist_self, dist_self]
        linarith

/-- **Upper bound for the sample graph distance.** Let every two points of `M` be joined by a
geodesic segment, let `ι` be `1`-Lipschitz and let `S` be a `δ`-net of `M` with `4 δ ≤ ε` and
`0 < ε`. Then the sample graph distance from `a` to `b` is at most `(1 + 4 δ / ε) d(a, b)`, for
all points `a` and `b` of `M`. -/
theorem sampleGraphEDist_le_ofReal_mul_dist {ι : M → E} (hι : LipschitzWith 1 ι)
    (hgeod : ∀ x y : M, ∃ γ : ℝ → M, γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|)
    {S : Set M} {δ ε : ℝ} (hnet : ∀ x, ∃ s ∈ S, dist x s ≤ δ) (hε : 0 < ε) (hδε : 4 * δ ≤ ε)
    (a b : M) :
    sampleGraphEDist ι S ε a b ≤ ENNReal.ofReal ((1 + 4 * δ / ε) * dist a b) := by
  obtain ⟨γ, hγ0, hγd, hγ⟩ := hgeod a b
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
  let x : ℕ → M := fun k ↦ γ (k * h)
  let p : ℕ → M := fun k ↦ if k = 0 ∨ k = n + 1 then x k else s (x k)
  have hx0 : x 0 = a := by simp [x, hγ0]
  have hxn : x (n + 1) = b := by simp only [x]; rw [Nat.cast_add_one, hd, hγd]
  have hxx (k : ℕ) (hk : k ≤ n) : dist (x k) (x (k + 1)) ≤ h := by
    have hmem (j : ℕ) (hj : j ≤ n + 1) : (j : ℝ) * h ∈ Set.Icc 0 (dist a b) :=
      ⟨by positivity, hd ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)⟩
    rw [hγ _ (hmem k (by omega)) _ (hmem (k + 1) (by omega))]
    simp [← sub_mul, abs_of_nonneg (show 0 ≤ h by positivity)]
  have key := sampleGraphEDist_le_ofReal_of_dist_le hι (S := S) (ε := ε) (h := h) p x n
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

/-- **Graph geodesics approximate intrinsic distances.** Let every two points of `M` be joined by
a geodesic segment, let `ι` be `1`-Lipschitz, and let `S` be a `δ`-net of `M` with `4 δ ≤ ε` and
`0 < ε`. Then the sample graph distance from `a` to `b` is at most `(1 + 4 δ / ε) d(a, b)`, and,
if `d(x, y) ≤ (1 + η) ‖ι x - ι y‖` whenever `‖ι x - ι y‖ ≤ ε`, then `d(a, b)` is at most
`1 + η` times the sample graph distance. -/
theorem sampleGraphEDist_bounds {ι : M → E} (hι : LipschitzWith 1 ι)
    (hgeod : ∀ x y : M, ∃ γ : ℝ → M, γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|)
    (S : Set M) {δ ε : ℝ} (hε : 0 < ε) (hδε : 4 * δ ≤ ε) (hnet : ∀ x, ∃ s ∈ S, dist x s ≤ δ)
    (a b : M) :
    sampleGraphEDist ι S ε a b ≤ ENNReal.ofReal ((1 + 4 * δ / ε) * dist a b) ∧
    ∀ η : ℝ, (∀ x y, ‖ι x - ι y‖ ≤ ε → dist x y ≤ (1 + η) * ‖ι x - ι y‖) →
      ENNReal.ofReal (dist a b) ≤ ENNReal.ofReal (1 + η) * sampleGraphEDist ι S ε a b := by
  refine ⟨sampleGraphEDist_le_ofReal_mul_dist hι hgeod hnet hε hδε a b, fun η hC ↦ ?_⟩
  rcases lt_or_ge 0 (1 + η) with hη | hη
  · exact ofReal_dist_le_mul_sampleGraphEDist hη hC S a b
  -- For `1 + η ≤ 0` the condition fails for the points `a ≠ γ t` at a small distance `t`.
  suffices hab : dist a b = 0 by simp [hab]
  by_contra hne
  obtain ⟨γ, hγ0, -, hγ⟩ := hgeod a b
  set t := min (dist a b) ε
  have ht : 0 < t := lt_min (dist_nonneg.lt_of_ne' hne) hε
  have hdt := hγ 0 ⟨le_rfl, dist_nonneg⟩ t ⟨ht.le, min_le_left _ _⟩
  rw [hγ0, zero_sub, abs_neg, abs_of_pos ht] at hdt
  have hlip : ‖ι a - ι (γ t)‖ ≤ t := by
    simpa [← dist_eq_norm, hdt] using hι.dist_le_mul a (γ t)
  have := hC a (γ t) (hlip.trans (min_le_right _ _))
  nlinarith [norm_nonneg (ι a - ι (γ t))]

end PseudoMetricSpace

end TauCeti
