/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Algebra.Order.Field.Basic

/-!
# Basic Lipschitz estimates

This file collects elementary `LipschitzWith` facts and bounded-gauge estimates:

* The shifted positive part `t ↦ max (t - k) 0` is `1`-Lipschitz on the real line.
* The square `t ↦ (min (max t 0) N)²` of the truncation to `[0, N]` is `2 N`-Lipschitz.
* The plateau `x ↦ max (min t (ρ - dist x x₀)) 0` is a `1`-Lipschitz function with values in
  `[0, t]`, equal to `t` near `x₀` and vanishing at distance at least `ρ` from `x₀`.
* The pointwise maximum of a nonempty finite family of Lipschitz functions has Lipschitz
  constant at most the maximum of their constants.
* Pointwise infima `x ↦ sInf ((F x) '' S)` of uniformly `K`-Lipschitz families bounded below at
  each point are `K`-Lipschitz.
* A `K`-Lipschitz map with `1 ≤ K` scales the bounded-metric gauge `d / (1 + d)` by at most `K`,
  and a `K`-Lipschitz binary map on a product pseudometric space bounds the output gauge by `K`
  times the sum of the component gauges.
* The positive part `ENNReal.ofReal ∘ h` of a real `K`-Lipschitz function satisfies the extended
  Lipschitz bound `ENNReal.ofReal (h x) ≤ ENNReal.ofReal (h y) + K * edist x y`.
* A function `f : ℝ → ℝ` whose increments have slopes in `[a, b]`, that is, `x ↦ f x - a x` and
  `x ↦ b x - f x` are monotone, is `max (-a) b`-Lipschitz; conversely a `K`-Lipschitz `f` has
  slopes in `[-K, K]`.
* A map `f` whose distances on a set `s` are at most `K` times those of `p` is a `K`-Lipschitz
  function of `p` there: `f = g ∘ p` on `s` with `g` `K`-Lipschitz on `p '' s`.

## Main results

* `LipschitzOnWith.dist_le_mul_of_le`: a bound on the distance between two points of the set
  gives a bound on the distance between their images.

* `LipschitzOnWith.exists_mem_nhds_of_min_lt`: a bound for the local Lipschitz constants at a point
  may be capped by a Lipschitz constant on a neighbourhood of it.

* `Set.Nonempty.lipschitzOnWith_insert_endpoints`: increment bounds from a set meeting a real
  interval give a Lipschitz bound after adjoining both endpoints.

* `TauCeti.lipschitzWith_iff_of_dist_eq_mul`: the least Lipschitz constant of a distance-scaling map
  on a nontrivial metric space is its scaling factor.

* `TauCeti.lipschitzWith_max_sub_const_zero`: the shifted positive part is `1`-Lipschitz.
* `TauCeti.lipschitzWith_min_max_zero_mul_self`: the square of the truncation to `[0, N]` is
  `2 N`-Lipschitz.
* `TauCeti.exists_lipschitzWith_one_plateau`: a `1`-Lipschitz plateau of height `t ≤ 1` about
  a point, vanishing off a ball.
* `TauCeti.lipschitzWith_sInf_image`: pointwise infimum over an index set `S` preserves a uniform
  Lipschitz constant `K` when each slice `(F x) '' S` is bounded below.
* `LipschitzWith.dist_div_one_add_dist_le_mul`: bounded-gauge estimate for a `K`-Lipschitz map
  with `1 ≤ K`.
* `LipschitzWith.dist_div_one_add_dist_prod_le`: bounded-gauge estimate for a `K`-Lipschitz binary
  map `α × β → γ` with `1 ≤ K`.
* `LipschitzWith.ofReal_le_ofReal_add_mul_edist`: the extended Lipschitz bound for the positive
  part of a real Lipschitz function.
* `TauCeti.lipschitzWith_of_monotone_sub_mul`: slopes in `[a, b]` give the Lipschitz constant
  `max (-a) b`.
* `LipschitzWith.monotone_add_mul`, `LipschitzWith.monotone_mul_sub`: a real `K`-Lipschitz
  function `f` makes `x ↦ f x + K x` and `x ↦ K x - f x` monotone.
* `TauCeti.exists_lipschitzOnWith_image_of_edist_le` and
  `TauCeti.exists_lipschitzOnWith_image_of_dist_le`: the Lipschitz factorization of `f` through
  `p` on a set, from a bound on extended distances or on distances.

## References

* H. Federer, *Geometric Measure Theory*, Springer (1969), Section 2.2.7.
-/

public section

open scoped NNReal Topology

/-- A `K`-Lipschitz map on `s` sends two points of `s` at distance at most `r` to points at
distance at most `K * r`. -/
theorem LipschitzOnWith.dist_le_mul_of_le {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : E → F} {K : ℝ≥0} {s : Set E} {x y : E} {r : ℝ}
    (hf : LipschitzOnWith K f s) (hx : x ∈ s) (hy : y ∈ s) (hr : dist x y ≤ r) :
    dist (f x) (f y) ≤ (K : ℝ) * r :=
  (hf.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_left hr K.coe_nonneg)

/-- A Lipschitz constant `L` on a neighbourhood of `x` caps any bound `r` for the local Lipschitz
constants at `x`: if every `M > r` is a Lipschitz constant of `f` near `x`, then so is every
`M > min r L`. -/
theorem LipschitzOnWith.exists_mem_nhds_of_min_lt {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} {U : Set X} {x : X} {r L M : ℝ≥0}
    (hU : LipschitzOnWith L f U) (hx : U ∈ 𝓝 x)
    (hf : ∀ M : ℝ≥0, r < M → ∃ V ∈ 𝓝 x, LipschitzOnWith M f V) (hM : min r L < M) :
    ∃ V ∈ 𝓝 x, LipschitzOnWith M f V := by
  rcases min_lt_iff.1 hM with h | h
  · exact hf M h
  · exact ⟨U, hx, hU.weaken h.le⟩

namespace TauCeti

/-- A map that scales all distances by `r` has `r` as its least Lipschitz constant, provided
its domain is nontrivial. -/
theorem lipschitzWith_iff_of_dist_eq_mul {α β : Type*} [MetricSpace α] [Nontrivial α]
    [PseudoMetricSpace β] {f : α → β} {r K : ℝ≥0}
    (h : ∀ x y, dist (f x) (f y) = (r : ℝ) * dist x y) :
    LipschitzWith K f ↔ r ≤ K := by
  simp only [lipschitzWith_iff_dist_le_mul, h]
  refine ⟨?_, fun hK x y ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hK) dist_nonneg⟩
  intro hK
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  exact_mod_cast le_of_mul_le_mul_right (hK x y) (dist_pos.mpr hxy)

/-- The shifted positive part `t ↦ max (t - k) 0` is `1`-Lipschitz on the real line. -/
theorem lipschitzWith_max_sub_const_zero (k : ℝ) :
    LipschitzWith 1 (fun t : ℝ => max (t - k) 0) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_sub_cancel_right] using
      abs_max_sub_max_le_abs (x - k) (y - k) 0

/-- The square of the truncation of a real number to `[0, N]` is a `2 N`-Lipschitz function. -/
theorem lipschitzWith_min_max_zero_mul_self (N : ℝ≥0) :
    LipschitzWith (2 * N) fun t : ℝ ↦ min (max t 0) N * min (max t 0) N := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  have h0 (s : ℝ) : 0 ≤ min (max s 0) (N : ℝ) := by positivity
  have hN (s : ℝ) : min (max s 0) (N : ℝ) ≤ N := min_le_right _ _
  have h1 := ((LipschitzWith.id.max_const (0 : ℝ)).min_const (N : ℝ)).dist_le_mul s t
  simp only [id_eq, NNReal.coe_one, one_mul, Real.dist_eq] at h1 ⊢
  rw [mul_self_sub_mul_self, abs_mul, abs_of_nonneg (add_nonneg (h0 s) (h0 t))]
  push_cast
  exact mul_le_mul (by linarith [hN s, hN t]) h1 (abs_nonneg _) (by positivity)

/-- **A Lipschitz plateau.** For `0 ≤ t ≤ 1`, a centre `x₀` and a radius `ρ`, there is a
`1`-Lipschitz function `g` with values in `[0, t]`, equal to `t` within `ρ - t` of `x₀` and to `0`
at distance at least `ρ` from `x₀`, namely `max (min t (ρ - dist x x₀)) 0`. It is a test function
for the bounded-Lipschitz distance that separates a ball from the complement of a larger one. -/
theorem exists_lipschitzWith_one_plateau {X : Type*} [PseudoMetricSpace X] {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) (x₀ : X) (ρ : ℝ) :
    ∃ g : X → ℝ, LipschitzWith 1 g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ t) ∧ (∀ x, |g x| ≤ 1) ∧
      (∀ x, dist x x₀ ≤ ρ - t → g x = t) ∧ ∀ x, ρ ≤ dist x x₀ → g x = 0 := by
  refine ⟨fun x ↦ max (min t (ρ - dist x x₀)) 0, ?_, fun x ↦ ⟨le_max_right _ _,
    max_le (min_le_left _ _) ht₀⟩, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine ((LipschitzWith.of_dist_le_mul fun x y ↦ ?_).const_min t).max_const 0
    rw [Real.dist_eq, sub_sub_sub_cancel_left, NNReal.coe_one, one_mul, abs_sub_comm]
    exact abs_dist_sub_le x y x₀
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((min_le_left _ _).trans ht₁) zero_le_one
  · dsimp only
    rw [min_eq_left (by linarith), max_eq_left ht₀]
  · exact max_eq_right ((min_le_right _ _).trans (by linarith))

/-- Pointwise infimum over `S` preserves a uniform Lipschitz constant `K` when each slice is
bounded below. -/
theorem lipschitzWith_sInf_image {α ι : Type*} [PseudoMetricSpace α] {S : Set ι}
    {F : α → ι → ℝ} {K : NNReal} (hbdd : ∀ x, BddBelow ((F x) '' S))
    (hlip : ∀ i ∈ S, LipschitzWith K (fun x ↦ F x i)) :
    LipschitzWith K (fun x ↦ sInf ((F x) '' S)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [Set.image_empty, Real.sInf_empty, sub_self, abs_zero]; positivity
  · have hle (u v : α) : sInf ((F u) '' S) - (K : ℝ) * dist u v ≤ sInf ((F v) '' S) := by
      refine le_csInf (hS.image _) ?_
      rintro _ ⟨i, hi, rfl⟩
      have hd : F u i - F v i ≤ (K : ℝ) * dist u v := (le_abs_self _).trans <| by
        simpa only [Real.dist_eq] using (hlip i hi).dist_le_mul u v
      linarith [csInf_le (hbdd u) ⟨i, hi, rfl⟩]
    rw [abs_sub_le_iff]
    exact ⟨by linarith [hle x y], by linarith [dist_comm x y ▸ hle y x]⟩

/-- A real function whose increments have slopes in `[a, b]`, that is, such that
`x ↦ f x - a x` and `x ↦ b x - f x` are monotone, is `max (-a) b`-Lipschitz. -/
theorem lipschitzWith_of_monotone_sub_mul {f : ℝ → ℝ} {a b : ℝ}
    (ha : Monotone fun x => f x - a * x) (hb : Monotone fun x => b * x - f x) :
    LipschitzWith (max (-a) b).toNNReal f := by
  have key : ∀ {s t : ℝ}, s ≤ t → |f t - f s| ≤ max (-a) b * (t - s) := fun {s t} hst => by
    have h₁ : f s - a * s ≤ f t - a * t := ha hst
    have h₂ : b * s - f s ≤ b * t - f t := hb hst
    have hA := mul_nonneg (neg_le_iff_add_nonneg.1 (le_max_left (-a) b)) (sub_nonneg.2 hst)
    have hB := mul_nonneg (sub_nonneg.2 (le_max_right (-a) b)) (sub_nonneg.2 hst)
    rw [abs_le]
    constructor <;> linarith
  refine LipschitzWith.of_dist_le' fun s t => ?_
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total s t with hst | hst
  · rw [abs_sub_comm, abs_sub_comm s, abs_of_nonneg (sub_nonneg.2 hst)]
    exact key hst
  · rw [abs_of_nonneg (sub_nonneg.2 hst)]
    exact key hst

/-- The pointwise maximum of a nonempty finite family of Lipschitz real-valued functions
has Lipschitz constant bounded by the maximum of their constants. -/
theorem lipschitzWith_finset_sup'_apply {X ι : Type*} [PseudoEMetricSpace X]
    {K : ι → ℝ≥0} {s : Finset ι} (hs : s.Nonempty) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, LipschitzWith (K i) (f i)) :
    LipschitzWith (s.sup K) (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  simpa only [← Finset.sup'_apply] using
    Finset.sup'_induction hs f (p := LipschitzWith (s.sup K))
      (fun g hg h hh ↦ by simpa only [Pi.sup_def, max_self] using hg.max hh)
      (fun i hi ↦ (hf i hi).weaken (Finset.le_sup hi))

/-- **Lipschitz factorization on a set.** If the extended distances between the values of `f` on
`s` are at most `K` times those between the values of `p`, then on `s` the map `f` is a function
`g` of `p` that is `K`-Lipschitz on `p '' s`. -/
theorem exists_lipschitzOnWith_image_of_edist_le {X Y Z : Type*} [EMetricSpace Y] [Nonempty Y]
    [PseudoEMetricSpace Z] {f : X → Y} {p : X → Z} {s : Set X} {K : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) ≤ K * edist (p x) (p y)) :
    ∃ g : Z → Y, LipschitzOnWith K g (p '' s) ∧ ∀ x ∈ s, g (p x) = f x := by
  have hfac : Function.FactorsThrough (fun x : s ↦ f x) (fun x : s ↦ p x) := fun x y hxy ↦ by
    have hxy' := h x x.property y y.property
    rw [show p x = p y from hxy, edist_self, mul_zero] at hxy'
    exact edist_le_zero.1 hxy'
  obtain ⟨g, hg⟩ : ∃ g : Z → Y, ∀ x ∈ s, g (p x) = f x :=
    ⟨Function.extend (fun x : s ↦ p x) (fun x : s ↦ f x) fun _ ↦ Classical.arbitrary Y,
      fun x hx ↦ hfac.extend_apply _ ⟨x, hx⟩⟩
  refine ⟨g, ?_, hg⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [hg x hx, hg y hy]
  exact h x hx y hy

/-- **Lipschitz factorization on a set**, for real-valued distances. If
`dist (f x) (f y) ≤ K * dist (p x) (p y)` for `x`, `y` in `s`, then on `s` the map `f` is a
function `g` of `p` that is `K`-Lipschitz on `p '' s`. -/
theorem exists_lipschitzOnWith_image_of_dist_le {X Y Z : Type*} [MetricSpace Y] [Nonempty Y]
    [PseudoMetricSpace Z] {f : X → Y} {p : X → Z} {s : Set X} {K : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist (p x) (p y)) :
    ∃ g : Z → Y, LipschitzOnWith K g (p '' s) ∧ ∀ x ∈ s, g (p x) = f x :=
  exists_lipschitzOnWith_image_of_edist_le fun x hx y hy ↦ by
    simp only [eDist_nnDist]
    exact_mod_cast h x hx y hy

end TauCeti

namespace LipschitzWith

/-- The distance between two Lipschitz maps on independent domains has Lipschitz constant bounded
by the sum of their constants. -/
theorem dist_pair {α β γ : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] [PseudoMetricSpace γ]
    {f : α → γ} {g : β → γ} {L K : ℝ≥0} (hf : LipschitzWith L f) (hg : LipschitzWith K g) :
    LipschitzWith (L + K) (fun p : α × β ↦ dist (f p.1) (g p.2)) := by
  refine LipschitzWith.uncurry (f := fun x y ↦ dist (f x) (g y)) (Kα := L) (Kβ := K) ?_ ?_
  · intro y
    simpa only [one_mul, Function.comp_def] using (LipschitzWith.dist_left (g y)).comp hf
  · intro x
    simpa only [one_mul, Function.comp_def] using (LipschitzWith.dist_right (f x)).comp hg

/-- For a `K`-Lipschitz map `f : α → β` with `1 ≤ K`, the bounded-metric gauge `d / (1 + d)`
satisfies `dist (f x) (f y) / (1 + dist (f x) (f y)) ≤ K * (dist x y / (1 + dist x y))`. -/
theorem dist_div_one_add_dist_le_mul {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {K : ℝ≥0} {f : α → β} (hf : LipschitzWith K f) (hK : 1 ≤ K) (x y : α) :
    dist (f x) (f y) / (1 + dist (f x) (f y)) ≤
      (K : ℝ) * (dist x y / (1 + dist x y)) :=
  (TauCeti.div_one_add_mono dist_nonneg (hf.dist_le_mul x y)).trans
    (TauCeti.mul_div_one_add_mul_le (NNReal.one_le_coe.mpr hK) dist_nonneg)

/-- For a `K`-Lipschitz binary map `f : α × β → γ` with `1 ≤ K`, the bounded-metric gauge of `f`
is bounded by `K` times the sum of the component gauges. -/
theorem dist_div_one_add_dist_prod_le {α β γ : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    [PseudoMetricSpace γ] {K : ℝ≥0} {f : α × β → γ} (hf : LipschitzWith K f) (hK : 1 ≤ K)
    (p q : α × β) :
    dist (f p) (f q) / (1 + dist (f p) (f q)) ≤
      (K : ℝ) * (dist p.1 q.1 / (1 + dist p.1 q.1)) +
        (K : ℝ) * (dist p.2 q.2 / (1 + dist p.2 q.2)) := by
  calc dist (f p) (f q) / (1 + dist (f p) (f q))
      ≤ (K : ℝ) * (dist p q / (1 + dist p q)) :=
        hf.dist_div_one_add_dist_le_mul hK p q
    _ ≤ (K : ℝ) * (dist p.1 q.1 / (1 + dist p.1 q.1) +
          dist p.2 q.2 / (1 + dist p.2 q.2)) := by
        refine mul_le_mul_of_nonneg_left ?_ K.coe_nonneg
        rw [Prod.dist_eq]
        rcases le_total (dist p.1 q.1) (dist p.2 q.2) with h | h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (TauCeti.div_one_add_nonneg dist_nonneg)
        · rw [max_eq_left h]
          exact le_add_of_nonneg_right (TauCeti.div_one_add_nonneg dist_nonneg)
    _ = (K : ℝ) * (dist p.1 q.1 / (1 + dist p.1 q.1)) +
          (K : ℝ) * (dist p.2 q.2 / (1 + dist p.2 q.2)) := mul_add _ _ _

/-- The positive part of a real `K`-Lipschitz function satisfies the extended Lipschitz bound
`ENNReal.ofReal (h x) ≤ ENNReal.ofReal (h y) + K * edist x y`. -/
theorem ofReal_le_ofReal_add_mul_edist {α : Type*} [PseudoMetricSpace α] {K : ℝ≥0} {h : α → ℝ}
    (hh : LipschitzWith K h) (x y : α) :
    ENNReal.ofReal (h x) ≤ ENNReal.ofReal (h y) + K * edist x y :=
  calc ENNReal.ofReal (h x) ≤ ENNReal.ofReal (h y + K * dist x y) :=
        ENNReal.ofReal_le_ofReal (hh.le_add_mul x y)
    _ ≤ ENNReal.ofReal (h y) + K * edist x y := by
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
      exact ENNReal.ofReal_add_le

/-- A `K`-Lipschitz real function `f` has slopes at least `-K`: `x ↦ f x + K x` is monotone. -/
theorem monotone_add_mul {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) :
    Monotone fun x => f x + (K : ℝ) * x := fun s t hst => by
  have h := hf.dist_le_mul t s
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)] at h
  linarith [neg_abs_le (f t - f s)]

/-- A `K`-Lipschitz real function `f` has slopes at most `K`: `x ↦ K x - f x` is monotone. -/
theorem monotone_mul_sub {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) :
    Monotone fun x => (K : ℝ) * x - f x := fun s t hst => by
  have h := hf.dist_le_mul t s
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)] at h
  linarith [le_abs_self (f t - f s)]

end LipschitzWith

open Set in
/-- If the data meet the interval, bounds on increments from the data suffice
after adjoining both endpoints with their actual values. -/
theorem Set.Nonempty.lipschitzOnWith_insert_endpoints {X : Type*} [PseudoMetricSpace X]
    {a b : ℝ} {s : Set ℝ} {K : ℝ≥0}
    {f : ℝ → X} (hne : (s ∩ Icc a b).Nonempty)
    (hf : ∀ x ∈ s, ∀ y ∈ insert a (insert b s), dist (f x) (f y) ≤ K * dist x y) :
    LipschitzOnWith K f (insert a (insert b s)) := by
  obtain ⟨z, hz, haz, hzb⟩ := hne
  have hrev (x : ℝ) (hx : x ∈ insert a (insert b s)) (y : ℝ) (hy : y ∈ s) :
      dist (f x) (f y) ≤ K * dist x y := by
    rw [dist_comm, dist_comm x]
    exact hf y hy x hx
  have he : dist (f a) (f b) ≤ K * dist a b := by
    refine (dist_triangle _ (f z) _).trans ((add_le_add (hrev a (mem_insert _ _) z hz)
      (hf z hz b (mem_insert_of_mem _ (mem_insert _ _)))).trans_eq ?_)
    rw [← mul_add, Real.dist_eq, Real.dist_eq z, Real.dist_eq a b,
      abs_of_nonpos (sub_nonpos.mpr haz), abs_of_nonpos (sub_nonpos.mpr hzb),
      abs_of_nonpos (sub_nonpos.mpr (haz.trans hzb)), ← neg_add, sub_add_sub_cancel]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  by_cases hxs : x ∈ s
  · exact hf x hxs y hy
  by_cases hys : y ∈ s
  · exact hrev x hx y hys
  simp only [mem_insert_iff, hxs, hys, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp
  · exact he
  · rwa [dist_comm, dist_comm x]
  · simp
