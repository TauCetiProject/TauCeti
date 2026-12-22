/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.EMetricSpace.RVariation.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Topology.EMetricSpace.Basic

/-!
# Continuity of the `r`-variation on closed intervals

For a continuous path `X` of finite `r`-variation on `[a, b]` with `0 < r < ∞`, the two-parameter
map `(s, t) ↦ rEVariationOn r X (Icc s t) ^ r.toReal` (and hence
`(s, t) ↦ rEVariationOn r X (Icc s t)`) is jointly continuous on the simplex
`{p ∈ Icc a b ×ˢ Icc a b | p.1 ≤ p.2}` (P. Friz and N. Victoir, *Multidimensional Stochastic
Processes as Rough Paths*, CUP 2010, Proposition 5.8, p. 80).

The proof has three ingredients, all valid for any densely ordered domain with the order topology
and any weak extended pseudometric target `E`. A path of finite variation on `[a, b]` takes its
values in a set of finite diameter, on which the extended distance is continuous, so the increments
of a continuous path are continuous.

1. **Straddling bounds**: splitting a monotone sequence in `[s, t]` at an intermediate point `u`
   yields exact additivity of `rEVariationOn r X (Icc s t) ^ r.toReal` when `0 < r ≤ 1`, and an
   upper bound with an explicit modulus tending to `0` with the variation on `[u, t]` (or `[s, u]`)
   when `1 ≤ r < ∞`.
2. **Diagonal vanishing**: continuity of `X` lets any partition sum on `[x, t]` be approximated
   strictly inside `(x, t]`; combined with superadditivity and finiteness on `[a, b]`, this forces
   `rEVariationOn r X (Icc x y) → 0` and `rEVariationOn r X (Icc y x) → 0` as `y → x` within
   `[a, b]`.
3. **Joint continuity**: comparing `[s', t']` with `[min s s', max t t']` above and
   `[max s s', min t t']` below via the straddling bounds reduces joint continuity on the simplex
   directly to diagonal vanishing.

## Main results

* `TauCeti.rEVariationOn.rpow_Icc_add_Icc`: for `0 < r ≤ 1`, `rEVariationOn r f (Icc s t) ^ r` is
  additive on adjacent closed intervals.
* `TauCeti.rEVariationOn.rpow_Icc_le_add_right` and `TauCeti.rEVariationOn.rpow_Icc_le_add_left`:
  for `1 ≤ r < ∞`, quantitative subadditivity up to a first-order modulus controlled by the
  variation on one side.
* `TauCeti.tendsto_rEVariationOn_Icc_right_zero` and `TauCeti.tendsto_rEVariationOn_Icc_left_zero`:
  for a continuous path of finite `r`-variation on `[a, b]`, `rEVariationOn r X (Icc x y) → 0` and
  `rEVariationOn r X (Icc y x) → 0` as `y → x` within `[a, b]`.
* `TauCeti.continuousOn_rEVariationOn_rpow_Icc` and `TauCeti.continuousOn_rEVariationOn_Icc`: joint
  continuity of `(s, t) ↦ rEVariationOn r X (Icc s t) ^ r.toReal` and
  `(s, t) ↦ rEVariationOn r X (Icc s t)` on the simplex of `[a, b]`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace TauCeti

section Straddling

section EDist

variable {α E : Type*} [LinearOrder α] [EDist E]

/-- Left partial sum up to `k` plus the final step to `u` is bounded by the `r`-th power of the
`r`-variation on `[s, u]`. -/
private theorem sum_rpow_left_le {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) (f : α → E)
    {s u : α} (hsu : s ≤ u) (k : ℕ) {v : ℕ → α} (hv : Monotone v) (hvs : ∀ i, s ≤ v i)
    (hku : v k ≤ u) :
    (∑ i ∈ Finset.range k, edist (f (v (i + 1))) (f (v i)) ^ r.toReal) +
        edist (f u) (f (v k)) ^ r.toReal ≤ rEVariationOn r f (Icc s u) ^ r.toReal := by
  let w : ℕ → α := fun i ↦ if i ≤ k then v i else u
  have hw : Monotone w := fun i j hij ↦ by
    dsimp only [w]
    split_ifs with hi hj hj
    · exact hv hij
    · exact (hv hi).trans hku
    · omega
    · exact le_rfl
  have hws : ∀ i, w i ∈ Icc s u := fun i ↦ by
    dsimp only [w]
    split_ifs with hi
    · exact ⟨hvs i, (hv hi).trans hku⟩
    · exact ⟨hsu, le_rfl⟩
  have hsum : ∑ i ∈ Finset.range (k + 1), edist (f (w (i + 1))) (f (w i)) ^ r.toReal =
      (∑ i ∈ Finset.range k, edist (f (v (i + 1))) (f (v i)) ^ r.toReal) +
        edist (f u) (f (v k)) ^ r.toReal := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      simp [w, hi.le, Nat.succ_le_of_lt hi]
    · simp [w]
  rw [← hsum]
  exact rEVariationOn.sum_rpow_le hr hr' f (k + 1) hw hws

/-- Step from `u` to `v (k + 1)` plus the right partial sum from `k + 1` to `n` is bounded by the
`r`-th power of the `r`-variation on `[u, t]`. -/
private theorem sum_rpow_right_le {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) (f : α → E)
    {u t : α} (hut : u ≤ t) {k n : ℕ} (hkn : k < n) {v : ℕ → α} (hv : Monotone v)
    (hvt : ∀ i, v i ≤ t) (huk : u ≤ v (k + 1)) :
    edist (f (v (k + 1))) (f u) ^ r.toReal +
        (∑ i ∈ Finset.Ico (k + 1) n, edist (f (v (i + 1))) (f (v i)) ^ r.toReal) ≤
      rEVariationOn r f (Icc u t) ^ r.toReal := by
  let w : ℕ → α := fun j ↦ if j = 0 then u else v (k + j)
  have hw : Monotone w := fun i j hij ↦ by
    dsimp only [w]
    split_ifs with hi hj hj
    · exact le_rfl
    · exact huk.trans (hv (by omega))
    · omega
    · exact hv (by omega)
  have hws : ∀ j, w j ∈ Icc u t := fun j ↦ by
    dsimp only [w]
    split_ifs with hj
    · exact ⟨le_rfl, hut⟩
    · exact ⟨huk.trans (hv (by omega)), hvt _⟩
  have hnk1 : n - k = (n - k - 1) + 1 := by omega
  have hnk2 : n - (k + 1) = n - k - 1 := by omega
  have hsum : ∑ j ∈ Finset.range (n - k), edist (f (w (j + 1))) (f (w j)) ^ r.toReal =
      edist (f (v (k + 1))) (f u) ^ r.toReal +
        ∑ i ∈ Finset.Ico (k + 1) n, edist (f (v (i + 1))) (f (v i)) ^ r.toReal := by
    rw [hnk1, Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range, hnk2, add_comm]
    simp only [w, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have e1 : k + (j + 1 + 1) = k + 1 + j + 1 := by omega
    have e2 : k + (j + 1) = k + 1 + j := by omega
    rw [e1, e2]
  rw [← hsum]
  exact rEVariationOn.sum_rpow_le hr hr' f (n - k) hw hws

/-- Splitting a finite monotone sequence in `[s, t]` at an intermediate point `u ∈ [s, t]`: either
the whole increment sum lies in `[s, u]` or `[u, t]`, or there is a straddling index `k < n` with
`v k ≤ u ≤ v (k + 1)` and left/right partial sums bounded by the `r`-th powers of the
`r`-variation on `[s, u]` and `[u, t]`. -/
private theorem sum_rpow_split_at {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) (f : α → E)
    {s u t : α} (hsu : s ≤ u) (hut : u ≤ t) (n : ℕ) {v : ℕ → α} (hv : Monotone v)
    (hvs : ∀ i, v i ∈ Icc s t) :
    (∑ i ∈ Finset.range n, edist (f (v (i + 1))) (f (v i)) ^ r.toReal ≤
        rEVariationOn r f (Icc s u) ^ r.toReal + rEVariationOn r f (Icc u t) ^ r.toReal) ∨
      ∃ k < n, v k ∈ Icc s u ∧ v (k + 1) ∈ Icc u t ∧
        (∑ i ∈ Finset.range n, edist (f (v (i + 1))) (f (v i)) ^ r.toReal =
          (∑ i ∈ Finset.range k, edist (f (v (i + 1))) (f (v i)) ^ r.toReal) +
            edist (f (v (k + 1))) (f (v k)) ^ r.toReal +
            ∑ i ∈ Finset.Ico (k + 1) n, edist (f (v (i + 1))) (f (v i)) ^ r.toReal) ∧
        (∑ i ∈ Finset.range k, edist (f (v (i + 1))) (f (v i)) ^ r.toReal) +
            edist (f u) (f (v k)) ^ r.toReal ≤ rEVariationOn r f (Icc s u) ^ r.toReal ∧
        edist (f (v (k + 1))) (f u) ^ r.toReal +
            (∑ i ∈ Finset.Ico (k + 1) n, edist (f (v (i + 1))) (f (v i)) ^ r.toReal) ≤
          rEVariationOn r f (Icc u t) ^ r.toReal := by
  by_cases hle : v n ≤ u
  · left
    let v' : ℕ → α := fun i ↦ v (min i n)
    have hv' : Monotone v' := fun i j hij ↦ hv (min_le_min_right n hij)
    have hv's : ∀ i, v' i ∈ Icc s u := fun i ↦ ⟨(hvs _).1, (hv (min_le_right i n)).trans hle⟩
    have heq : ∑ i ∈ Finset.range n, edist (f (v (i + 1))) (f (v i)) ^ r.toReal =
        ∑ i ∈ Finset.range n, edist (f (v' (i + 1))) (f (v' i)) ^ r.toReal :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_range] at hi
        simp [v', Nat.min_eq_left hi.le, Nat.min_eq_left (Nat.succ_le_of_lt hi)]
    rw [heq]
    exact (rEVariationOn.sum_rpow_le hr hr' f n hv' hv's).trans le_self_add
  by_cases hge : u ≤ v 0
  · left
    have hv's : ∀ i, v i ∈ Icc u t := fun i ↦ ⟨hge.trans (hv (Nat.zero_le i)), (hvs i).2⟩
    exact (rEVariationOn.sum_rpow_le hr hr' f n hv hv's).trans le_add_self
  right
  push Not at hle hge
  have hne : (Finset.filter (fun i ↦ u < v (i + 1)) (Finset.range n)).Nonempty := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (hge.trans hle) (lt_irrefl _)
    · refine ⟨n - 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩⟩
      simpa [Nat.sub_add_cancel hn] using hle
  set k := (Finset.filter (fun i ↦ u < v (i + 1)) (Finset.range n)).min' hne
  have hkmem := Finset.mem_filter.1 (Finset.min'_mem _ hne)
  have hkn : k < n := Finset.mem_range.1 hkmem.1
  have huk : u < v (k + 1) := hkmem.2
  have hku : v k ≤ u := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · exact hk0 ▸ hge.le
    · by_contra hgt
      push Not at hgt
      have hmem : k - 1 ∈ Finset.filter (fun i ↦ u < v (i + 1)) (Finset.range n) :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by rwa [Nat.sub_add_cancel hkpos]⟩
      have := Finset.min'_le _ _ hmem
      omega
  refine ⟨k, hkn, ⟨(hvs k).1, hku⟩, ⟨huk.le, (hvs (k + 1)).2⟩, ?_,
    sum_rpow_left_le hr hr' f hsu k hv (fun i ↦ (hvs i).1) hku,
    sum_rpow_right_le hr hr' f hut hkn hv (fun i ↦ (hvs i).2) huk.le⟩
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (k + 1)) hkn,
    ← Finset.range_eq_Ico, Finset.sum_range_succ]

end EDist

variable {α E : Type*} [LinearOrder α] [TopologicalSpace E] [WeakPseudoEMetricSpace E]

/-- For `0 < r ≤ 1`, the `r`-th power of the `r`-variation is additive on adjacent closed
intervals. -/
theorem rEVariationOn.rpow_Icc_add_Icc {r : ℝ≥0∞} (hr : r ≠ 0) (hr1 : r ≤ 1) (f : α → E)
    {s u t : α} (hsu : s ≤ u) (hut : u ≤ t) :
    rEVariationOn r f (Icc s u) ^ r.toReal + rEVariationOn r f (Icc u t) ^ r.toReal =
      rEVariationOn r f (Icc s t) ^ r.toReal := by
  have hr' : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hr1
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr hr'
  have hr1' : r.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hr1
  refine le_antisymm (rEVariationOn.rpow_Icc_add_Icc_le hr hr' f hsu hut) ?_
  rw [rEVariationOn_rpow_le_iff hr hr']
  intro n v hv hvs
  rcases sum_rpow_split_at hr hr' f hsu hut n hv hvs with h | ⟨k, _, _, _, hsplit, hL, hR⟩
  · exact h
  have hmid : edist (f (v (k + 1))) (f (v k)) ^ r.toReal ≤
      edist (f u) (f (v k)) ^ r.toReal + edist (f (v (k + 1))) (f u) ^ r.toReal := by
    calc edist (f (v (k + 1))) (f (v k)) ^ r.toReal
        ≤ (edist (f (v (k + 1))) (f u) + edist (f u) (f (v k))) ^ r.toReal :=
          ENNReal.rpow_le_rpow (edist_triangle (f (v (k + 1))) (f u) (f (v k))) hrpos.le
      _ ≤ edist (f (v (k + 1))) (f u) ^ r.toReal + edist (f u) (f (v k)) ^ r.toReal :=
          ENNReal.rpow_add_le_add_rpow _ _ hrpos.le hr1'
      _ = _ := add_comm _ _
  calc ∑ i ∈ Finset.range n, edist (f (v (i + 1))) (f (v i)) ^ r.toReal
      = (∑ i ∈ Finset.range k, edist (f (v (i + 1))) (f (v i)) ^ r.toReal) +
          edist (f (v (k + 1))) (f (v k)) ^ r.toReal +
          ∑ i ∈ Finset.Ico (k + 1) n, edist (f (v (i + 1))) (f (v i)) ^ r.toReal := hsplit
    _ ≤ ((∑ i ∈ Finset.range k, edist (f (v (i + 1))) (f (v i)) ^ r.toReal) +
            edist (f u) (f (v k)) ^ r.toReal) +
          (edist (f (v (k + 1))) (f u) ^ r.toReal +
            ∑ i ∈ Finset.Ico (k + 1) n, edist (f (v (i + 1))) (f (v i)) ^ r.toReal) := by
        calc _ ≤ (∑ i ∈ Finset.range k, edist (f (v (i + 1))) (f (v i)) ^ r.toReal) +
                (edist (f u) (f (v k)) ^ r.toReal + edist (f (v (k + 1))) (f u) ^ r.toReal) +
                ∑ i ∈ Finset.Ico (k + 1) n, edist (f (v (i + 1))) (f (v i)) ^ r.toReal := by gcongr
          _ = _ := by ac_rfl
    _ ≤ _ := add_le_add hL hR

/-- **Right-extension subadditivity bound.** For `1 ≤ r < ∞` and `s ≤ u ≤ t`, extending `[s, u]`
to `[s, t]` increases `rEVariationOn r f (Icc · ·) ^ r` by at most the `r`-th power of the
`r`-variation on `[u, t]` plus a first-order error term: writing `V x y` for the (unpowered)
variation `rEVariationOn r f (Icc x y)`, that error term is `r * (V s u + V u t) ^ (r - 1) * V u t`,
a multiple of `V u t`. -/
theorem rEVariationOn.rpow_Icc_le_add_right {r : ℝ≥0∞} (hr : 1 ≤ r) (hr' : r ≠ ⊤) (f : α → E)
    {s u t : α} (hsu : s ≤ u) (hut : u ≤ t) :
    rEVariationOn r f (Icc s t) ^ r.toReal ≤
      rEVariationOn r f (Icc s u) ^ r.toReal + rEVariationOn r f (Icc u t) ^ r.toReal +
        r * (rEVariationOn r f (Icc s u) + rEVariationOn r f (Icc u t)) ^ (r.toReal - 1) *
          rEVariationOn r f (Icc u t) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hr1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr' hr
  have hp0 : 0 < r.toReal := zero_lt_one.trans_le hr1
  by_cases hV₁ : rEVariationOn r f (Icc s u) = ⊤
  · simp [hV₁, ENNReal.top_rpow_of_pos hp0]
  by_cases hV₂ : rEVariationOn r f (Icc u t) = ⊤
  · simp [hV₂, ENNReal.top_rpow_of_pos hp0]
  rw [rEVariationOn_rpow_le_iff hr0 hr']
  intro n v hv hvs
  rcases sum_rpow_split_at hr0 hr' f hsu hut n hv hvs with h | ⟨k, _, hvk, hvk1, hsplit, hL, hR⟩
  · exact h.trans le_self_add
  set A := edist (f u) (f (v k))
  set B := edist (f (v (k + 1))) (f u)
  have hA : A ≤ rEVariationOn r f (Icc s u) := rEVariationOn.edist_le hr0 f ⟨hsu, le_rfl⟩ hvk
  have hB : B ≤ rEVariationOn r f (Icc u t) := rEVariationOn.edist_le hr0 f hvk1 ⟨le_rfl, hut⟩
  have hAf : A ≠ ⊤ := ne_top_of_le_ne_top hV₁ hA
  have hBf : B ≠ ⊤ := ne_top_of_le_ne_top hV₂ hB
  have hAB : (A + B) ^ r.toReal ≤ A ^ r.toReal + r * (A + B) ^ (r.toReal - 1) * B := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ← ENNReal.toReal_rpow,
      ← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_add hAf hBf]
    have htan := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow hr1 (u := A.toReal)
      (v := A.toReal + B.toReal) ENNReal.toReal_nonneg (by positivity)
    rw [sub_add_cancel_left] at htan
    linarith
  let err := r * (rEVariationOn r f (Icc s u) + rEVariationOn r f (Icc u t)) ^ (r.toReal - 1) *
    rEVariationOn r f (Icc u t)
  have hmid : edist (f (v (k + 1))) (f (v k)) ^ r.toReal ≤ A ^ r.toReal + err := by
    have htri : edist (f (v (k + 1))) (f (v k)) ≤ A + B := by
      rw [add_comm A B]; exact edist_triangle (f (v (k + 1))) (f u) (f (v k))
    have := sub_nonneg.2 hr1
    exact (ENNReal.rpow_le_rpow htri hp0.le).trans (hAB.trans (by dsimp only [err]; gcongr))
  rw [hsplit]
  calc (∑ i ∈ Finset.range k, edist (f (v (i + 1))) (f (v i)) ^ r.toReal) +
          edist (f (v (k + 1))) (f (v k)) ^ r.toReal +
          ∑ i ∈ Finset.Ico (k + 1) n, edist (f (v (i + 1))) (f (v i)) ^ r.toReal
      ≤ (∑ i ∈ Finset.range k, edist (f (v (i + 1))) (f (v i)) ^ r.toReal) + (A ^ r.toReal + err) +
          ∑ i ∈ Finset.Ico (k + 1) n, edist (f (v (i + 1))) (f (v i)) ^ r.toReal := by gcongr
    _ = ((∑ i ∈ Finset.range k, edist (f (v (i + 1))) (f (v i)) ^ r.toReal) + A ^ r.toReal) +
          (∑ i ∈ Finset.Ico (k + 1) n, edist (f (v (i + 1))) (f (v i)) ^ r.toReal) + err := by
        ac_rfl
    _ ≤ _ := add_le_add_left (add_le_add hL (le_add_self.trans hR)) err

/-- **Left-extension subadditivity bound.** For `1 ≤ r < ∞` and `s ≤ u ≤ t`, extending `[u, t]`
to `[s, t]` increases `rEVariationOn r f (Icc · ·) ^ r` by at most the `r`-th power of the
`r`-variation on `[s, u]` plus a first-order error term: writing `V x y` for the (unpowered)
variation `rEVariationOn r f (Icc x y)`, that error term is `r * (V s u + V u t) ^ (r - 1) * V s u`,
a multiple of `V s u`. -/
theorem rEVariationOn.rpow_Icc_le_add_left {r : ℝ≥0∞} (hr : 1 ≤ r) (hr' : r ≠ ⊤) (f : α → E)
    {s u t : α} (hsu : s ≤ u) (hut : u ≤ t) :
    rEVariationOn r f (Icc s t) ^ r.toReal ≤
      rEVariationOn r f (Icc s u) ^ r.toReal + rEVariationOn r f (Icc u t) ^ r.toReal +
        r * (rEVariationOn r f (Icc s u) + rEVariationOn r f (Icc u t)) ^ (r.toReal - 1) *
          rEVariationOn r f (Icc s u) := by
  have h := rEVariationOn.rpow_Icc_le_add_right hr hr' (f ∘ OrderDual.ofDual)
    (s := OrderDual.toDual t) (u := OrderDual.toDual u) (t := OrderDual.toDual s) hut hsu
  have hIcc (x y : α) :
      rEVariationOn r (f ∘ OrderDual.ofDual) (Icc (OrderDual.toDual y) (OrderDual.toDual x)) =
        rEVariationOn r f (Icc x y) := by
    rw [Set.Icc_toDual, rEVariationOn.comp_ofDual]
  simp only [hIcc] at h
  exact h.trans_eq (by ac_rfl)

/-- Unified extension modulus for `rEVariationOn r X (Icc · ·) ^ r.toReal` across all
`0 < r < ∞`. -/
private def extErr (r M δ : ℝ≥0∞) : ℝ≥0∞ :=
  if 1 ≤ r then δ ^ r.toReal + r * (M + δ) ^ (r.toReal - 1) * δ else δ ^ r.toReal

private theorem rpow_Icc_le_add_extErr_right {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) (f : α → E)
    {s u t : α} (hsu : s ≤ u) (hut : u ≤ t) {M : ℝ≥0∞} (hM : rEVariationOn r f (Icc s u) ≤ M) :
    rEVariationOn r f (Icc s t) ^ r.toReal ≤
      rEVariationOn r f (Icc s u) ^ r.toReal + extErr r M (rEVariationOn r f (Icc u t)) := by
  unfold extErr
  split_ifs with hr1
  · have := sub_nonneg.2 (by simpa using ENNReal.toReal_mono hr' hr1 : 1 ≤ r.toReal)
    calc rEVariationOn r f (Icc s t) ^ r.toReal
        ≤ rEVariationOn r f (Icc s u) ^ r.toReal + rEVariationOn r f (Icc u t) ^ r.toReal +
            r * (rEVariationOn r f (Icc s u) + rEVariationOn r f (Icc u t)) ^ (r.toReal - 1) *
              rEVariationOn r f (Icc u t) :=
          rEVariationOn.rpow_Icc_le_add_right hr1 hr' f hsu hut
      _ ≤ _ := by rw [add_assoc]; gcongr
  · rw [rEVariationOn.rpow_Icc_add_Icc hr (le_of_not_ge hr1) f hsu hut]

private theorem rpow_Icc_le_add_extErr_left {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) (f : α → E)
    {s u t : α} (hsu : s ≤ u) (hut : u ≤ t) {M : ℝ≥0∞} (hM : rEVariationOn r f (Icc u t) ≤ M) :
    rEVariationOn r f (Icc s t) ^ r.toReal ≤
      rEVariationOn r f (Icc u t) ^ r.toReal + extErr r M (rEVariationOn r f (Icc s u)) := by
  unfold extErr
  split_ifs with hr1
  · have := sub_nonneg.2 (by simpa using ENNReal.toReal_mono hr' hr1 : 1 ≤ r.toReal)
    calc rEVariationOn r f (Icc s t) ^ r.toReal
        ≤ rEVariationOn r f (Icc s u) ^ r.toReal + rEVariationOn r f (Icc u t) ^ r.toReal +
            r * (rEVariationOn r f (Icc s u) + rEVariationOn r f (Icc u t)) ^ (r.toReal - 1) *
              rEVariationOn r f (Icc s u) :=
          rEVariationOn.rpow_Icc_le_add_left hr1 hr' f hsu hut
      _ ≤ _ := by
          rw [add_comm (rEVariationOn r f (Icc s u) ^ r.toReal), add_assoc,
            add_comm (rEVariationOn r f (Icc s u))]
          gcongr
  · rw [add_comm, rEVariationOn.rpow_Icc_add_Icc hr (le_of_not_ge hr1) f hsu hut]

/-- Two-sided extension bound: for `s₁ ≤ s₂ ≤ t₂ ≤ t₁` inside `[a, b]`, the `r`-th power of the
`r`-variation on `[s₁, t₁]` exceeds that on `[s₂, t₂]` by at most the sum of the right and left
extension moduli. -/
private theorem rpow_Icc_le_of_nested {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) (f : α → E)
    {a b s₁ s₂ t₂ t₁ : α} (hs₁ : a ≤ s₁) (hs : s₁ ≤ s₂) (hmid : s₂ ≤ t₂) (ht : t₂ ≤ t₁)
    (ht₁ : t₁ ≤ b) :
    rEVariationOn r f (Icc s₁ t₁) ^ r.toReal ≤ rEVariationOn r f (Icc s₂ t₂) ^ r.toReal +
      (extErr r (rEVariationOn r f (Icc a b)) (rEVariationOn r f (Icc t₂ t₁)) +
        extErr r (rEVariationOn r f (Icc a b)) (rEVariationOn r f (Icc s₁ s₂))) := by
  have h1 := rpow_Icc_le_add_extErr_left hr hr' f hs (hmid.trans ht)
    (rEVariationOn.mono r f (Icc_subset_Icc (hs₁.trans hs) ht₁))
  have h2 := rpow_Icc_le_add_extErr_right hr hr' f hmid ht
    (rEVariationOn.mono r f (Icc_subset_Icc (hs₁.trans hs) (ht.trans ht₁)))
  rw [← add_assoc]
  exact h1.trans (by gcongr)

end Straddling

section Continuity

variable {α E : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
  [TopologicalSpace E] [WeakPseudoEMetricSpace E]

/-- On an interval `[s, t]` where `X` is continuous and of finite `r`-variation, any strict lower
bound for `rEVariationOn r X (Icc s t) ^ r.toReal` is already achieved on `[s', t]` for some
`s' ∈ (s, t)`. -/
private theorem exists_lt_rEVariationOn_rpow_Icc_left {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤)
    {X : α → E} {s t : α} (hst : s < t) (hX : ContinuousOn X (Icc s t))
    (hfin : rEVariationOn r X (Icc s t) ≠ ⊤) {c : ℝ≥0∞}
    (hc : c < rEVariationOn r X (Icc s t) ^ r.toReal) :
    ∃ s' ∈ Ioo s t, c < rEVariationOn r X (Icc s' t) ^ r.toReal := by
  rw [rEVariationOn_rpow_eq_iSup hr hr', lt_iSup_iff] at hc
  obtain ⟨⟨n, ⟨u, hu, hus⟩⟩, hcu⟩ := hc
  have : (𝓝[Ioo s t] s).NeBot := left_nhdsWithin_Ioo_neBot hst
  have hmem (s' : α) (hs' : s' ∈ Icc s t) (j : ℕ) : max s' (u j) ∈ Icc s t :=
    ⟨le_max_of_le_right (hus j).1, max_le hs'.2 (hus j).2⟩
  have hmax (j : ℕ) : ContinuousOn (fun s' : α ↦ X (max s' (u j))) (Icc s t) :=
    hX.comp' (continuous_max.continuousOn.comp' (continuousOn_id.prodMk continuousOn_const)
      (fun _ _ ↦ Set.mem_univ _)) (fun s' hs' ↦ hmem s' hs' j)
  -- The image of `[s, t]` has finite diameter, so `edist` is continuous on its square.
  have hed : ContinuousOn (fun q : E × E ↦ edist q.1 q.2) ((X '' Icc s t) ×ˢ (X '' Icc s t)) :=
    continuousOn_edist_of_pairwise_ne_top (by
      rintro _ ⟨a, hp, rfl⟩ _ ⟨b, hq, rfl⟩ _
      exact ne_top_of_le_ne_top hfin (rEVariationOn.edist_le hr X hp hq))
  have hinc (i : ℕ) : Tendsto (fun s' ↦ edist (X (max s' (u (i + 1)))) (X (max s' (u i))))
      (𝓝[Icc s t] s) (𝓝 (edist (X (u (i + 1))) (X (u i)))) := by
    have hcomp := (hed.comp' ((hmax (i + 1)).prodMk (hmax i))
      (fun s' hs' ↦ ⟨⟨max s' (u (i + 1)), hmem s' hs' (i + 1), rfl⟩,
        ⟨max s' (u i), hmem s' hs' i, rfl⟩⟩)).continuousWithinAt
      (left_mem_Icc.2 hst.le)
    simpa only [max_eq_right (hus _).1] using hcomp.tendsto
  have hsum : Tendsto
      (fun s' ↦ ∑ i ∈ Finset.range n, edist (X (max s' (u (i + 1)))) (X (max s' (u i))) ^ r.toReal)
      (𝓝[Ioo s t] s)
      (𝓝 (∑ i ∈ Finset.range n, edist (X (u (i + 1))) (X (u i)) ^ r.toReal)) :=
    tendsto_finsetSum (Finset.range n) fun i _ ↦
      ((hinc i).mono_left (nhdsWithin_mono s Ioo_subset_Icc_self)).ennrpow_const r.toReal
  have hev := (hsum.eventually (lt_mem_nhds hcu)).and self_mem_nhdsWithin
  obtain ⟨s', hs'lt, hs'mem⟩ := hev.exists
  refine ⟨s', hs'mem, hs'lt.trans_le ?_⟩
  exact rEVariationOn.sum_rpow_le hr hr' X n (fun i j hij ↦ max_le_max_left s' (hu hij))
    fun i ↦ ⟨le_max_left _ _, max_le hs'mem.2.le (hus i).2⟩

/-- For a continuous path `X` of finite `r`-variation on `[a, b]` (`0 < r < ∞`) and `a ≤ x < b`,
there exists `y₀ ∈ (x, b]` with `rEVariationOn r X (Icc x y₀) ≤ ε`. -/
private theorem exists_rEVariationOn_Icc_le {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) {a b : α}
    {X : α → E} (hX : ContinuousOn X (Icc a b)) (hfin : rEVariationOn r X (Icc a b) ≠ ⊤)
    {x : α} (hax : a ≤ x) (hxb : x < b) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ y₀ ∈ Ioc x b, rEVariationOn r X (Icc x y₀) ≤ ε := by
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr hr'
  by_contra hno
  push Not at hno
  set δ : ℝ≥0∞ := min (ε ^ r.toReal) 1
  have hδpos : 0 < δ := lt_min (by
    rcases eq_or_ne ε ⊤ with rfl | hεtop
    · rw [ENNReal.top_rpow_of_pos hrpos]; simp
    · exact ENNReal.rpow_pos hε hεtop) zero_lt_one
  have hδlt : ∀ y ∈ Ioc x b, δ < rEVariationOn r X (Icc x y) ^ r.toReal := fun y hy ↦
    (min_le_left _ _).trans_lt ((ENNReal.rpow_lt_rpow_iff hrpos).2 (hno y hy))
  have hstep : ∀ y : Ioc x b, ∃ z : Ioc x b,
      z.val < y.val ∧ δ < rEVariationOn r X (Icc z.val y.val) ^ r.toReal := fun y ↦ by
    obtain ⟨z, hz, hlt⟩ := exists_lt_rEVariationOn_rpow_Icc_left hr hr' y.property.1
      (hX.mono (Icc_subset_Icc hax y.property.2))
      (ne_top_of_le_ne_top hfin (rEVariationOn.mono r X (Icc_subset_Icc hax y.property.2)))
      (hδlt y.val y.property)
    exact ⟨⟨z, hz.1, hz.2.le.trans y.property.2⟩, hz.2, hlt⟩
  let seq : ℕ → Ioc x b := Nat.rec ⟨b, hxb, le_rfl⟩ fun _ y ↦ (hstep y).choose
  have hbound : ∀ N : ℕ, (N : ℝ≥0∞) * δ ≤ rEVariationOn r X (Icc (seq N).val b) ^ r.toReal := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hspec := (hstep (seq N)).choose_spec
      calc ((N + 1 : ℕ) : ℝ≥0∞) * δ = (N : ℝ≥0∞) * δ + δ := by push_cast; ring
        _ ≤ rEVariationOn r X (Icc (seq N).val b) ^ r.toReal +
              rEVariationOn r X (Icc (seq (N + 1)).val (seq N).val) ^ r.toReal :=
            add_le_add ih hspec.2.le
        _ ≤ rEVariationOn r X (Icc (seq (N + 1)).val b) ^ r.toReal := by
            rw [add_comm]
            exact rEVariationOn.rpow_Icc_add_Icc_le hr hr' X hspec.1.le (seq N).property.2
  have hfinp : rEVariationOn r X (Icc a b) ^ r.toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hrpos.le hfin
  have hδtop : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt ((rEVariationOn r X (Icc a b) ^ r.toReal).toReal / δ.toReal)
  have hle : (N : ℝ≥0∞) * δ ≤ rEVariationOn r X (Icc a b) ^ r.toReal :=
    (hbound N).trans (ENNReal.rpow_le_rpow
      (rEVariationOn.mono r X (Icc_subset_Icc (hax.trans (seq N).property.1.le) le_rfl)) hrpos.le)
  have hreal : (N : ℝ) * δ.toReal ≤ (rEVariationOn r X (Icc a b) ^ r.toReal).toReal := by
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono hfinp hle
  exact absurd ((div_lt_iff₀ (ENNReal.toReal_pos hδpos.ne' hδtop)).1 hN) (not_lt.2 hreal)

/-- **Diagonal vanishing (right).** For a continuous path `X` of finite `r`-variation on `[a, b]`
with `0 < r < ∞`, `rEVariationOn r X (Icc x y) → 0` as `y → x` within `[a, b]`. -/
theorem tendsto_rEVariationOn_Icc_right_zero {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) {a b : α}
    {X : α → E} (hX : ContinuousOn X (Icc a b)) (hfin : rEVariationOn r X (Icc a b) ≠ ⊤)
    {x : α} (hx : x ∈ Icc a b) :
    Tendsto (fun y ↦ rEVariationOn r X (Icc x y)) (𝓝[Icc a b] x) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases hx.2.eq_or_lt with rfl | hxb
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rcases hy.2.eq_or_lt with rfl | hlt
    · simp
    · simp [Icc_eq_empty_of_lt hlt]
  · obtain ⟨y₀, hy₀, hle⟩ := exists_rEVariationOn_Icc_le hr hr' hX hfin hx.1 hxb hε
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hy₀.1)] with y hy
    exact (rEVariationOn.mono r X (Icc_subset_Icc_right hy.le)).trans hle

/-- **Diagonal vanishing (left).** For a continuous path `X` of finite `r`-variation on `[a, b]`
with `0 < r < ∞`, `rEVariationOn r X (Icc y x) → 0` as `y → x` within `[a, b]`. -/
theorem tendsto_rEVariationOn_Icc_left_zero {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) {a b : α}
    {X : α → E} (hX : ContinuousOn X (Icc a b)) (hfin : rEVariationOn r X (Icc a b) ≠ ⊤)
    {x : α} (hx : x ∈ Icc a b) :
    Tendsto (fun y ↦ rEVariationOn r X (Icc y x)) (𝓝[Icc a b] x) (𝓝 0) := by
  have hX' :
      ContinuousOn (X ∘ OrderDual.ofDual) (Icc (OrderDual.toDual b) (OrderDual.toDual a)) := by
    rw [Set.Icc_toDual]
    exact hX.comp continuous_ofDual.continuousOn (mapsTo_preimage _ _)
  have hfin' : rEVariationOn r (X ∘ OrderDual.ofDual)
      (Icc (OrderDual.toDual b) (OrderDual.toDual a)) ≠ ⊤ := by
    rw [Set.Icc_toDual, rEVariationOn.comp_ofDual]
    exact hfin
  have hx' : OrderDual.toDual x ∈ Icc (OrderDual.toDual b) (OrderDual.toDual a) := ⟨hx.2, hx.1⟩
  have h := tendsto_rEVariationOn_Icc_right_zero hr hr' hX' hfin' hx'
  have hmap : Tendsto (OrderDual.toDual : α → αᵒᵈ) (𝓝[Icc a b] x)
      (𝓝[Icc (OrderDual.toDual b) (OrderDual.toDual a)] OrderDual.toDual x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_toDual.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun y hy ↦ ⟨hy.2, hy.1⟩)
  refine (h.comp hmap).congr fun y ↦ ?_
  simp only [Function.comp_apply, Set.Icc_toDual, rEVariationOn.comp_ofDual]

omit [LinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
  [TopologicalSpace E] [WeakPseudoEMetricSpace E] in
private theorem tendsto_extErr_zero {ι : Type*} {l : Filter ι} {r M : ℝ≥0∞}
    (hr : r ≠ 0) (hr' : r ≠ ⊤) (hM : M ≠ ⊤) {δ : ι → ℝ≥0∞} (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun i ↦ extErr r M (δ i)) l (𝓝 0) := by
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr hr'
  have h1 : Tendsto (fun i ↦ δ i ^ r.toReal) l (𝓝 0) := by
    simpa [ENNReal.zero_rpow_of_pos hrpos] using hδ.ennrpow_const r.toReal
  unfold extErr
  split_ifs with hr1
  · have hsub : 0 ≤ r.toReal - 1 := sub_nonneg.2 (by simpa using ENNReal.toReal_mono hr' hr1)
    have h2 : Tendsto (fun i ↦ r * (M + δ i) ^ (r.toReal - 1) * δ i) l (𝓝 0) := by
      have hfac : Tendsto (fun i ↦ r * (M + δ i) ^ (r.toReal - 1)) l
          (𝓝 (r * M ^ (r.toReal - 1))) := by
        refine ENNReal.Tendsto.const_mul ?_ (Or.inr hr')
        simpa using (tendsto_const_nhds.add hδ).ennrpow_const (r.toReal - 1)
      have hne : r * M ^ (r.toReal - 1) ≠ ⊤ :=
        ENNReal.mul_ne_top hr' (ENNReal.rpow_ne_top_of_nonneg hsub hM)
      simpa using ENNReal.Tendsto.mul hfac (Or.inr ENNReal.zero_ne_top) hδ (Or.inr hne)
    simpa using h1.add h2
  · exact h1

/-- Upper-semicontinuity bound on the simplex near `(s, t)`. -/
private theorem eventually_rpow_Icc_le_add {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) {a b s t : α}
    {X : α → E} (hX : ContinuousOn X (Icc a b)) (hfin : rEVariationOn r X (Icc a b) ≠ ⊤)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ p : α × α in 𝓝[{p | p ∈ Icc a b ×ˢ Icc a b ∧ p.1 ≤ p.2}] (s, t),
      rEVariationOn r X (Icc p.1 p.2) ^ r.toReal ≤ rEVariationOn r X (Icc s t) ^ r.toReal + ε := by
  set T : Set (α × α) := {p | p ∈ Icc a b ×ˢ Icc a b ∧ p.1 ≤ p.2}
  set M := rEVariationOn r X (Icc a b)
  have hmin_s : Tendsto (fun p : α × α ↦ min s p.1) (𝓝[T] (s, t)) (𝓝[Icc a b] s) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun p : α × α ↦ min s p.1) := continuous_const.min continuous_fst
      simpa using (hcont.continuousAt (x := (s, t))).tendsto.mono_left (nhdsWithin_le_nhds (s := T))
    · filter_upwards [self_mem_nhdsWithin] with p (hp : p ∈ T)
      exact ⟨le_min hs.1 hp.1.1.1, (min_le_left _ _).trans hs.2⟩
  have hmax_t : Tendsto (fun p : α × α ↦ max t p.2) (𝓝[T] (s, t)) (𝓝[Icc a b] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun p : α × α ↦ max t p.2) := continuous_const.max continuous_snd
      simpa using (hcont.continuousAt (x := (s, t))).tendsto.mono_left (nhdsWithin_le_nhds (s := T))
    · filter_upwards [self_mem_nhdsWithin] with p (hp : p ∈ T)
      exact ⟨ht.1.trans (le_max_left _ _), max_le ht.2 hp.1.2.2⟩
  have herr : Tendsto (fun p : α × α ↦
      extErr r M (rEVariationOn r X (Icc t (max t p.2))) +
        extErr r M (rEVariationOn r X (Icc (min s p.1) s))) (𝓝[T] (s, t)) (𝓝 0) := by
    simpa using (tendsto_extErr_zero hr hr' hfin
      ((tendsto_rEVariationOn_Icc_right_zero hr hr' hX hfin ht).comp hmax_t)).add
      (tendsto_extErr_zero hr hr' hfin
        ((tendsto_rEVariationOn_Icc_left_zero hr hr' hX hfin hs).comp hmin_s))
  filter_upwards [ENNReal.tendsto_nhds_zero.1 herr ε hε, self_mem_nhdsWithin] with p hεp
    (hp : p ∈ T)
  have h1 : rEVariationOn r X (Icc p.1 p.2) ^ r.toReal ≤
      rEVariationOn r X (Icc (min s p.1) (max t p.2)) ^ r.toReal :=
    ENNReal.rpow_le_rpow
      (rEVariationOn.mono r X (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)))
      (ENNReal.toReal_pos hr hr').le
  have h2 := rpow_Icc_le_of_nested hr hr' X (le_min hs.1 hp.1.1.1) (min_le_left s p.1) hst
    (le_max_left t p.2) (max_le ht.2 hp.1.2.2)
  exact (h1.trans h2).trans (by gcongr)

/-- Lower-semicontinuity bound on the simplex near `(s, t)` when `s < t`. -/
private theorem eventually_sub_le_rpow_Icc {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) {a b s t : α}
    {X : α → E} (hX : ContinuousOn X (Icc a b)) (hfin : rEVariationOn r X (Icc a b) ≠ ⊤)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hlt : s < t) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ p : α × α in 𝓝[{p | p ∈ Icc a b ×ˢ Icc a b ∧ p.1 ≤ p.2}] (s, t),
      rEVariationOn r X (Icc s t) ^ r.toReal - ε ≤ rEVariationOn r X (Icc p.1 p.2) ^ r.toReal := by
  set T : Set (α × α) := {p | p ∈ Icc a b ×ˢ Icc a b ∧ p.1 ≤ p.2}
  set M := rEVariationOn r X (Icc a b)
  obtain ⟨m, hsm, hmt⟩ := exists_between hlt
  have hmax_s : Tendsto (fun p : α × α ↦ max s p.1) (𝓝[T] (s, t)) (𝓝[Icc a b] s) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun p : α × α ↦ max s p.1) := continuous_const.max continuous_fst
      simpa using (hcont.continuousAt (x := (s, t))).tendsto.mono_left (nhdsWithin_le_nhds (s := T))
    · filter_upwards [self_mem_nhdsWithin] with p (hp : p ∈ T)
      exact ⟨hs.1.trans (le_max_left _ _), max_le hs.2 hp.1.1.2⟩
  have hmin_t : Tendsto (fun p : α × α ↦ min t p.2) (𝓝[T] (s, t)) (𝓝[Icc a b] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun p : α × α ↦ min t p.2) := continuous_const.min continuous_snd
      simpa using (hcont.continuousAt (x := (s, t))).tendsto.mono_left (nhdsWithin_le_nhds (s := T))
    · filter_upwards [self_mem_nhdsWithin] with p (hp : p ∈ T)
      exact ⟨le_min ht.1 hp.1.2.1, (min_le_left _ _).trans ht.2⟩
  have herr : Tendsto (fun p : α × α ↦
      extErr r M (rEVariationOn r X (Icc (min t p.2) t)) +
        extErr r M (rEVariationOn r X (Icc s (max s p.1)))) (𝓝[T] (s, t)) (𝓝 0) := by
    simpa using (tendsto_extErr_zero hr hr' hfin
      ((tendsto_rEVariationOn_Icc_left_zero hr hr' hX hfin ht).comp hmin_t)).add
      (tendsto_extErr_zero hr hr' hfin
        ((tendsto_rEVariationOn_Icc_right_zero hr hr' hX hfin hs).comp hmax_s))
  have hm1 : ∀ᶠ p : α × α in 𝓝[T] (s, t), p.1 < m :=
    ((continuous_fst.continuousAt (x := (s, t))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := T))).eventually (Iio_mem_nhds hsm)
  have hm2 : ∀ᶠ p : α × α in 𝓝[T] (s, t), m < p.2 :=
    ((continuous_snd.continuousAt (x := (s, t))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := T))).eventually (Ioi_mem_nhds hmt)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 herr ε hε, hm1, hm2] with p hεlo h1 h2
  have hle : max s p.1 ≤ min t p.2 := (max_le hsm.le h1.le).trans (le_min hmt.le h2.le)
  have hnest := rpow_Icc_le_of_nested hr hr' X hs.1 (le_max_left s p.1) hle (min_le_left t p.2) ht.2
  have hsub : rEVariationOn r X (Icc (max s p.1) (min t p.2)) ^ r.toReal ≤
      rEVariationOn r X (Icc p.1 p.2) ^ r.toReal :=
    ENNReal.rpow_le_rpow
      (rEVariationOn.mono r X (Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)))
      (ENNReal.toReal_pos hr hr').le
  exact tsub_le_iff_right.2 (hnest.trans (by gcongr))

/-- **Joint continuity of the `r`-th power of the `r`-variation** (Friz–Victoir, Proposition 5.8,
p. 80). For a continuous path `X` of finite `r`-variation on `[a, b]` with `0 < r < ∞`,
`(s, t) ↦ rEVariationOn r X (Icc s t) ^ r.toReal` is continuous on the simplex
`{p ∈ Icc a b ×ˢ Icc a b | p.1 ≤ p.2}`. -/
theorem continuousOn_rEVariationOn_rpow_Icc {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) {a b : α}
    {X : α → E} (hX : ContinuousOn X (Icc a b)) (hfin : rEVariationOn r X (Icc a b) ≠ ⊤) :
    ContinuousOn (fun p : α × α ↦ rEVariationOn r X (Icc p.1 p.2) ^ r.toReal)
      {p | p ∈ Icc a b ×ˢ Icc a b ∧ p.1 ≤ p.2} := by
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr hr'
  rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hst⟩
  dsimp only at hs ht hst
  have hfin_st : rEVariationOn r X (Icc s t) ^ r.toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hrpos.le
      (ne_top_of_le_ne_top hfin (rEVariationOn.mono r X (Icc_subset_Icc hs.1 ht.2)))
  rw [ContinuousWithinAt, ENNReal.tendsto_nhds hfin_st]
  intro ε hε
  have hhi := eventually_rpow_Icc_le_add hr hr' hX hfin hs ht hst hε
  rcases hst.eq_or_lt with rfl | hlt
  · filter_upwards [hhi] with p hp
    exact ⟨by simp [ENNReal.zero_rpow_of_pos hrpos], hp⟩
  · filter_upwards [eventually_sub_le_rpow_Icc hr hr' hX hfin hs ht hlt hε, hhi] with p hlo hhi'
    exact ⟨hlo, hhi'⟩

/-- Joint continuity of the `r`-variation `(s, t) ↦ rEVariationOn r X (Icc s t)` on the simplex
of `[a, b]`, for a continuous path `X` of finite `r`-variation with `0 < r < ∞`. -/
theorem continuousOn_rEVariationOn_Icc {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) {a b : α}
    {X : α → E} (hX : ContinuousOn X (Icc a b)) (hfin : rEVariationOn r X (Icc a b) ≠ ⊤) :
    ContinuousOn (fun p : α × α ↦ rEVariationOn r X (Icc p.1 p.2))
      {p | p ∈ Icc a b ×ˢ Icc a b ∧ p.1 ≤ p.2} := by
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr hr'
  have h := (ENNReal.continuous_rpow_const (y := r.toReal⁻¹)).comp_continuousOn
    (continuousOn_rEVariationOn_rpow_Icc hr hr' hX hfin)
  refine h.congr fun p _ ↦ ?_
  simp only [Function.comp_apply, ← ENNReal.rpow_mul, mul_inv_cancel₀ hrpos.ne', ENNReal.rpow_one]

end Continuity

end TauCeti
