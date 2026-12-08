/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.SuccPred.Int
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Integer levels of functions with controlled slope

A continuous function `G : ℝ → ℝ` whose difference quotients lie between two positive constants
`μ ≤ P` takes every integer value `n` at a point `s n`, and consecutive points are at least `1 / P`
apart (`Continuous.exists_eq_intCast_of_slope_mem_Icc`).

A sequence `s : ℤ → ℝ` whose consecutive terms are at least `δ > 0` apart is strictly increasing
and tends to `±∞` at `±∞`, and the intervals `[f (s n), f (s n + δ))` are pairwise disjoint for
every monotone `f`.

## Main results

* `Continuous.exists_eq_intCast_of_slope_mem_Icc`: the integer level points of a continuous
  function with difference quotients in `[μ, P]`, `0 < μ`, are at least `1 / P` apart.
* `TauCeti.strictMono_of_add_le_succ`, `TauCeti.tendsto_atTop_of_add_le_succ`,
  `TauCeti.tendsto_atBot_of_add_le_succ`: a sequence with `s n + δ ≤ s (n + 1)`, `δ > 0`, is
  strictly increasing and unbounded in both directions.
* `TauCeti.pairwise_disjoint_Ico_comp_of_add_le_succ`: for such a sequence with `δ ≥ 0` and
  monotone `f`, the intervals `[f (s n), f (s n + δ))` are pairwise disjoint.
-/

public section

open Filter Set

/-- A continuous `G : ℝ → ℝ` whose difference quotients lie in `[μ, P]`, `0 < μ`, takes every
integer value `n` at a point `s n`, and consecutive points are at least `1 / P` apart. -/
theorem Continuous.exists_eq_intCast_of_slope_mem_Icc {G : ℝ → ℝ} (hG : Continuous G) {μ P : ℝ}
    (hμ : 0 < μ)
    (hslope : ∀ s s', s ≤ s' → μ * (s' - s) ≤ G s' - G s ∧ G s' - G s ≤ P * (s' - s)) :
    ∃ s : ℤ → ℝ, (∀ n : ℤ, G (s n) = n) ∧ ∀ n : ℤ, s n + P⁻¹ ≤ s (n + 1) := by
  have htop : Tendsto G atTop atTop := by
    refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun s hs ↦ ?_)
      (tendsto_atTop_add_const_left _ (G 0) (tendsto_id.const_mul_atTop hμ))
    have := (hslope 0 s hs).1
    simp only [id, sub_zero] at this ⊢
    linarith
  have hbot : Tendsto G atBot atBot := by
    refine tendsto_atBot_mono' atBot ((eventually_le_atBot 0).mono fun s hs ↦ ?_)
      (tendsto_atBot_add_const_left _ (G 0) (tendsto_id.const_mul_atBot hμ))
    have := (hslope s 0 hs).1
    simp only [id, zero_sub] at this ⊢
    linarith
  choose s hs using fun n : ℤ ↦ hG.surjective htop hbot n
  refine ⟨s, hs, fun n ↦ ?_⟩
  have hμP : μ ≤ P := by
    have := hslope 0 1 zero_le_one
    simp only [sub_zero, mul_one] at this
    linarith
  have h1 : G (s (n + 1)) - G (s n) = 1 := by
    rw [hs, hs]
    push_cast
    ring
  have hle : s n ≤ s (n + 1) := by
    by_contra! hlt
    have := (hslope _ _ hlt.le).1
    nlinarith
  have := (hslope _ _ hle).2
  rw [h1] at this
  rw [← le_sub_iff_add_le', inv_le_iff_one_le_mul₀ (hμ.trans_le hμP), mul_comm]
  exact this

namespace TauCeti

variable {s : ℤ → ℝ} {δ : ℝ}

/-- A sequence whose consecutive terms are at least `δ > 0` apart is strictly increasing. -/
theorem strictMono_of_add_le_succ (hδ : 0 < δ) (hs : ∀ n : ℤ, s n + δ ≤ s (n + 1)) :
    StrictMono s :=
  strictMono_int_of_lt_succ fun n ↦ by linarith [hs n]

/-- A sequence whose consecutive terms are at least `δ` apart grows at least linearly:
`s n + N δ ≤ s (n + N)`. -/
theorem add_natCast_mul_le_of_add_le_succ (hs : ∀ n : ℤ, s n + δ ≤ s (n + 1)) (n : ℤ) (N : ℕ) :
    s n + N * δ ≤ s (n + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h := hs (n + N)
    push_cast at h ⊢
    rw [← add_assoc]
    linarith

/-- A sequence whose consecutive terms are at least `δ > 0` apart tends to `∞` at `∞`. -/
theorem tendsto_atTop_of_add_le_succ (hδ : 0 < δ) (hs : ∀ n : ℤ, s n + δ ≤ s (n + 1)) :
    Tendsto s atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (strictMono_of_add_le_succ hδ hs).monotone fun b ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_ge ((b - s 0) / δ)
  refine ⟨N, ?_⟩
  have h := add_natCast_mul_le_of_add_le_succ hs 0 N
  rw [div_le_iff₀ hδ] at hN
  rw [zero_add] at h
  linarith

/-- A sequence whose consecutive terms are at least `δ > 0` apart tends to `-∞` at `-∞`. -/
theorem tendsto_atBot_of_add_le_succ (hδ : 0 < δ) (hs : ∀ n : ℤ, s n + δ ≤ s (n + 1)) :
    Tendsto s atBot atBot := by
  refine tendsto_atBot_atBot_of_monotone (strictMono_of_add_le_succ hδ hs).monotone fun b ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_ge ((s 0 - b) / δ)
  refine ⟨-N, ?_⟩
  have h := add_natCast_mul_le_of_add_le_succ hs (-N) N
  rw [div_le_iff₀ hδ] at hN
  rw [neg_add_cancel] at h
  linarith

/-- If consecutive terms of `s` are at least `δ ≥ 0` apart and `f` is monotone, the intervals
`[f (s n), f (s n + δ))` are pairwise disjoint. -/
theorem pairwise_disjoint_Ico_comp_of_add_le_succ {f : ℝ → ℝ} (hf : Monotone f) (hδ : 0 ≤ δ)
    (hs : ∀ n : ℤ, s n + δ ≤ s (n + 1)) :
    Pairwise (Function.onFun Disjoint fun n ↦ Ico (f (s n)) (f (s n + δ))) := by
  -- the `n`-th interval lies in `[f (s n), f (s (n + 1)))`
  have hsub (n : ℤ) : Ico (f (s n)) (f (s n + δ)) ⊆ Ico ((f ∘ s) n) ((f ∘ s) (Order.succ n)) := by
    rw [Order.succ_eq_add_one]
    exact Ico_subset_Ico_right (hf (hs n))
  have hmono : Monotone s := monotone_int_of_le_succ fun n ↦ by linarith [hs n]
  exact fun m n hmn ↦ ((hf.comp hmono).pairwise_disjoint_on_Ico_succ hmn).mono (hsub m) (hsub n)

end TauCeti
