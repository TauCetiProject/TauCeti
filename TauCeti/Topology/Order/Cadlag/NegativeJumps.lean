/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.Instances.NNReal.UniformGrid
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# Negative jumps of a càdlàg real path on `[0, 1]`

A càdlàg real path `f : ℝ≥0 → ℝ` has no negative jump up to time `1` — that is,
`f.leftLim t ≤ f t` for all `t ∈ (0, 1]` — exactly when its increments over the uniform grid
`i / n`, `i < n`, are eventually bounded below by every negative number.

* `IsCadlag.eventually_forall_neg_lt_sub`: if every left limit is at most the value, then for every
  `ε > 0` all grid increments `f ((i + 1) / n) - f (i / n)`, `i < n`, exceed `-ε` once `n` is
  large.
* `IsCadlag.neg_le_sub_leftLim_of_frequently`: conversely, if the grid increments are at least `-ε`
  along a frequent set of grid sizes, then `f t - f.leftLim t ≥ -ε` at every time `t ≤ 1`.
* `IsCadlag.forall_leftLim_le_iff_eventually`: the two conditions are equivalent.

This is the pathwise no-negative-jump condition, as for spectrally positive Lévy processes.
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace IsCadlag

variable {f : ℝ≥0 → ℝ}

/-- If a càdlàg real path has no negative jump in `(0, 1]`, then for every `ε > 0` all increments
over the uniform grid `i / n`, `i < n`, of the interval `[0, 1]` are larger than `-ε` once `n` is
large enough. -/
theorem eventually_forall_neg_lt_sub (hf : IsCadlag f)
    (hj : ∀ t ∈ Ioc 0 1, Function.leftLim f t ≤ f t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i < n, -ε < f ((i + 1) / n : ℝ≥0) - f (i / n) := by
  obtain ⟨δ, hδpos, hδ⟩ := hf.exists_pos_forall_neg_lt_sub (S := (0 : ℝ≥0)) (T := 1) hj hε
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ (n : ℝ)⁻¹ < δ :=
    (eventually_ge_atTop 1).and <|
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδpos
  filter_upwards [hev] with n hn i hi
  have huv : (i / n : ℝ≥0) ≤ ((i + 1) / n : ℝ≥0) := by
    apply NNReal.coe_le_coe.1
    push_cast
    exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)
  have hi' : (i + 1 : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hi
  have hvT : ((i + 1) / n : ℝ≥0) ≤ 1 := div_le_one_of_le₀ hi' zero_le
  have hdist : dist ((i + 1) / n : ℝ≥0) (i / n : ℝ≥0) = (n : ℝ)⁻¹ :=
    NNReal.dist_add_one_div_div i n
  exact hδ (i / n : ℝ≥0) ((i + 1) / n : ℝ≥0) zero_le huv hvT (hdist.trans_lt hn.2)

/-- If the increments of a càdlàg real path over the uniform grids of `[0, 1]` are bounded below
by `-ε` along a frequent set of grid sizes, then `-ε ≤ f t - f.leftLim t` for every `t ≤ 1`. No
sign condition on `ε` is needed. -/
theorem neg_le_sub_leftLim_of_frequently (hf : IsCadlag f) {ε : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, ∀ i < n, -ε ≤ f ((i + 1) / n : ℝ≥0) - f (i / n))
    {t : ℝ≥0} (ht : t ≤ 1) : -ε ≤ f t - Function.leftLim f t := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
  · have hbot : IsBot (0 : ℝ≥0) := fun b => (zero_le : (0 : ℝ≥0) ≤ b)
    have hleft : Function.leftLim f (0 : ℝ≥0) = f 0 :=
      leftLim_eq_of_isBot (f := f) (a := (0 : ℝ≥0)) hbot
    rw [hleft, sub_self]
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ≥0) / n) atTop (𝓝[≥] (0 : ℝ≥0)) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ≥0),
        Eventually.of_forall fun _ => (zero_le : (0 : ℝ≥0) ≤ _)⟩
    have hf_right : Tendsto f (𝓝[≥] 0) (𝓝 (f 0)) :=
      continuousWithinAt_Ioi_iff_Ici.1 (hf.isRightContinuous 0)
    have hfreq : ∃ᶠ n : ℕ in atTop, -ε ≤ f ((1 : ℝ≥0) / n) - f 0 := by
      refine (h.and_eventually (eventually_gt_atTop 0)).mono fun n hn => ?_
      simpa using hn.1 0 hn.2
    have hlim : Tendsto (fun n : ℕ ↦ f ((1 : ℝ≥0) / n) - f 0) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self] using (hf_right.comp hinv).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ f 0) atTop (𝓝 (f 0)))
    exact ge_of_tendsto_of_frequently hlim hfreq
  · obtain ⟨i, hi, hlow, hhigh⟩ := NNReal.exists_tendsto_grid_div ht0 ht
    have hf_right : Tendsto f (𝓝[≥] t) (𝓝 (f t)) :=
      continuousWithinAt_Ioi_iff_Ici.1 (hf.isRightContinuous t)
    have hD : Tendsto (fun n ↦ f (((i n : ℝ≥0) + 1) / (n : ℝ≥0)) - f ((i n : ℝ≥0) / (n : ℝ≥0)))
        atTop (𝓝 (f t - Function.leftLim f t)) :=
      (hf_right.comp hhigh).sub ((hf.tendsto_nhdsLT_leftLim t).comp hlow)
    have hfreq : ∃ᶠ n : ℕ in atTop,
        -ε ≤ f (((i n : ℝ≥0) + 1) / (n : ℝ≥0)) - f ((i n : ℝ≥0) / (n : ℝ≥0)) :=
      (h.and_eventually hi).mono fun n hn ↦ hn.1 (i n) hn.2
    exact ge_of_tendsto_of_frequently hD hfreq

/-- A càdlàg real path has no negative jump in `(0, 1]` if and only if for every `ε > 0` its
increments over the uniform grids `i / n`, `i < n`, are larger than `-ε` once `n` is large
enough. -/
theorem forall_leftLim_le_iff_eventually (hf : IsCadlag f) :
    (∀ t ∈ Ioc 0 1, Function.leftLim f t ≤ f t) ↔
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i < n, -ε < f ((i + 1) / n : ℝ≥0) - f (i / n) := by
  constructor
  · intro hj ε hε
    exact hf.eventually_forall_neg_lt_sub hj hε
  · intro h t ht
    refine le_of_forall_sub_le fun ε hε ↦ ?_
    have hfreq : ∃ᶠ n : ℕ in atTop,
        ∀ i < n, -ε ≤ f ((i + 1) / n : ℝ≥0) - f (i / n) :=
      (h ε hε).frequently.mono fun n hn i hi ↦ (hn i hi).le
    have key := hf.neg_le_sub_leftLim_of_frequently hfreq ht.2
    linarith

end IsCadlag
