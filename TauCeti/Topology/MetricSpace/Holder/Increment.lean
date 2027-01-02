/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Normed.Group.ENorm

/-!
# Hölder increments on a real interval

These lemmas convert between real Hölder bounds and normalized extended norms on ordered
pairs of times. The supremum of normalized differences satisfies the triangle inequality.
-/

public section

open Set
open scoped ENNReal

namespace TauCeti

/-- A Hölder estimate on ordered pairs of times extends to all pairs by symmetry. -/
theorem norm_sub_le_mul_abs_rpow_of_le {E : Type*} [SeminormedAddGroup E] {f : ℝ → E}
    {α T C : ℝ} (h : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ‖f t - f s‖ ≤ C * (t - s) ^ α) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖f t - f s‖ ≤ C * |t - s| ^ α := by
  intro s hs t ht
  wlog hst : s ≤ t generalizing s t
  · rw [norm_sub_rev, abs_sub_comm]
    exact this t ht s hs (le_of_not_ge hst)
  rw [abs_of_nonneg (sub_nonneg.2 hst)]
  exact h s t hs.1 hst ht.2

/-- If the increments of `f` over `0 ≤ s ≤ t ≤ T`, divided by `(t - s) ^ α`, are at most
`a < ∞`, then `f` is `α`-Hölder on `[0, T]` with constant `a`. -/
theorem norm_sub_le_of_enorm_div_le {E : Type*} [SeminormedAddGroup E] {f : ℝ → E}
    {α T : ℝ}
    {a : ℝ≥0∞} (ha : a ≠ ⊤)
    (h : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ‖f t - f s‖ₑ / ENNReal.ofReal ((t - s) ^ α) ≤ a) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖f t - f s‖ ≤ a.toReal * |t - s| ^ α := by
  refine norm_sub_le_mul_abs_rpow_of_le fun s t hs hst ht ↦ ?_
  exact (enorm_div_ofReal_le_iff (Real.rpow_nonneg (sub_nonneg.2 hst) α) ha).1
    (h s t hs hst ht)

/-- Suppose `s ≤ t` and `a < ∞`. If `x = 0` when `s = t` and
`‖x‖ₑ / ENNReal.ofReal ((t - s) ^ β) ≤ a` when `s < t`, then
`‖x‖ ≤ a.toReal * (t - s) ^ β`. -/
theorem norm_le_of_enorm_div_le {E : Type*} [SeminormedAddGroup E] {x : E} {a : ℝ≥0∞}
    {β s t : ℝ} (ha : a ≠ ⊤) (hst : s ≤ t) (h0 : s = t → x = 0)
    (h : s < t → ‖x‖ₑ / ENNReal.ofReal ((t - s) ^ β) ≤ a) : ‖x‖ ≤ a.toReal * (t - s) ^ β := by
  rcases hst.eq_or_lt with hst | hst
  · simpa [h0 hst, hst] using by positivity
  · exact (enorm_div_ofReal_le_iff (Real.rpow_nonneg (sub_nonneg.2 hst.le) β) ha).1 (h hst)

/-- A real Hölder estimate gives a bound for the normalized extended norm. -/
theorem enorm_div_le_of_norm_le_mul_rpow {E : Type*} [SeminormedAddGroup E] {x : E}
    {C β s t : ℝ} (hst : s ≤ t) (hx : ‖x‖ ≤ C * |t - s| ^ β) :
    ‖x‖ₑ / ENNReal.ofReal ((t - s) ^ β) ≤ ENNReal.ofReal C := by
  have hpos := Real.rpow_nonneg (sub_nonneg.2 hst) β
  rw [enorm_div_ofReal_le_iff hpos ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal']
  rw [abs_of_nonneg (sub_nonneg.2 hst)] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)

/-- Triangle inequality for the supremum of normalized two-index differences on an interval. -/
theorem iSup_enorm_sub_div_triangle {E : Type*} [SeminormedAddGroup E] (α T : ℝ)
    (f g k : ℝ → ℝ → E) :
    (⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
          ‖f s t - k s t‖ₑ / ENNReal.ofReal ((t - s) ^ α)) ≤
      (⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
          ‖f s t - g s t‖ₑ / ENNReal.ofReal ((t - s) ^ α)) +
      (⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
          ‖g s t - k s t‖ₑ / ENNReal.ofReal ((t - s) ^ α)) := by
  refine iSup₂_le fun s t ↦ iSup_le fun h ↦ (enorm_sub_div_triangle _ (g s t) _ _).trans ?_
  exact add_le_add (le_iSup₂_of_le s t (le_iSup_of_le h le_rfl))
    (le_iSup₂_of_le s t (le_iSup_of_le h le_rfl))

end TauCeti
