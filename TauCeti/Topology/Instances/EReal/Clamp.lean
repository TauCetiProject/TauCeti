/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval
import TauCeti.Topology.Instances.EReal
import TauCeti.Topology.Order.ProjIcc

/-!
# Truncation of extended reals to bounded intervals

`EReal.clamp r x` is the projection of `x : EReal` to the interval `[-r, r]`, as a real number. It
is monotone and continuous in `x`, and it converges to `x` as `r` tends to infinity. Truncation does
not increase the length `(y - x).toENNReal` of the interval from `x` to `y`, and the lengths of the
truncated intervals converge to it, without any finiteness hypothesis. This reduces statements on
extended-real functions to statements on real functions.

## Main definitions

* `EReal.clamp`: the truncation of an extended real to `[-r, r]`.

## Main results

* `EReal.clamp_mem_Icc`, `EReal.clamp_top`, `EReal.clamp_bot`: the truncation lies in `[-r, r]`,
  and it is `r` at `⊤` and `-r` at `⊥`.
* `EReal.clamp_of_le_neg`, `EReal.clamp_of_coe_le`: it is `-r` on `[-∞, -r]` and `r` on `[r, ∞]`.
* `EReal.monotone_clamp`, `EReal.continuous_clamp`: truncation is monotone and continuous.
* `EReal.tendsto_clamp`: the truncations of `x` converge to `x`.
* `EReal.eventually_forall_clamp_coe_add_eq`: if `τ` tends to `±∞`, then the truncations of `s + τ`
  for `s` in a bounded set are eventually equal to `±r`.
* `EReal.apply_clamp_coe_eq_of_forall_le_of_forall_ge`: a function of `(s, t)` that is constant in
  `s` outside `[a, b] ⊆ [-r, r]` does not change when `s` is truncated to `[-r, r]`.
* `EReal.ofReal_clamp_sub_le`: truncation does not increase lengths.
* `EReal.tendsto_ofReal_clamp_sub`: the lengths of the truncated intervals converge to the length.
-/

public section

noncomputable section

open Set Filter
open scoped Topology ENNReal NNReal

namespace EReal

private theorem coe_neg_le_coe (r : ℝ≥0) : ((-r : ℝ) : EReal) ≤ ((r : ℝ) : EReal) :=
  EReal.coe_le_coe (neg_le_self r.coe_nonneg)

/-- The truncation of an extended real to `[-r, r]`, as a real number. -/
def clamp (r : ℝ≥0) (x : EReal) : ℝ :=
  (projIcc _ _ (coe_neg_le_coe r) x : EReal).toReal

private theorem coe_clamp_eq_projIcc (r : ℝ≥0) (x : EReal) :
    (clamp r x : EReal) = projIcc _ _ (coe_neg_le_coe r) x := by
  have h := (projIcc _ _ (coe_neg_le_coe r) x).property
  exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) h.2)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h.1)

/-- The truncation, as an extended real, is given by lattice operations. -/
theorem coe_clamp (r : ℝ≥0) (x : EReal) :
    (clamp r x : EReal) = max ((-r : ℝ) : EReal) (min ((r : ℝ) : EReal) x) := by
  rw [coe_clamp_eq_projIcc, coe_projIcc]

/-- On real numbers, truncation is the projection to `[-r, r]` in `ℝ`. -/
theorem clamp_coe (r : ℝ≥0) (x : ℝ) :
    clamp r x = projIcc (-r : ℝ) r (neg_le_self r.coe_nonneg) x := by
  rw [← EReal.coe_eq_coe_iff, coe_clamp, coe_projIcc, EReal.coe_strictMono.monotone.map_max,
    EReal.coe_strictMono.monotone.map_min]

/-- The truncation to `[-r, r]` lies in this interval. -/
theorem clamp_mem_Icc (r : ℝ≥0) (x : EReal) : clamp r x ∈ Icc (-r : ℝ) r := by
  rw [mem_Icc, ← EReal.coe_le_coe_iff, ← EReal.coe_le_coe_iff, coe_clamp_eq_projIcc]
  exact (projIcc _ _ (coe_neg_le_coe r) x).property

@[simp]
theorem clamp_top (r : ℝ≥0) : clamp r ⊤ = r := by
  rw [clamp, projIcc_of_right_le _ le_top, EReal.toReal_coe]

@[simp]
theorem clamp_bot (r : ℝ≥0) : clamp r ⊥ = -r := by
  rw [clamp, projIcc_of_le_left _ bot_le, EReal.toReal_coe]

/-- The truncation is `-r` on `[-∞, -r]`. -/
theorem clamp_of_le_neg {r : ℝ≥0} {x : EReal} (h : x ≤ ((-r : ℝ) : EReal)) : clamp r x = -r := by
  rw [clamp, projIcc_of_le_left _ h, EReal.toReal_coe]

/-- The truncation is `r` on `[r, ∞]`. -/
theorem clamp_of_coe_le {r : ℝ≥0} {x : EReal} (h : ((r : ℝ) : EReal) ≤ x) : clamp r x = r := by
  rw [clamp, projIcc_of_right_le _ h, EReal.toReal_coe]

theorem monotone_clamp (r : ℝ≥0) : Monotone (clamp r) := fun x y hxy ↦ by
  rw [← EReal.coe_le_coe_iff, coe_clamp_eq_projIcc, coe_clamp_eq_projIcc]
  exact monotone_projIcc _ hxy

@[fun_prop]
theorem continuous_clamp (r : ℝ≥0) : Continuous (clamp r) := by
  rw [← EReal.continuous_coe_iff]
  simp only [coe_clamp_eq_projIcc]
  exact continuous_subtypeVal.comp continuous_projIcc

/-- The truncations of `x` to `[-r, r]` converge to `x` as `r` tends to infinity. -/
theorem tendsto_clamp (x : EReal) : Tendsto (fun r ↦ (clamp r x : EReal)) atTop (𝓝 x) := by
  have h_top : Tendsto (fun r : ℝ≥0 ↦ ((r : ℝ) : EReal)) atTop (𝓝 ⊤) :=
    EReal.tendsto_coe_atTop.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have h_bot : Tendsto (fun r : ℝ≥0 ↦ ((-r : ℝ) : EReal)) atTop (𝓝 ⊥) :=
    EReal.tendsto_coe_atBot.comp
      (tendsto_neg_atTop_atBot.comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  simp only [coe_clamp_eq_projIcc]
  exact h_bot.projIcc h_top coe_neg_le_coe ⟨bot_le, le_top⟩ tendsto_const_nhds

/-- If `τ i` tends to `σ = ±∞`, then for `i` large the truncations of `s + τ i` are equal to that of
`σ` for all `s` in a bounded interval. -/
theorem eventually_forall_clamp_coe_add_eq {ι : Type*} {l : Filter ι} {τ : ι → EReal} {σ : EReal}
    (hτ : Tendsto τ l (𝓝 σ)) (hσ : σ = ⊥ ∨ σ = ⊤) (r : ℝ≥0) (A : ℝ) :
    ∀ᶠ i in l, ∀ s : ℝ, |s| < A → clamp r (s + τ i) = clamp r σ := by
  rcases hσ with rfl | rfl
  · filter_upwards [hτ.eventually (Iio_mem_nhds (EReal.bot_lt_coe (-r - A)))] with i hi s hs
    rw [clamp_bot]
    refine clamp_of_le_neg ((add_le_add (EReal.coe_le_coe (abs_lt.1 hs).2.le) hi.le).trans_eq ?_)
    rw [← EReal.coe_add, add_sub_cancel]
  · filter_upwards [hτ.eventually (Ioi_mem_nhds (EReal.coe_lt_top (r + A)))] with i hi s hs
    rw [clamp_top]
    refine clamp_of_coe_le (Eq.trans_le ?_ (add_le_add (EReal.coe_le_coe (abs_lt.1 hs).1.le) hi.le))
    rw [← EReal.coe_add, neg_add_cancel_comm_assoc]

/-- A function of `(s, t)` that is constant in `s` for `s ≤ a` and for `s ≥ b` does not change when
`s` is truncated to `[-r, r]`, as soon as `-r ≤ a` and `b ≤ r`. -/
theorem apply_clamp_coe_eq_of_forall_le_of_forall_ge {X Y : Type*} {D : ℝ × Y → X} {D₀ D₁ : Y → X}
    {r : ℝ≥0} {a b : ℝ} (hD₀ : ∀ s ≤ a, ∀ t, D (s, t) = D₀ t) (hD₁ : ∀ s ≥ b, ∀ t, D (s, t) = D₁ t)
    (ha : -r ≤ a) (hb : b ≤ r) (s : ℝ) (t : Y) : D (clamp r s, t) = D (s, t) := by
  rw [clamp_coe]
  have h := congrFun (IccExtend_eq_self (neg_le_self r.coe_nonneg) (fun s ↦ D (s, t))
    (fun s hs ↦ (hD₀ s (hs.le.trans ha) t).trans (hD₀ _ ha t).symm)
    fun s hs ↦ (hD₁ s (hb.trans hs.le) t).trans (hD₁ _ hb t).symm) s
  rwa [IccExtend_apply] at h

/-- Truncation does not increase the length of the interval from `x` to `y`. -/
theorem ofReal_clamp_sub_le (r : ℝ≥0) (x y : EReal) :
    ENNReal.ofReal (clamp r y - clamp r x) ≤ (y - x).toENNReal := by
  rcases le_or_gt y x with hyx | hxy
  · exact (ENNReal.ofReal_eq_zero.2 (_root_.sub_nonpos.2 (monotone_clamp r hyx))).trans_le zero_le
  induction x with
  | bot => simp [EReal.sub_bot hxy.ne']
  | top => simp at hxy
  | coe x =>
    induction y with
    | bot => simp at hxy
    | top => simp
    | coe y =>
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal, clamp_coe, clamp_coe]
      refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
      exact (abs_projIcc_sub_projIcc _).trans_eq
        (abs_of_pos (_root_.sub_pos.2 (EReal.coe_lt_coe_iff.1 hxy)))

/-- The lengths of the truncated intervals converge to the length of the interval from `x` to
`y`. -/
theorem tendsto_ofReal_clamp_sub (x y : EReal) :
    Tendsto (fun r ↦ ENNReal.ofReal (clamp r y - clamp r x)) atTop (𝓝 (y - x).toENNReal) := by
  rcases lt_or_ge x y with h | h
  · refine ((EReal.continuous_toENNReal.tendsto _).comp
      (EReal.Tendsto.add (tendsto_clamp y) (tendsto_clamp x).neg
        (.inr (by simpa using h.ne_top)) (.inl h.ne_bot))).congr fun r ↦ ?_
    simp [← EReal.coe_neg, ← EReal.coe_add, sub_eq_add_neg]
  · rw [EReal.toENNReal_eq_zero_iff.2 (EReal.sub_nonpos.2 h)]
    refine tendsto_const_nhds.congr fun r ↦ (ENNReal.ofReal_eq_zero.2 ?_).symm
    exact _root_.sub_nonpos.2 (monotone_clamp r h)

end EReal
