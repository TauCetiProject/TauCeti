/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Interpolation for bilateral dyadic series

For a family of extended nonnegative coefficients bounded by one, a bilateral sum weighted by
powers of two is controlled by a root of another such sum with a faster growing weight. This
estimate is used to interpolate between Lebesgue norms of square functions.
-/

public section

noncomputable section

open scoped ENNReal NNReal

/-- Express the extended nonnegative value of a real dyadic weight as an extended power of two. -/
theorem _root_.ENNReal.ofReal_two_zpow_rpow (j : ℤ) (a : ℝ) :
    ENNReal.ofReal (((2 : ℝ) ^ j) ^ a) = (2 : ℝ≥0∞) ^ ((j : ℝ) * a) := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
    ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
  norm_num

private theorem exists_dyadic_scale {E : ℝ≥0∞} (hE0 : E ≠ 0) (hEt : E ≠ ∞)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ k : ℤ, (2 : ℝ≥0∞) ^ ((k : ℝ) * γ) ≤ E ∧
      E ≤ (2 : ℝ≥0∞) ^ (((k : ℝ) + 1) * γ) := by
  have he : 0 < E.toReal := ENNReal.toReal_pos hE0 hEt
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < γ * Real.log 2 := mul_pos hγ hl
  let k : ℤ := ⌊Real.log E.toReal / (γ * Real.log 2)⌋
  have hk1 : (k : ℝ) ≤ Real.log E.toReal / (γ * Real.log 2) := Int.floor_le _
  have hk2 : Real.log E.toReal / (γ * Real.log 2) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hden] at hk1
  rw [div_lt_iff₀ hden] at hk2
  have h1 : (2 : ℝ) ^ ((k : ℝ) * γ) ≤ E.toReal := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_log he]
    apply Real.exp_le_exp.2
    nlinarith
  have h2 : E.toReal ≤ (2 : ℝ) ^ (((k : ℝ) + 1) * γ) := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_log he]
    apply Real.exp_le_exp.2
    nlinarith
  refine ⟨k, ?_, ?_⟩
  · have h := ENNReal.ofReal_le_ofReal h1
    rw [ENNReal.ofReal_toReal hEt, ← ENNReal.ofReal_rpow_of_pos (by norm_num)] at h
    simpa using h
  · have h := ENNReal.ofReal_le_ofReal h2
    rw [ENNReal.ofReal_toReal hEt, ← ENNReal.ofReal_rpow_of_pos (by norm_num)] at h
    simpa using h

private theorem tsum_dyadic_low_le {β : ℝ} (a : ℤ → ℝ≥0∞)
    (ha : ∀ j, a j ≤ 1) (k : ℤ) :
    (∑' j : ℤ, if j ≤ k then a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β) else 0) ≤
      (2 : ℝ≥0∞) ^ ((k : ℝ) * β) * (1 - (2 : ℝ≥0∞) ^ (-β))⁻¹ := by
  let f : ℤ → ℝ≥0∞ := fun j ↦ if j ≤ k then a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β) else 0
  have hinj : Function.Injective (fun l : ℕ ↦ k - (l : ℤ)) := by
    intro x y h
    dsimp only at h
    omega
  have hrange : ∀ j ∉ Set.range (fun l : ℕ ↦ k - (l : ℤ)), f j = 0 := by
    intro j hj
    have : ¬ j ≤ k := by
      intro h
      apply hj
      refine ⟨(k - j).toNat, ?_⟩
      dsimp only
      omega
    simp [f, this]
  have heq : ∑' l : ℕ, f (k - (l : ℤ)) = ∑' j : ℤ, f j :=
    hinj.tsum_eq (fun j hj ↦ by
      by_contra hn
      exact hj (hrange j hn))
  have hgoal : ∑' l : ℕ, f (k - (l : ℤ)) =
      ∑' j : ℤ, if j ≤ k then a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β) else 0 := by
    simpa only [f] using heq
  rw [← hgoal, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun l ↦ ?_
  have hl : k - (l : ℤ) ≤ k := by omega
  simp only [f, hl, ↓reduceIte]
  calc a (k - (l : ℤ)) * (2 : ℝ≥0∞) ^ (((k - (l : ℤ) : ℤ) : ℝ) * β)
      ≤ 1 * (2 : ℝ≥0∞) ^ (((k - (l : ℤ) : ℤ) : ℝ) * β) := by
        gcongr
        exact ha _
    _ = (2 : ℝ≥0∞) ^ ((k : ℝ) * β) * ((2 : ℝ≥0∞) ^ (-β)) ^ l := by
        rw [one_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
        congr 1
        push_cast
        ring

private theorem two_rpow_neg_mul_le_mul_rpow_neg {β θ : ℝ} (hθ : 1 ≤ θ)
    {E : ℝ≥0∞} {k : ℤ}
    (hk : E ≤ (2 : ℝ≥0∞) ^ (((k : ℝ) + 1) * (β * θ))) :
    (2 : ℝ≥0∞) ^ (-((k : ℝ) * (β * (θ - 1)))) ≤
      (2 : ℝ≥0∞) ^ (β * (θ - 1)) * E ^ (-((θ - 1) / θ)) := by
  have hθ0 : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  let r : ℝ := (θ - 1) / θ
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.2 hθ) hθ0.le
  have hpow := ENNReal.rpow_le_rpow hk hr
  have hinv : (((2 : ℝ≥0∞) ^ (((k : ℝ) + 1) * (β * θ))) ^ r)⁻¹ ≤ (E ^ r)⁻¹ :=
    ENNReal.inv_le_inv' hpow
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg] at hinv
  calc (2 : ℝ≥0∞) ^ (-((k : ℝ) * (β * (θ - 1))))
      = (2 : ℝ≥0∞) ^ (β * (θ - 1)) *
        (2 : ℝ≥0∞) ^ (-(((k : ℝ) + 1) * (β * θ) * r)) := by
        rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
        congr 1
        dsimp [r]
        field_simp
        ring
    _ ≤ (2 : ℝ≥0∞) ^ (β * (θ - 1)) * E ^ (-r) := by gcongr

private theorem tsum_dyadic_high_le {β θ : ℝ} (hβ : 0 < β) (hθ : 1 ≤ θ)
    (a : ℤ → ℝ≥0∞) (k : ℤ)
    (hE0 : (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))) ≠ 0)
    (hEt : (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))) ≠ ∞)
    (hk : (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))) ≤
      (2 : ℝ≥0∞) ^ (((k : ℝ) + 1) * (β * θ))) :
    (∑' j : ℤ, if j ≤ k then 0 else a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β)) ≤
      (2 : ℝ≥0∞) ^ (β * (θ - 1)) *
        (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))) ^ θ⁻¹ := by
  set E := ∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))
  let r : ℝ := (θ - 1) / θ
  have hweight : (2 : ℝ≥0∞) ^ (-((k : ℝ) * (β * (θ - 1)))) ≤
      (2 : ℝ≥0∞) ^ (β * (θ - 1)) * E ^ (-r) :=
    two_rpow_neg_mul_le_mul_rpow_neg hθ hk
  calc (∑' j : ℤ, if j ≤ k then 0 else a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β))
      ≤ ∑' j : ℤ, ((2 : ℝ≥0∞) ^ (β * (θ - 1)) * E ^ (-r)) *
          (a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))) := by
        refine tsum_le_tsum fun j ↦ ?_
        split_ifs with hj
        · exact zero_le
        · have hjk : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge hj))
          have hmono : (2 : ℝ≥0∞) ^ (-((j : ℝ) * (β * (θ - 1)))) ≤
              (2 : ℝ≥0∞) ^ (-((k : ℝ) * (β * (θ - 1)))) := by
            apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
            have hc : 0 ≤ β * (θ - 1) := mul_nonneg hβ.le (sub_nonneg.2 hθ)
            nlinarith
          have hsplit : (2 : ℝ≥0∞) ^ ((j : ℝ) * β) =
              (2 : ℝ≥0∞) ^ (-((j : ℝ) * (β * (θ - 1)))) *
                (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ)) := by
            rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
            congr 1
            ring
          rw [hsplit, ← mul_assoc, mul_comm (a j), mul_assoc]
          gcongr
          exact hmono.trans hweight
    _ = ((2 : ℝ≥0∞) ^ (β * (θ - 1)) * E ^ (-r)) * E := ENNReal.tsum_mul_left
    _ = (2 : ℝ≥0∞) ^ (β * (θ - 1)) * E ^ θ⁻¹ := by
        rw [mul_assoc]
        congr 1
        calc E ^ (-r) * E = E ^ (-r) * E ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
          _ = E ^ (-r + 1) := (ENNReal.rpow_add _ _ hE0 hEt).symm
          _ = E ^ θ⁻¹ := by
            congr 1
            dsimp [r]
            field_simp
            ring

/-- Interpolating inequality for bilateral dyadic sums with coefficients at most one. -/
theorem _root_.ENNReal.tsum_mul_two_rpow_le {β θ : ℝ} (hβ : 0 < β) (hθ : 1 ≤ θ)
    (a : ℤ → ℝ≥0∞) (ha : ∀ j, a j ≤ 1) :
    (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β)) ≤
      ((1 - (2 : ℝ≥0∞) ^ (-β))⁻¹ + (2 : ℝ≥0∞) ^ (β * (θ - 1))) *
        (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))) ^ θ⁻¹ := by
  set E := ∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))
  have hθ0 : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  have hK : (1 - (2 : ℝ≥0∞) ^ (-β))⁻¹ + (2 : ℝ≥0∞) ^ (β * (θ - 1)) ≠ 0 := by
    intro h
    have hz := (add_eq_zero.1 h).2
    rw [ENNReal.rpow_eq_zero_iff] at hz
    norm_num at hz
  by_cases hEt : E = ∞
  · rw [hEt, ENNReal.top_rpow_of_pos (inv_pos.2 hθ0), ENNReal.mul_top hK]
    exact le_top
  by_cases hE0 : E = 0
  · have hz : ∀ j, a j = 0 := by
      intro j
      have h := tsum_eq_zero_iff.1 hE0 j
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · rw [ENNReal.rpow_eq_zero_iff] at h
        norm_num at h
    simp [hz]
  obtain ⟨k, hk1, hk2⟩ := exists_dyadic_scale hE0 hEt (mul_pos hβ hθ0)
  have hlowk : (2 : ℝ≥0∞) ^ ((k : ℝ) * β) ≤ E ^ θ⁻¹ := by
    have h := ENNReal.rpow_le_rpow hk1 (inv_nonneg.2 hθ0.le)
    rw [← ENNReal.rpow_mul] at h
    convert h using 2
    field_simp
  have hsplit : (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β)) =
      (∑' j : ℤ, if j ≤ k then a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β) else 0) +
      (∑' j : ℤ, if j ≤ k then 0 else a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β)) := by
    rw [← tsum_add]
    congr 1
    funext j
    split_ifs <;> simp
  rw [hsplit, add_mul]
  apply add_le_add
  · refine (tsum_dyadic_low_le a ha k).trans ?_
    rw [mul_comm]
    gcongr
  · exact tsum_dyadic_high_le hβ hθ a k hE0 hEt hk2

/-- The constant in the bilateral dyadic interpolation inequality is finite. -/
theorem _root_.ENNReal.inv_one_sub_two_rpow_add_two_rpow_ne_top {β θ : ℝ} (hβ : 0 < β) :
    (1 - (2 : ℝ≥0∞) ^ (-β))⁻¹ + (2 : ℝ≥0∞) ^ (β * (θ - 1)) ≠ ∞ := by
  apply ENNReal.add_ne_top.2
  refine ⟨ENNReal.inv_ne_top.2 ?_,
    ENNReal.rpow_ne_top_of_ne_zero (y := β * (θ - 1)) (by norm_num) (by norm_num)⟩
  have hlt : (2 : ℝ≥0∞) ^ (-β) < 1 := by
    have h := ENNReal.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num) (show -β < 0 by linarith)
    simpa using h
  exact (tsub_pos_iff_lt.2 hlt).ne'

/-- Combining two dyadic weights in a normalized extended nonnegative series. -/
theorem _root_.ENNReal.tsum_two_rpow_mul_div_mul_two_rpow (β γ : ℝ) (u : ℤ → ℝ≥0∞) (B : ℝ≥0∞) :
    (∑' j : ℤ, ((2 : ℝ≥0∞) ^ ((j : ℝ) * (-β)) * u j / B ^ 2) *
      (2 : ℝ≥0∞) ^ ((j : ℝ) * γ)) =
      (∑' j : ℤ, (2 : ℝ≥0∞) ^ ((j : ℝ) * (-β + γ)) * u j) / B ^ 2 := by
  simp only [div_eq_mul_inv]
  rw [← ENNReal.tsum_mul_right]
  congr 1
  funext j
  rw [mul_add, ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
  ac_rfl

/-- Some entry of a double family is at least half of its finite positive supremum. -/
theorem _root_.ENNReal.exists_half_toReal_iSup_iSup_le {ι κ : Type*} {u : ι → κ → ℝ}
    (hu : ∀ i k, 0 ≤ u i k)
    (hBt : (⨆ i, ⨆ k, ENNReal.ofReal (u i k)) ≠ ∞)
    (hB0 : 0 < (⨆ i, ⨆ k, ENNReal.ofReal (u i k)).toReal) :
    ∃ i k, (⨆ i, ⨆ k, ENNReal.ofReal (u i k)).toReal / 2 ≤ u i k := by
  set B := ⨆ i, ⨆ k, ENNReal.ofReal (u i k)
  have hhalf : ENNReal.ofReal (B.toReal / 2) < B := by
    calc ENNReal.ofReal (B.toReal / 2) < ENNReal.ofReal B.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff hB0).2 (half_lt_self hB0)
      _ = B := ENNReal.ofReal_toReal hBt
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup' hhalf
  obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup' hi
  have hval := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk.le
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (hu i k)] at hval
  exact ⟨i, k, hval⟩

/-- A series vanishes if each of its terms vanishes after multiplication by a dyadic weight. -/
theorem _root_.ENNReal.tsum_eq_zero_of_forall_two_rpow_mul_le_zero {β : ℝ} {u : ℤ → ℝ≥0∞}
    (h : ∀ j : ℤ, (2 : ℝ≥0∞) ^ ((j : ℝ) * (-β)) * u j ≤ 0) : ∑' j, u j = 0 := by
  refine tsum_eq_zero_iff.2 fun j ↦ (mul_eq_zero.1 (nonpos_iff_eq_zero.1 (h j))).resolve_left ?_
  exact (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'

end
