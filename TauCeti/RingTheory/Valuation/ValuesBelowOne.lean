/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Counting the values of a valuation in `[v a, 1)`

For a valuation `v` on a division ring `K` and `a : K`, the number of values of `v` in `[v a, 1)`
is the ramification index of `v` relative to `a`: for a p-valuation and `a = p` it is the number `e`
of Prestel–Roquette (*Formally p-adic fields*, §2). This file characterises the bound `e ≤ n`
multiplicatively: there are at most `n` values of `v` in `[v a, 1)` exactly when
`v t ^ n ≤ v a` for every `t` with `v t < 1`. No finiteness or discreteness is assumed: the
value group may have any rank, and the bound is stated with `Set.encard`, which is `⊤` for an
infinite set.

## Main results

* `Valuation.add_one_le_encard_range_inter_Ico`: if `v t < 1` and `v a < v t ^ n`, then at least
  `n + 1` values of `v` lie in `[v a, 1)`.
* `Valuation.encard_range_inter_Ico_le_iff`: `(Set.range v ∩ Set.Ico (v a) 1).encard ≤ n` if and
  only if `v t ^ n ≤ v a` for every `t` with `v t < 1`.
* `Valuation.encard_range_inter_Ico_le_mul_iff`: if `v a = v b ^ m` with `m ≠ 0`, there are at most
  `n * m` values in `[v a, 1)` exactly when there are at most `n` values in `[v b, 1)`.
* `Valuation.IsEquiv.encard_range_inter_Ico_eq`: equivalent valuations have the same number of
  values in `[v a, 1)`.
-/

public section

namespace Valuation

variable {K Γ₀ : Type*} {a : K} {n : ℕ}

section Ring

variable [LinearOrderedCommMonoidWithZero Γ₀] [Ring K] (v : Valuation K Γ₀)

/-- If `v t < 1` and `v a < v t ^ n`, then `v a` and the `n` values `v t ^ i`, `1 ≤ i ≤ n`, are
`n + 1` distinct values of `v` in `[v a, 1)`. -/
theorem add_one_le_encard_range_inter_Ico {t : K} (ht : v t < 1) (hlt : v a < v t ^ n) :
    (n + 1 : ℕ∞) ≤ (Set.range v ∩ Set.Ico (v a) 1).encard := by
  have hpow : ∀ i ∈ Set.Icc 1 n, v a < v t ^ i ∧ v t ^ i < 1 := fun i hi ↦
    ⟨hlt.trans_le (pow_le_pow_right_of_le_one ht.le hi.2),
      pow_lt_one₀ zero_le ht (Nat.one_le_iff_ne_zero.1 hi.1)⟩
  have hinj : Set.InjOn (v t ^ ·) (Set.Icc 1 n) := by
    intro i hi j _ hij
    have ht0 : v t ≠ 0 := fun ht0 ↦ by
      simpa [ht0, zero_pow (Nat.one_le_iff_ne_zero.1 hi.1)] using (hpow i hi).1
    exact (pow_right_strictAnti₀ (pos_iff_ne_zero.2 ht0) ht).injective hij
  have hsub : insert (v a) ((v t ^ ·) '' Set.Icc 1 n) ⊆ Set.range v ∩ Set.Ico (v a) 1 := by
    rintro _ (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨⟨a, rfl⟩, le_rfl, hlt.trans_le (pow_le_one₀ zero_le ht.le)⟩
    · exact ⟨⟨t ^ i, map_pow v t i⟩, (hpow i hi).1.le, (hpow i hi).2⟩
  have hmem : v a ∉ (v t ^ ·) '' Set.Icc 1 n := by
    rintro ⟨i, hi, hia⟩
    exact (hpow i hi).1.ne' hia
  have hIcc : (Set.Icc 1 n).encard = n := by
    simp [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard]
  have hcard := Set.encard_le_encard hsub
  rwa [Set.encard_insert_of_notMem hmem, hinj.encard_image, hIcc] at hcard

end Ring

variable [LinearOrderedCommGroupWithZero Γ₀] [DivisionRing K] (v : Valuation K Γ₀)

/-- If `v t ^ n ≤ v a` whenever `v t < 1`, and `γ < 1` is a value of `v` lying below every
element of a finite set `T` of values in `(γ, 1)`, then `γ ^ n ≤ v a ^ (#T + 1)`: `γ` is the
product of the largest element of `T ∪ {γ}` and the `#T` ratios of consecutive elements, each of
which is a value of `v` below `1`. -/
private theorem pow_le_pow_card_add_one (h : ∀ t, v t < 1 → v t ^ n ≤ v a) (T : Finset Γ₀) :
    ∀ γ ∈ Set.range v, γ < 1 → (∀ x ∈ T, x ∈ Set.range v ∧ γ < x ∧ x < 1) →
      γ ^ n ≤ v a ^ (T.card + 1) := by
  classical
  induction T using Finset.induction_on_min with
  | empty =>
    rintro _ ⟨g, rfl⟩ hg -
    simpa using h g hg
  | insert b T hbT ih =>
    rintro _ ⟨g, rfl⟩ - hT
    obtain ⟨⟨y, rfl⟩, hgy, hy⟩ := hT _ (Finset.mem_insert_self _ _)
    have hy0 : v y ≠ 0 := (zero_le.trans_lt hgy).ne'
    have hrat : v (g / y) < 1 := by
      rwa [map_div₀, div_lt_one₀ (pos_iff_ne_zero.2 hy0)]
    have hstep : v y ^ n ≤ v a ^ (T.card + 1) := by
      refine ih _ ⟨y, rfl⟩ hy fun x hx ↦ ?_
      obtain ⟨hx₁, -, hx₃⟩ := hT x (Finset.mem_insert_of_mem hx)
      exact ⟨hx₁, hbT x hx, hx₃⟩
    calc v g ^ n = v y ^ n * v (g / y) ^ n := by
          rw [← mul_pow, map_div₀, mul_div_cancel₀ _ hy0]
      _ ≤ v a ^ (T.card + 1) * v a := mul_le_mul' hstep (h _ hrat)
      _ = v a ^ ((insert (v y) T).card + 1) := by
          rw [Finset.card_insert_of_notMem fun hmem ↦ (hbT _ hmem).false, ← pow_succ]

/-- **The ramification bound, multiplicatively.** There are at most `n` values of `v` in
`[v a, 1)` exactly when `v t ^ n ≤ v a` for every `t : K` with `v t < 1`. -/
theorem encard_range_inter_Ico_le_iff :
    (Set.range v ∩ Set.Ico (v a) 1).encard ≤ n ↔ ∀ t, v t < 1 → v t ^ n ≤ v a := by
  constructor
  · intro hS t ht
    by_contra! hlt
    have hcard := (v.add_one_le_encard_range_inter_Ico ht hlt).trans hS
    exact ((ENat.add_one_le_iff (ENat.natCast_ne_top n)).1 hcard).false
  · intro h
    by_contra! hS
    obtain ⟨T, hTS, hT⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hS)
    lift T to Finset Γ₀ using Set.finite_of_encard_eq_coe hT
    rw [Set.encard_coe_eq_coe_finsetCard] at hT
    norm_cast at hT
    have hne : T.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨hγv, hγa, hγ1⟩ := hTS (T.min'_mem hne)
    have key := pow_le_pow_card_add_one v h (T.erase (T.min' hne)) _ hγv hγ1 fun x hx ↦ by
      obtain ⟨hxv, -, hx1⟩ := hTS (Finset.mem_of_mem_erase hx)
      exact ⟨hxv, T.min'_lt_of_mem_erase_min' hne hx, hx1⟩
    rw [Finset.card_erase_of_mem (T.min'_mem hne), hT, Nat.add_sub_cancel, pow_succ] at key
    -- `v a ^ n ≤ (min T) ^ n ≤ v a ^ n * v a` with `v a < 1` forces `v a ^ n = 0`.
    have hle : v a ^ n * 1 ≤ v a ^ n * v a := by
      simpa using (pow_le_pow_left₀ zero_le hγa n).trans key
    have ha0 : v a ^ n = 0 := by
      by_contra ha0
      exact (hγa.trans_lt hγ1).not_ge ((mul_le_mul_iff_right₀ (pos_iff_ne_zero.2 ha0)).1 hle)
    -- Then `n ≠ 0`, every value below `1` is `0`, and `T ⊆ {0}` has at most one element.
    have hn : n ≠ 0 := by rintro rfl; simp at ha0
    have hsub : T ⊆ {0} := fun x hx ↦ by
      obtain ⟨⟨t, rfl⟩, -, ht⟩ := hTS hx
      have := (h t ht).trans_eq ((pow_eq_zero_iff hn).1 ha0)
      simpa [pow_eq_zero_iff hn] using this
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega

/-- If `v a = v b ^ m` with `m ≠ 0`, then `v` has at most `n * m` values in `[v a, 1)` exactly when
it has at most `n` values in `[v b, 1)`. -/
theorem encard_range_inter_Ico_le_mul_iff {b : K} {m : ℕ} (hab : v a = v b ^ m) (hm : m ≠ 0) :
    (Set.range v ∩ Set.Ico (v a) 1).encard ≤ (n * m : ℕ) ↔
      (Set.range v ∩ Set.Ico (v b) 1).encard ≤ n := by
  simp_rw [encard_range_inter_Ico_le_iff, hab, pow_mul, pow_le_pow_iff_left₀ zero_le zero_le hm]

/-- The number of values of `v` in `[v a, 1)` depends only on the equivalence class of `v`. -/
theorem IsEquiv.encard_range_inter_Ico_eq {Γ₀' : Type*} [LinearOrderedCommGroupWithZero Γ₀']
    {v' : Valuation K Γ₀'} (h : v.IsEquiv v') (a : K) :
    (Set.range v ∩ Set.Ico (v a) 1).encard = (Set.range v' ∩ Set.Ico (v' a) 1).encard := by
  have key (n : ℕ) : (Set.range v ∩ Set.Ico (v a) 1).encard ≤ n ↔
      (Set.range v' ∩ Set.Ico (v' a) 1).encard ≤ n := by
    simp only [encard_range_inter_Ico_le_iff, ← map_pow, h.lt_one_iff_lt_one, h.le_iff_le]
  -- `ℕ∞` is `WithTop ℕ`, whose coercion from `ℕ` is the cast.
  exact WithTop.eq_of_forall_le_coe_iff key

end Valuation
