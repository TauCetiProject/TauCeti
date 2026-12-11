/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValuesBelowOne

/-!
# The Kochen operator

For `a : K` and natural numbers `e, q`, the *Kochen operator* is
`γ(x) = a⁻¹ * ((x ^ q - x) - (x ^ q - x)⁻¹)⁻¹ ^ e`. With `a = p` and `q = p ^ f` it is the p-adic
Kochen operator of type `(e, f)`; over a p-valued base field with prime element `π` and residue
field of order `q₀`, the relative operator takes `a = π` and `q = q₀ ^ f`. The operator has a pole
where `(x ^ q - x) ^ 2 = 1`; in Lean, where `0⁻¹ = 0`, it takes the value `0` there, so the
statements below carry the condition `(x ^ q - x) ^ 2 ≠ 1` explicitly.

The Kochen operator plays for p-valuations the part that squares play for orderings. The main
result is the valuation-theoretic core of Prestel–Roquette's Lemma 6.1: for a valuation `v` with
`a ≠ 0`, `v a < 1` and `q ≠ 1`, the operator has no pole and is integral at every `x : K` exactly
when `v t ^ e ≤ v a` for every `t` with `v t < 1` and `v (x ^ q - x) < 1` for every `x` with
`v x ≤ 1`; for a valuation subring `V`, these say that at most `e` values of `V` lie in
`[|a|, 1)` and that `x ^ q = x` on the residue field. For `a = p` and `q = p ^ f` these are the
conditions characterising a p-valuation of type `(e, f)`.

## Main definitions

* `TauCeti.kochenOperator a e q x`: the Kochen operator `a⁻¹ * ((x ^ q - x) - (x ^ q - x)⁻¹)⁻¹ ^ e`.

## Main results

* `Valuation.map_kochenOperator`: the value of the Kochen operator.
* `Valuation.map_inv_self_sub_inv_of_lt_one`, `Valuation.map_inv_self_sub_inv_of_one_lt`,
  `Valuation.one_le_map_inv_self_sub_inv`: the value of `(y - y⁻¹)⁻¹` when `v y < 1`, `1 < v y`,
  or `v y = 1` with `y ^ 2 ≠ 1`.
* `Valuation.forall_kochenOperator_le_one_iff`: for `a ≠ 0`, `v a < 1` and `q ≠ 1`, the Kochen
  operator has no pole and is integral everywhere iff `v t ^ e ≤ v a` whenever `v t < 1` and
  `v (x ^ q - x) < 1` whenever `v x ≤ 1`.
* `ValuationSubring.forall_kochenOperator_mem_iff`: the same for a valuation subring `V`, with the
  conditions read as at most `e` values in `[|a|, 1)` and `x ^ q = x` on the residue field.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, §6 (p.92 for the operator, Lemma 6.1 on p.93, Lemma 6.2 on p.95). The proof
  here follows theirs: `|γ(x)| = |a|⁻¹ * |β(x)| ^ e` with `β(x) = ((x ^ q - x) - (x ^ q - x)⁻¹)⁻¹`,
  and `|β(x)| < 1` exactly when `x` is either not integral or integral with `x ^ q ≡ x`.
* S. Kochen, *Integer valued rational functions over the p-adic numbers: a p-adic analogue of the
  theory of real fields*, Proc. Sympos. Pure Math. 12 (1969), 57–73.
-/

public section

namespace TauCeti

variable {K : Type*} [Field K]

/-- The *Kochen operator* `γ(x) = a⁻¹ * ((x ^ q - x) - (x ^ q - x)⁻¹)⁻¹ ^ e`. For `a = p` and
`q = p ^ f` it is the p-adic Kochen operator of type `(e, f)`. At a pole, where
`(x ^ q - x) ^ 2 = 1`, it takes the junk value `0` when `e ≠ 0`. -/
def kochenOperator (a : K) (e q : ℕ) (x : K) : K :=
  a⁻¹ * ((x ^ q - x) - (x ^ q - x)⁻¹)⁻¹ ^ e

theorem kochenOperator_def (a : K) (e q : ℕ) (x : K) :
    kochenOperator a e q x = a⁻¹ * ((x ^ q - x) - (x ^ q - x)⁻¹)⁻¹ ^ e := (rfl)

end TauCeti

namespace Valuation

open TauCeti

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
  {a x y : K} {e q : ℕ}

/-- The value of the Kochen operator is `(v a)⁻¹ * v (((x ^ q - x) - (x ^ q - x)⁻¹)⁻¹) ^ e`. -/
theorem map_kochenOperator :
    v (kochenOperator a e q x) = (v a)⁻¹ * v ((x ^ q - x) - (x ^ q - x)⁻¹)⁻¹ ^ e := by
  rw [kochenOperator_def, map_mul, map_inv₀, map_pow]

/-- If `v y < 1`, then `(y - y⁻¹)⁻¹` has the value of `y`. -/
theorem map_inv_self_sub_inv_of_lt_one (hy : v y < 1) : v (y - y⁻¹)⁻¹ = v y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hlt : v y < v y⁻¹ := by
    rw [map_inv₀]
    exact hy.trans (one_lt_inv₀ (pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hy0)) |>.2 hy)
  rw [map_inv₀, v.map_sub_eq_of_lt_right hlt, map_inv₀, inv_inv]

/-- If `1 < v y`, then `(y - y⁻¹)⁻¹` has the value `(v y)⁻¹`. -/
theorem map_inv_self_sub_inv_of_one_lt (hy : 1 < v y) : v (y - y⁻¹)⁻¹ = (v y)⁻¹ := by
  have hlt : v y⁻¹ < v y := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans hy) |>.2 hy).trans hy
  rw [map_inv₀, v.map_sub_eq_of_lt_left hlt]

/-- If `v y = 1` and `y ^ 2 ≠ 1`, then `(y - y⁻¹)⁻¹` has value at least `1`. -/
theorem one_le_map_inv_self_sub_inv (hy : v y = 1) (hy2 : y ^ 2 ≠ 1) : 1 ≤ v (y - y⁻¹)⁻¹ := by
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hne : y - y⁻¹ ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    apply hy2
    rw [sq]
    nth_rw 2 [h]
    exact mul_inv_cancel₀ hy0
  rw [map_inv₀, one_le_inv₀ (pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hne))]
  exact (v.map_sub _ _).trans (by simp [hy])

/-- If `1 < q` and `v t < 1`, then `t ^ q - t` has the value of `t`. -/
theorem map_pow_sub_self_of_lt_one (hq : 1 < q) {t : K} (ht : v t < 1) :
    v (t ^ q - t) = v t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [zero_pow (by omega : q ≠ 0)]
  have hlt : v (t ^ q) < v t := by
    rw [map_pow]
    exact pow_lt_self_of_lt_one₀ (pos_iff_ne_zero.2 ((v.ne_zero_iff).2 ht0)) ht hq
  exact v.map_sub_eq_of_lt_right hlt

/-- If `1 < q` and `1 < v x`, then `x ^ q - x` has the value `v x ^ q`. -/
theorem map_pow_sub_self_of_one_lt (hq : 1 < q) (hx : 1 < v x) :
    v (x ^ q - x) = v x ^ q := by
  have hlt : v x < v (x ^ q) := by
    rw [map_pow]
    exact lt_self_pow₀ hx hq
  rw [v.map_sub_eq_of_lt_left hlt, map_pow]

/-- **Integrality of the Kochen operator** (Prestel–Roquette, Lemma 6.1). Let `a ≠ 0` with
`v a < 1`, and `q ≠ 1`. The Kochen operator `γ` has no pole and satisfies `v (γ x) ≤ 1` at every
`x : K` exactly when `v t ^ e ≤ v a` for every `t` with `v t < 1`, and `v (x ^ q - x) < 1` for
every `x` with `v x ≤ 1`. -/
theorem forall_kochenOperator_le_one_iff (hq : q ≠ 1) (ha0 : a ≠ 0) (ha : v a < 1) :
    (∀ x, (x ^ q - x) ^ 2 ≠ 1 ∧ v (kochenOperator a e q x) ≤ 1) ↔
      (∀ t, v t < 1 → v t ^ e ≤ v a) ∧ ∀ x, v x ≤ 1 → v (x ^ q - x) < 1 := by
  have hva : 0 < v a := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 ha0)
  -- `v (γ x) ≤ 1` says that the `e`-th power of the value of `β x` is at most `v a`.
  have hγ : ∀ x, v (kochenOperator a e q x) ≤ 1 ↔
      v ((x ^ q - x) - (x ^ q - x)⁻¹)⁻¹ ^ e ≤ v a := fun x ↦ by
    rw [map_kochenOperator, inv_mul_le_iff₀ hva, mul_one]
  rcases Nat.lt_or_gt_of_ne hq with hq0 | hq
  · -- For `q = 0`, both sides fail at `x = 0`.
    obtain rfl : q = 0 := by omega
    simp only [pow_zero]
    exact iff_of_false (fun h ↦ (h 0).1 (by simp)) fun h ↦ by simpa using h.2 0 (by simp)
  constructor
  · intro h
    refine ⟨fun t ht ↦ ?_, fun x hx ↦ ?_⟩
    · -- At `t` with `v t < 1`, the value of `β t` is that of `t`.
      have := (hγ t).1 (h t).2
      rwa [map_inv_self_sub_inv_of_lt_one v ((map_pow_sub_self_of_lt_one v hq ht).trans_lt ht),
        map_pow_sub_self_of_lt_one v hq ht] at this
    · -- At an integral `x` with `v (x ^ q - x) = 1`, `β x` is not small enough.
      refine lt_of_le_of_ne ((v.map_sub _ _).trans (max_le (by simpa using pow_le_one₀ zero_le hx)
        hx)) fun hy ↦ ?_
      have h1 := one_le_pow₀ (n := e) (one_le_map_inv_self_sub_inv v hy (h x).1)
      exact (ha.trans_le (h1.trans ((hγ x).1 (h x).2))).false
  · rintro ⟨hram, hres⟩ x
    -- It suffices that `v (β x) < 1` and that `x` is not a pole.
    suffices hβ : (x ^ q - x) ^ 2 ≠ 1 ∧ v ((x ^ q - x) - (x ^ q - x)⁻¹)⁻¹ < 1 from
      ⟨hβ.1, (hγ x).2 (hram _ hβ.2)⟩
    rcases le_or_gt (v x) 1 with hx | hx
    · have hy := hres x hx
      refine ⟨fun h2 ↦ ?_, (map_inv_self_sub_inv_of_lt_one v hy).trans_lt hy⟩
      have := congrArg v h2
      rw [map_pow, map_one] at this
      exact (pow_lt_one₀ zero_le hy two_ne_zero).ne this
    · have hy : 1 < v (x ^ q - x) :=
        (map_pow_sub_self_of_one_lt v hq hx).symm ▸ one_lt_pow₀ hx (by omega)
      refine ⟨fun h2 ↦ ?_, ?_⟩
      · have := congrArg v h2
        rw [map_pow, map_one] at this
        exact (one_lt_pow₀ hy two_ne_zero).ne' this
      · rw [map_inv_self_sub_inv_of_one_lt v hy]
        exact inv_lt_one_of_one_lt₀ hy

end Valuation

namespace ValuationSubring

open IsLocalRing TauCeti

variable {K : Type*} [Field K] (V : ValuationSubring K) {a : K} {e q : ℕ}

/-- Every element `x` of the residue field of `V` satisfies `x ^ q = x` exactly when
`|x ^ q - x| < 1` for every `x : K` with `|x| ≤ 1`. -/
theorem forall_pow_eq_self_residueField_iff :
    (∀ x : ResidueField V, x ^ q = x) ↔
      ∀ x : K, V.valuation x ≤ 1 → V.valuation (x ^ q - x) < 1 := by
  constructor
  · intro h x hx
    have hxV : x ∈ V := (V.valuation_le_one_iff x).1 hx
    have := h (residue V ⟨x, hxV⟩)
    rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, V.valuation_lt_one_iff] at this
    simpa using this
  · intro h x
    obtain ⟨x, rfl⟩ := residue_surjective x
    rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, V.valuation_lt_one_iff]
    simpa using h x (V.valuation_le_one x)

/-- **Integrality of the Kochen operator on a valuation subring** (Prestel–Roquette, Lemma 6.1).
Let `a ≠ 0` with `|a| < 1` in `V`, and `q ≠ 1`. The Kochen operator `γ` has no pole and takes
values in `V` exactly when at most `e` values of `V` lie in `[|a|, 1)` and every element `x` of the
residue field satisfies `x ^ q = x`. -/
theorem forall_kochenOperator_mem_iff (hq : q ≠ 1) (ha0 : a ≠ 0) (ha : V.valuation a < 1) :
    (∀ x, (x ^ q - x) ^ 2 ≠ 1 ∧ kochenOperator a e q x ∈ V) ↔
      (Set.range V.valuation ∩ Set.Ico (V.valuation a) 1).encard ≤ e ∧
        ∀ x : ResidueField V, x ^ q = x := by
  rw [Valuation.encard_range_inter_Ico_le_iff, forall_pow_eq_self_residueField_iff,
    ← V.valuation.forall_kochenOperator_le_one_iff hq ha0 ha]
  simp only [valuation_le_one_iff]

end ValuationSubring
