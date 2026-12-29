/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Valuations on spanned ideals and ideal powers

For a valuation `v : Valuation R Γ₀` on a ring `R` with values in a
`LinearOrderedCommMonoidWithZero Γ₀`:

* If `v ≤ γ` on an ideal `I` and `v ≤ δ` on a set `s`, then `v ≤ γ * δ` on `I * Ideal.span s`
  (`Valuation.map_le_mul_of_mem_mul_span`) and `v ≤ γ * δ ^ n` on `I * Ideal.span s ^ n`
  (`Valuation.map_le_mul_pow_of_mem_mul_span_pow`).
* In particular, if `v ≤ γ` on `Ideal.span s` and `v ≤ δ` on `s`, then `v ≤ γ * δ ^ n` on
  `Ideal.span s ^ (n + 1)` (`Valuation.map_le_mul_pow_of_mem_span_pow_succ`).
* If `v < γ` on an ideal `I`, then `v < γ ^ n` on `I ^ n` for `n ≠ 0`
  (`Valuation.map_lt_pow_of_mem_pow`).
* Over a commutative ring `R`, a finite set `T` contains a nonvanishing element of greatest value
  whenever `(Ideal.span (T : Set R)).radical` contains an element of nonzero value
  (`Valuation.exists_mem_max_ne_zero`).

In `Valuation.map_le_mul_pow_of_mem_span_pow_succ`, `s` is an arbitrary `Set R`: the bound needs
no finiteness. Both the bound on `Ideal.span s` and the bound on `s` are necessary because elements
of `Ideal.span s ^ (n + 1)` involve arbitrary ring coefficients `c` whose value `v c` may be
unbounded; absorbing `c` into one generator leaves `n` bare generator factors bounded by `δ`,
producing `γ * δ ^ n` rather than `δ ^ (n + 1)`. Finiteness enters only at call sites such as
Wedhorn's Theorem 7.10, where `δ` is chosen as the maximum of `v` over a finite generating set of
an ideal of definition.

## Main results

* `Valuation.map_le_mul_of_mem_mul_span`
* `Valuation.map_le_mul_pow_of_mem_mul_span_pow`
* `Valuation.map_le_mul_pow_of_mem_span_pow_succ`
* `Valuation.map_lt_pow_of_mem_pow`
* `Valuation.exists_mem_max_ne_zero`

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, Theorem 7.10.
-/

public section

namespace Valuation

variable {R : Type*} {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]

section Ring

variable [Ring R] (v : Valuation R Γ₀)

/-- If `v ≤ γ` on an ideal `I` and `v ≤ δ` on a set `s`, then `v ≤ γ * δ` on
`I * Ideal.span s`. -/
theorem map_le_mul_of_mem_mul_span {I : Ideal R} {s : Set R} {γ δ : Γ₀}
    (hI : ∀ a ∈ I, v a ≤ γ) (hs : ∀ t ∈ s, v t ≤ δ) {a : R}
    (ha : a ∈ I * Ideal.span s) : v a ≤ γ * δ := by
  refine Submodule.mul_induction_on ha (fun r hr y hy ↦ ?_) fun _ _ hx hy ↦ v.map_add_le hx hy
  induction hy using Submodule.span_induction generalizing r with
  | mem t ht =>
    rw [map_mul]
    exact mul_le_mul' (hI r hr) (hs t ht)
  | zero => simp
  | add y₁ y₂ _ _ ih₁ ih₂ =>
    rw [mul_add]
    exact v.map_add_le (ih₁ r hr) (ih₂ r hr)
  | smul c y _ ih =>
    have h : v (r * (c • y)) = v (c * r * y) := by
      simp only [smul_eq_mul, map_mul]
      ac_rfl
    rw [h]
    exact ih (c * r) (I.smul_mem c hr)

/-- If `v ≤ γ` on an ideal `I` and `v ≤ δ` on a set `s`, then `v ≤ γ * δ ^ n` on
`I * Ideal.span s ^ n`. -/
theorem map_le_mul_pow_of_mem_mul_span_pow {I : Ideal R} {s : Set R} {γ δ : Γ₀}
    (hI : ∀ a ∈ I, v a ≤ γ) (hs : ∀ t ∈ s, v t ≤ δ) {n : ℕ} {a : R}
    (ha : a ∈ I * Ideal.span s ^ n) : v a ≤ γ * δ ^ n := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero, mul_one]
    rw [Submodule.pow_zero] at ha
    refine Submodule.mul_induction_on ha (fun r hr c _ ↦ ?_) fun _ _ hx hy ↦ v.map_add_le hx hy
    have h : v (r * c) = v (c * r) := by rw [map_mul, map_mul, mul_comm]
    rw [h]
    exact hI _ (I.smul_mem c hr)
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    rw [Submodule.pow_succ, ← mul_assoc] at ha
    exact v.map_le_mul_of_mem_mul_span (fun _ hx ↦ ih hx) hs ha

/-- **A valuation on a power of a span.** If `v ≤ γ` on `Ideal.span s` and `v ≤ δ` on `s`, then
`v ≤ γ * δ ^ n` on `Ideal.span s ^ (n + 1)`.

One of the `n + 1` factors absorbs the arbitrary ring coefficient, which is why the bound is
`γ * δ ^ n` rather than `δ ^ (n + 1)`. -/
theorem map_le_mul_pow_of_mem_span_pow_succ {s : Set R} {γ δ : Γ₀}
    (hI : ∀ a ∈ Ideal.span s, v a ≤ γ) (hs : ∀ t ∈ s, v t ≤ δ) {n : ℕ} {a : R}
    (ha : a ∈ Ideal.span s ^ (n + 1)) : v a ≤ γ * δ ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero, mul_one]
    rw [Submodule.pow_one] at ha
    exact hI a ha
  · rw [Submodule.pow_succ' _ hn] at ha
    exact v.map_le_mul_pow_of_mem_mul_span_pow hI hs ha

/-- If a valuation is less than `γ` on an ideal `I`, then it is less than `γ ^ n` on `I ^ n`, for
`n ≠ 0`. -/
theorem map_lt_pow_of_mem_pow {I : Ideal R} {γ : Γ₀}
    (hI : ∀ a ∈ I, v a < γ) {n : ℕ} (hn : n ≠ 0) {y : R} (hy : y ∈ I ^ n) : v y < γ ^ n := by
  induction n, Nat.one_le_iff_ne_zero.mpr hn using Nat.le_induction generalizing y with
  | base =>
    rw [Submodule.pow_one] at hy
    rw [pow_one]
    exact hI y hy
  | succ n hn ih =>
    rw [Submodule.pow_succ] at hy
    refine Submodule.mul_induction_on hy (fun a ha b hb ↦ ?_) fun _ _ ↦ v.map_add_lt
    rw [map_mul, pow_succ]
    exact mul_lt_mul'' (ih (by omega) ha) (hI b hb) zero_le zero_le

end Ring

section CommRing

variable [CommRing R] (v : Valuation R Γ₀)

/-- A finite set has a nonvanishing element of greatest value if the radical of its span
contains an element of nonzero value. -/
theorem exists_mem_max_ne_zero {T : Finset R} {a₀ : R}
    (ha₀ : a₀ ∈ (Ideal.span (T : Set R)).radical) (ha₀0 : v a₀ ≠ 0) :
    ∃ t₀ ∈ T, v t₀ ≠ 0 ∧ ∀ t ∈ T, v t ≤ v t₀ := by
  have hne : ∃ t ∈ T, v t ≠ 0 := by
    by_contra! h
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ha₀
    have hmem : a₀ ^ n ∈ v.supp :=
      Ideal.span_le.mpr (fun t ht ↦ (v.mem_supp_iff t).mpr (h t (Finset.mem_coe.mp ht))) hn
    exact pow_ne_zero n ha₀0 ((v.map_pow a₀ n).symm.trans ((v.mem_supp_iff _).mp hmem))
  obtain ⟨t₁, ht₁T, ht₁0⟩ := hne
  obtain ⟨t₀, ht₀T, ht₀max⟩ := T.exists_max_image v ⟨t₁, ht₁T⟩
  exact ⟨t₀, ht₀T, fun h0 ↦ ht₁0 (le_antisymm (h0 ▸ ht₀max t₁ ht₁T) zero_le), ht₀max⟩

end CommRing

end Valuation
