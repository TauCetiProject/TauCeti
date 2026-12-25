/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.Commutativity.Kaplansky

/-!
# Faith's theorem on division rings radical over a proper subring

A ring `D` is *radical* over a subring `K` if every element of `D` has a positive power in `K`.
A division ring that is radical over a proper subring is commutative. This is Faith's theorem.
The exponent may depend on the element, and `K` is not assumed to be closed under inverses. For
`K` the center of `D` this is Kaplansky's theorem `TauCeti.mul_comm_of_pow_mem_center`.

## Main statements

* `Subring.mul_comm_of_pow_mem`: Faith's theorem.

## Implementation notes

The subring `K` is closed under inverses, because `a⁻¹ = a ^ (n - 1) * (a⁻¹) ^ n`. Let `a ∈ K`
and `b ∉ K`. Then `b + a` and `b + 1` lie outside `K`, and some `n ≥ 1` puts the `n`-th powers of
the two conjugates `(b + a)⁻¹ * a * (b + a)` and `(b + 1)⁻¹ * a * (b + 1)` in `K`. Comparing the
two powers shows that `a ^ n` commutes with `b`. If `t ∈ K` and `c ∉ K`, then `c * t ∉ K` for
`t ≠ 0`, so some positive power of `a` commutes with both `c` and `c * t`, hence with `t`. So for
all `x y : D` some positive power of `x` commutes with `y`, and `D` is commutative by
`TauCeti.mul_comm_of_commute_pow`.

## References

* R. Hazrat, M. Mahdavi-Hezavehi and M. Motiee, *Multiplicative groups of division rings*,
  arXiv:1302.0596v2: Theorem 5.8, pp. 28–29, whose proof is followed here in the case `i = 0`.
* M. H. Bien and D. H. Dung, *On normal subgroups of division rings which are radical over a
  proper division subring*, arXiv:1212.4532v2, §1: the statement for a proper subring.
-/

public section

namespace Subring

variable {D : Type*} [DivisionRing D] {K : Subring D}

/-- A subring over which a division ring is radical is closed under inverses. -/
private theorem inv_mem_of_forall_pow_mem (h : ∀ x : D, ∃ n ≥ 1, x ^ n ∈ K) {a : D}
    (ha : a ∈ K) : a⁻¹ ∈ K := by
  obtain rfl | ha₀ := eq_or_ne a 0
  · simp
  obtain ⟨n, hn, hna⟩ := h a⁻¹
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : a⁻¹ = a ^ n * a⁻¹ ^ (n + 1) := by
    rw [pow_succ, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero n ha₀), one_mul]
  exact this ▸ K.mul_mem (K.pow_mem ha n) hna

/-- If `D` is radical over `K`, then every element of `K` has a positive power that commutes with
a given element outside `K`. -/
private theorem exists_commute_pow_of_notMem (h : ∀ x : D, ∃ n ≥ 1, x ^ n ∈ K) {a b : D}
    (ha : a ∈ K) (hb : b ∉ K) : ∃ n ≥ 1, Commute (a ^ n) b := by
  obtain rfl | ha₁ := eq_or_ne a 1
  · exact ⟨1, le_rfl, by simp⟩
  -- Conjugating by `b + k` for `k ∈ K` is possible, since `b + k ∉ K`.
  have hne {k : D} (hk : k ∈ K) : b + k ≠ 0 := fun h₀ ↦
    hb (eq_neg_of_add_eq_zero_left h₀ ▸ K.neg_mem hk)
  have hconj {k : D} (hk : k ∈ K) (n : ℕ) :
      (b + k) * ((b + k)⁻¹ * a * (b + k)) ^ n = a ^ n * (b + k) :=
    (show SemiconjBy (b + k) ((b + k)⁻¹ * a * (b + k)) a by
      rw [SemiconjBy, mul_assoc, mul_inv_cancel_left₀ (hne hk)]).pow_right n
  obtain ⟨m₁, hm₁, h₁⟩ := h ((b + a)⁻¹ * a * (b + a))
  obtain ⟨m₂, hm₂, h₂⟩ := h ((b + 1)⁻¹ * a * (b + 1))
  replace h₁ := K.pow_mem h₁ m₂
  replace h₂ := K.pow_mem h₂ m₁
  rw [← pow_mul] at h₁ h₂
  rw [mul_comm m₂] at h₂
  have e₁ := hconj ha (m₁ * m₂)
  have e₂ := hconj K.one_mem (m₁ * m₂)
  refine ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, ?_⟩
  -- `w₁` and `w₂` are the two powers in `K`; they are equal, since `b ∉ K`.
  generalize ((b + a)⁻¹ * a * (b + a)) ^ (m₁ * m₂) = w₁ at h₁ e₁
  generalize ((b + 1)⁻¹ * a * (b + 1)) ^ (m₁ * m₂) = w₂ at h₂ e₂
  have hpow := K.pow_mem ha (m₁ * m₂)
  have hcomm : a ^ (m₁ * m₂) * a = a * a ^ (m₁ * m₂) := (Commute.pow_self a _).eq
  generalize a ^ (m₁ * m₂) = v at hpow hcomm e₁ e₂ ⊢
  have key : b * (w₁ - w₂) = v * (a - 1) + w₂ - a * w₁ := by
    linear_combination (norm := noncomm_ring) e₁ - e₂
  obtain rfl : w₁ = w₂ := by
    by_contra hw
    apply hb
    rw [← mul_inv_cancel_right₀ (sub_ne_zero.2 hw) b, key]
    exact K.mul_mem (K.sub_mem (K.add_mem (K.mul_mem hpow (K.sub_mem ha K.one_mem)) h₂)
      (K.mul_mem ha h₁)) (inv_mem_of_forall_pow_mem h (K.sub_mem h₁ h₂))
  -- Now `(a - 1) * (v - w₁) = 0`, so `v = w₁` and `e₂` says that `v` commutes with `b + 1`.
  have hzero : (a - 1) * (v - w₁) = 0 := by
    rw [sub_self, mul_zero] at key
    linear_combination (norm := noncomm_ring) -key - hcomm
  obtain rfl : v = w₁ :=
    sub_eq_zero.1 ((mul_eq_zero.1 hzero).resolve_left (sub_ne_zero.2 ha₁))
  rw [Commute, SemiconjBy]
  linear_combination (norm := noncomm_ring) -e₂

/-- If `D` is radical over a proper subring, then for all `x y : D` some positive power of `x`
commutes with `y`. -/
private theorem exists_commute_pow (hK : K ≠ ⊤) (h : ∀ x : D, ∃ n ≥ 1, x ^ n ∈ K) (x y : D) :
    ∃ n ≥ 1, Commute (x ^ n) y := by
  obtain ⟨m, hm, hx⟩ := h x
  suffices ∃ n ≥ 1, Commute ((x ^ m) ^ n) y by
    obtain ⟨n, hn, hc⟩ := this
    exact ⟨m * n, Nat.mul_pos hm hn, by rwa [pow_mul]⟩
  by_cases hy : y ∈ K
  swap
  · exact exists_commute_pow_of_notMem h hx hy
  obtain rfl | hy₀ := eq_or_ne y 0
  · exact ⟨1, le_rfl, Commute.zero_right _⟩
  obtain ⟨c, hc⟩ : ∃ c, c ∉ K := by
    by_contra! hc
    exact hK ((Subring.eq_top_iff' K).2 hc)
  have hc₀ : c ≠ 0 := fun h₀ ↦ hc (h₀ ▸ K.zero_mem)
  have hcy : c * y ∉ K := fun hcy ↦ hc <| by
    rw [← mul_inv_cancel_right₀ hy₀ c]
    exact K.mul_mem hcy (inv_mem_of_forall_pow_mem h hy)
  obtain ⟨r, hr, h₁⟩ := exists_commute_pow_of_notMem h hx hc
  obtain ⟨s, hs, h₂⟩ := exists_commute_pow_of_notMem h hx hcy
  refine ⟨r * s, Nat.mul_pos hr hs, ?_⟩
  have h₁' : Commute ((x ^ m) ^ (r * s)) c := pow_mul (x ^ m) r s ▸ h₁.pow_left s
  have h₂' : Commute ((x ^ m) ^ (r * s)) (c * y) := pow_mul' (x ^ m) r s ▸ h₂.pow_left r
  rw [← inv_mul_cancel_left₀ hc₀ y]
  exact h₁'.inv_right₀.mul_right h₂'

variable (K) in
/-- **Faith's theorem.** A division ring `D` with a proper subring `K` such that every element `x`
of `D` has a power `x ^ n` in `K`, for some `n ≥ 1` (depending on `x`), is commutative. -/
theorem mul_comm_of_pow_mem (hK : K ≠ ⊤) (h : ∀ x : D, ∃ n ≥ 1, x ^ n ∈ K) :
    ∀ x y : D, x * y = y * x :=
  TauCeti.mul_comm_of_commute_pow (exists_commute_pow hK h)

end Subring
