/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.GroupWithZero.Conj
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

The subring `K` is closed under inverses, because `a⁻¹ = (a⁻¹) ^ n * a ^ (n - 1)`. Let `a ∈ K`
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

/-- If `D` is radical over `K` and `K` is closed under inverses, then every element of `K` has a
positive power that commutes with a given element outside `K`. -/
private theorem exists_commute_pow_of_notMem (h : ∀ x : D, ∃ n ≥ 1, x ^ n ∈ K)
    (hinv : ∀ x ∈ K, x⁻¹ ∈ K) {a b : D} (ha : a ∈ K) (hb : b ∉ K) : ∃ n ≥ 1, Commute (a ^ n) b := by
  obtain rfl | ha₁ := eq_or_ne a 1
  · exact ⟨1, le_rfl, by simp⟩
  -- Conjugating by `b + k` for `k ∈ K` is possible, since `b + k ∉ K`.
  have hne {k : D} (hk : k ∈ K) : b + k ≠ 0 := fun h₀ ↦
    hb (eq_neg_of_add_eq_zero_left h₀ ▸ K.neg_mem hk)
  have hconj {k : D} (hk : k ∈ K) (n : ℕ) :
      (b + k) * ((b + k)⁻¹ * a * (b + k)) ^ n = a ^ n * (b + k) := by
    rw [GroupWithZero.conj_pow₀ (hne hk), mul_assoc, mul_inv_cancel_left₀ (hne hk)]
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
      (K.mul_mem ha h₁)) (hinv _ (K.sub_mem h₁ h₂))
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
  -- `K` is closed under inverses.
  have hinv (a : D) (ha : a ∈ K) : a⁻¹ ∈ K := by
    obtain ⟨n, hn, hna⟩ := h a⁻¹
    have hsub := inv_pow_sub_of_lt a (Nat.sub_lt hn one_pos)
    rw [Nat.sub_sub_self hn, pow_one, ← inv_pow] at hsub
    exact hsub ▸ K.mul_mem hna (K.pow_mem ha _)
  by_cases hy : y ∈ K
  swap
  · exact exists_commute_pow_of_notMem h hinv hx hy
  obtain rfl | hy₀ := eq_or_ne y 0
  · exact ⟨1, le_rfl, Commute.zero_right _⟩
  obtain ⟨c, hc⟩ := SetLike.exists_notMem_of_ne_top K hK
  have hc₀ : c ≠ 0 := fun h₀ ↦ hc (h₀ ▸ K.zero_mem)
  have hcy : c * y ∉ K := fun hcy ↦ hc <| by
    rw [← mul_inv_cancel_right₀ hy₀ c]
    exact K.mul_mem hcy (hinv y hy)
  obtain ⟨r, hr, h₁⟩ := exists_commute_pow_of_notMem h hinv hx hc
  obtain ⟨s, hs, h₂⟩ := exists_commute_pow_of_notMem h hinv hx hcy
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
