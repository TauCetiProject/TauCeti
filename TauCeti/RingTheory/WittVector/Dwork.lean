/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Truncated.Ghost

import TauCeti.RingTheory.WittVector.Ramified.PTypical

/-!
# Dwork's criterion at finite length and divisibility by `p`

Let `σ` be a ring endomorphism of a commutative ring `R` lifting the `p`-th power map modulo `p`.
Dwork's criterion `TauCeti.WittVector.mem_range_ghostMap_iff` says that a sequence `(y_k)` is the
ghost sequence of a Witt vector over `R` exactly when `y_(k+1) ≡ σ(y_k)` modulo `p ^ (k + 1)` for
every `k`. This file proves the corresponding statement for the Witt vectors `W_n(R)` of length
`n`: a sequence agrees on `0, …, n - 1` with the ghost components of an element of `W_n(R)` exactly
when the congruences hold for `k + 1 < n`. As at infinite length no torsion hypothesis is needed,
and when `p` is a nonzerodivisor of `R` the element of `W_n(R)` is unique
(`TruncatedWittVector.ghostComponents_injective`). The proof extends a sequence of length `n` by
iterating `σ`, which preserves the congruences, and truncates a preimage of the extension.

When `p` is a nonzerodivisor of `R`, divisibility by `p` in `W(R)` can be read off the ghost
components: `x ∈ p W(R)` exactly when every ghost component `w_k(x)` is divisible by `p` and the
quotients `w_k(x) / p` again form a ghost sequence. Through Dwork's criterion this says that
`p ∣ w_0(x)` and `w_(k+1)(x) ≡ σ(w_k(x))` modulo `p ^ (k + 2)` for every `k`. For `W_(n+1)(R)` the
same holds with `k < n`; as every element of `W_(n+1)(R)` is a truncation of a Witt vector, the
finite length criterion is stated for truncations. That a multiple of `p` satisfies these
conditions holds over every ring.

Divisibility by `p` is not detected by the ghost components without the hypothesis on `p`: over
`R = 𝔽_p[t] / (t ^ 2)` the element `V(t) = (0, t)` of `W_2(R)` has both ghost components zero, but
`p W_2(R)` consists of the vectors `(0, a ^ p)` and `t` is not a `p`-th power.

## Main results

* `TruncatedWittVector.exists_ghostComponent_eq_iff`: Dwork's criterion for Witt vectors of
  length `n`.
* `WittVector.natCast_dvd_iff_dvd_ghostComponent`: divisibility by `p` in `W(R)` through the ghost
  components, whose forward implication is `WittVector.dvd_ghostComponent_of_natCast_dvd`.
* `WittVector.natCast_dvd_truncate_iff_dvd_ghostComponent`: divisibility by `p` in `W_(n+1)(R)`,
  whose forward implication is `WittVector.dvd_ghostComponent_of_natCast_dvd_truncate`.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003),
  §3.1.
-/

public section

open scoped nonZeroDivisors

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- **Dwork's criterion at finite length.** Let `σ` be a ring endomorphism of `R` lifting the
`p`-th power map modulo `p`. A sequence `y` agrees on `0, …, n - 1` with the ghost components of a
Witt vector of length `n` if and only if `y (k + 1) ≡ σ (y k)` modulo `p ^ (k + 1)` whenever
`k + 1 < n`. -/
theorem exists_ghostComponent_eq_iff (σ : R →+* R) (hσ : ∀ a, (p : R) ∣ σ a - a ^ p) {n : ℕ}
    (y : ℕ → R) :
    (∃ x : TruncatedWittVector p n R, ∀ i : Fin n, ghostComponent i x = y i) ↔
      ∀ k, k + 1 < n → (p : R) ^ (k + 1) ∣ y (k + 1) - σ (y k) := by
  constructor
  · rintro ⟨x, hx⟩ k hk
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
    have h := (TauCeti.WittVector.mem_range_ghostMap_iff σ hσ _).1 ⟨x, rfl⟩ k
    have h₁ := hx ⟨k + 1, hk⟩
    have h₀ := hx ⟨k, by omega⟩
    rw [ghostComponent_wittVector_truncate] at h₁ h₀
    rwa [WittVector.ghostMap_apply, WittVector.ghostMap_apply, h₁, h₀] at h
  · intro hy
    -- Past `n - 1`, continue `y` by iterating `σ`; the extension satisfies every congruence.
    let z : ℕ → R := fun k ↦ if k < n then y k else σ^[k + 1 - n] (y (n - 1))
    have hz : ∀ k, ¬k + 1 < n → z (k + 1) = σ (z k) := fun k hk ↦ by
      by_cases hkn : k < n
      · obtain rfl : n = k + 1 := by omega
        simp [z]
      · simp only [z, hk, hkn, ↓reduceIte, show k + 1 + 1 - n = k + 1 - n + 1 by omega,
          Function.iterate_succ_apply']
    obtain ⟨x, hx⟩ := (TauCeti.WittVector.mem_range_ghostMap_iff σ hσ z).2 fun k ↦ by
      by_cases hk : k + 1 < n
      · simpa only [z, hk, show k < n by omega, ↓reduceIte] using hy k hk
      · rw [hz k hk, sub_self]
        exact dvd_zero _
    refine ⟨WittVector.truncate n x, fun i ↦ ?_⟩
    rw [ghostComponent_wittVector_truncate, ← WittVector.ghostMap_apply, hx]
    simp only [z, i.isLt, ↓reduceIte]

end TruncatedWittVector

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

local notation "𝕎" => WittVector p

omit [Fact p.Prime] in
/-- If `p ∣ w 0` and `w (k + 1) ≡ σ (w k)` modulo `p ^ (k + 2)` for `k < n`, then `p` divides `w k`
for every `k ≤ n`, because `σ` maps multiples of `p` to multiples of `p`. -/
private theorem natCast_dvd_of_pow_dvd_sub_map (σ : R →+* R) {w : ℕ → R} {n : ℕ}
    (h₀ : (p : R) ∣ w 0) (h : ∀ k < n, (p : R) ^ (k + 2) ∣ w (k + 1) - σ (w k)) :
    ∀ k ≤ n, (p : R) ∣ w k := by
  intro k hk
  induction k with
  | zero => exact h₀
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih (by omega)
    simpa [hc] using dvd_add ((dvd_pow_self (p : R) (Nat.succ_ne_zero (k + 1))).trans (h k hk))
      (dvd_mul_right (p : R) (σ c))

/-- **The ghost components of a multiple of `p`.** Let `σ` be a ring endomorphism of `R` lifting the
`p`-th power map modulo `p`. If a Witt vector `x` over `R` is divisible by `p`, then `p` divides its
zeroth ghost component and `w_(k+1)(x) ≡ σ(w_k(x))` modulo `p ^ (k + 2)` for every `k`. Unlike the
converse (`WittVector.natCast_dvd_iff_dvd_ghostComponent`), this needs no hypothesis on `p`. -/
theorem dvd_ghostComponent_of_natCast_dvd (σ : R →+* R) (hσ : ∀ a, (p : R) ∣ σ a - a ^ p)
    {x : 𝕎 R} (hx : (p : 𝕎 R) ∣ x) :
    (p : R) ∣ ghostComponent 0 x ∧
      ∀ k, (p : R) ^ (k + 2) ∣ ghostComponent (k + 1) x - σ (ghostComponent k x) := by
  obtain ⟨z, rfl⟩ := hx
  simp only [map_mul, map_natCast, ← mul_sub]
  refine ⟨dvd_mul_right _ _, fun k ↦ ?_⟩
  rw [pow_succ']
  refine mul_dvd_mul_left _ ?_
  simpa only [ghostMap_apply] using (TauCeti.WittVector.mem_range_ghostMap_iff σ hσ _).1 ⟨z, rfl⟩ k

/-- **Divisibility by `p` through ghost components.** Let `p` be a nonzerodivisor of `R` and `σ` a
ring endomorphism of `R` lifting the `p`-th power map modulo `p`. A Witt vector `x` over `R` is
divisible by `p` if and only if `p` divides its zeroth ghost component and
`w_(k+1)(x) ≡ σ(w_k(x))` modulo `p ^ (k + 2)` for every `k`. These conditions say that every ghost
component of `x` is divisible by `p` and that the quotients satisfy Dwork's criterion
`TauCeti.WittVector.mem_range_ghostMap_iff`. -/
theorem natCast_dvd_iff_dvd_ghostComponent (hp : (p : R) ∈ R⁰) (σ : R →+* R)
    (hσ : ∀ a, (p : R) ∣ σ a - a ^ p) (x : 𝕎 R) :
    (p : 𝕎 R) ∣ x ↔ (p : R) ∣ ghostComponent 0 x ∧
      ∀ k, (p : R) ^ (k + 2) ∣ ghostComponent (k + 1) x - σ (ghostComponent k x) := by
  refine ⟨dvd_ghostComponent_of_natCast_dvd σ hσ, fun ⟨h₀, h⟩ ↦ ?_⟩
  choose y hy using fun k ↦ natCast_dvd_of_pow_dvd_sub_map (p := p) σ
    (w := fun k ↦ ghostComponent k x) h₀ (fun j _ ↦ h j) k le_rfl
  obtain ⟨z, hz⟩ := (TauCeti.WittVector.mem_range_ghostMap_iff σ hσ y).2 fun k ↦ by
    have hk := h k
    rwa [hy, hy, map_mul, map_natCast, ← mul_sub, pow_succ',
      dvd_cancel_left_mem_nonZeroDivisors hp] at hk
  refine ⟨z, TauCeti.WittVector.ghostMap_injective hp (funext fun k ↦ ?_)⟩
  rw [map_mul, map_natCast, Pi.mul_apply, hz, ghostMap_apply, hy, Pi.natCast_apply]

/-- **The ghost components of a multiple of `p` in `W_(n+1)(R)`.** Let `σ` be a ring endomorphism of
`R` lifting the `p`-th power map modulo `p`. If the truncation of a Witt vector `x` to length
`n + 1` is divisible by `p`, then `p` divides the zeroth ghost component of `x` and
`w_(k+1)(x) ≡ σ(w_k(x))` modulo `p ^ (k + 2)` for every `k < n`. Unlike the converse
(`WittVector.natCast_dvd_truncate_iff_dvd_ghostComponent`), this needs no hypothesis on `p`. -/
theorem dvd_ghostComponent_of_natCast_dvd_truncate (σ : R →+* R)
    (hσ : ∀ a, (p : R) ∣ σ a - a ^ p) {n : ℕ} {x : 𝕎 R}
    (hx : (p : TruncatedWittVector p (n + 1) R) ∣ truncate (n + 1) x) :
    (p : R) ∣ ghostComponent 0 x ∧
      ∀ k < n, (p : R) ^ (k + 2) ∣ ghostComponent (k + 1) x - σ (ghostComponent k x) := by
  obtain ⟨z, hz⟩ := hx
  obtain ⟨z, rfl⟩ := truncate_surjective p (n + 1) R z
  -- Up to `n`, the ghost components of `x` are those of `p z`.
  have hxz : ∀ k ≤ n, ghostComponent k x = ghostComponent k ((p : 𝕎 R) * z) := fun k hk ↦ by
    simpa only [map_mul, map_natCast, TruncatedWittVector.ghostComponent_wittVector_truncate]
      using congrArg (TruncatedWittVector.ghostComponent ⟨k, by omega⟩) hz
  obtain ⟨h₀, h⟩ := dvd_ghostComponent_of_natCast_dvd σ hσ (dvd_mul_right (p : 𝕎 R) z)
  refine ⟨by rwa [hxz 0 (Nat.zero_le n)], fun k hk ↦ ?_⟩
  rw [hxz (k + 1) hk, hxz k hk.le]
  exact h k

/-- **Divisibility by `p` in Witt vectors of length `n + 1`.** Let `p` be a nonzerodivisor of `R`
and `σ` a ring endomorphism of `R` lifting the `p`-th power map modulo `p`. The truncation of a
Witt vector `x` to length `n + 1` is divisible by `p` if and only if `p` divides the zeroth ghost
component of `x` and `w_(k+1)(x) ≡ σ(w_k(x))` modulo `p ^ (k + 2)` for every `k < n`. Every element
of `W_(n+1)(R)` is such a truncation (`WittVector.truncate_surjective`). -/
theorem natCast_dvd_truncate_iff_dvd_ghostComponent (hp : (p : R) ∈ R⁰) (σ : R →+* R)
    (hσ : ∀ a, (p : R) ∣ σ a - a ^ p) {n : ℕ} (x : 𝕎 R) :
    (p : TruncatedWittVector p (n + 1) R) ∣ truncate (n + 1) x ↔ (p : R) ∣ ghostComponent 0 x ∧
      ∀ k < n, (p : R) ^ (k + 2) ∣ ghostComponent (k + 1) x - σ (ghostComponent k x) := by
  refine ⟨dvd_ghostComponent_of_natCast_dvd_truncate σ hσ, fun ⟨h₀, h⟩ ↦ ?_⟩
  have hdvd := natCast_dvd_of_pow_dvd_sub_map (p := p) σ (w := fun k ↦ ghostComponent k x) h₀ h
  -- Choose the quotients by `p` up to `n`, and junk values beyond.
  choose y hy using fun k ↦ (em (k ≤ n)).elim
    (fun hk ↦ (hdvd k hk).imp fun c hc _ ↦ hc) fun hk ↦ ⟨0, fun h ↦ absurd h hk⟩
  obtain ⟨z, hz⟩ := (TruncatedWittVector.exists_ghostComponent_eq_iff σ hσ (n := n + 1) y).2
    fun k hk ↦ by
      have hk' := h k (by omega)
      rwa [hy (k + 1) (by omega), hy k (by omega), map_mul, map_natCast, ← mul_sub,
        pow_succ', dvd_cancel_left_mem_nonZeroDivisors hp] at hk'
  refine ⟨z, TruncatedWittVector.ghostComponents_injective hp (funext fun i ↦ ?_)⟩
  simp only [map_mul, map_natCast, TruncatedWittVector.ghostComponent_wittVector_truncate, hz,
    hy _ (Nat.le_of_lt_succ i.isLt)]

end WittVector
