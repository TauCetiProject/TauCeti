/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.DividedPowers.Basic

/-!
# Basic lemmas on divided powers

This file supplements `Mathlib.RingTheory.DividedPowers.Basic` with `simp` registration for
basic `DividedPowers.dpow` evaluation rules, transport of `.dpow` along an ideal equality,
divisibility of positive-degree divided powers on a principal ideal, and agreement criteria on ideal
intersections.

## Main results

* `DividedPowers.dpow_null`, `DividedPowers.dpow_zero`, `DividedPowers.dpow_one`,
  `DividedPowers.dpow_eval_zero`: registered as `@[simp high]` lemmas.
* `DividedPowers.dpow_eval_zero_eq_ite`: `hI.dpow n 0 = if n = 0 then 1 else 0` for arbitrary `n`.
* `DividedPowers.eqRec_dpow`: transporting a `DividedPowers` structure along an ideal equality does
  not change `.dpow`.
* `DividedPowers.mul_dpow_eq_succ_mul`: `x * hI.dpow n x = (n + 1) * hI.dpow (n + 1) x` for
  `x ∈ I`.
* `DividedPowers.exists_dpow_eq_mul`: on a principal ideal `I = Ideal.span {x}`, every
  positive-degree divided power `hI.dpow n x` (`n ≠ 0`) is a multiple of `x`.
* `DividedPowers.coincide_on_inf`: if `I ⊓ J = I * J`, any divided power structures on `I` and on
  `J` agree on `I ⊓ J`.
* `DividedPowers.coincide_on_inf_bot_right`, `DividedPowers.coincide_on_inf_bot_left`: agreement of
  any divided power structure with `dividedPowersBot A` on `I ⊓ ⊥` and `⊥ ⊓ J`.
* `DividedPowers.map_dpow_eq_inv_factorial_smul`: any ring homomorphism `g : D →+* A` into a
  `ℚ`-algebra sends `γ.dpow n x` (for `x ∈ I`) to `(n ! : ℚ)⁻¹ • g x ^ n`.
-/

public section

open scoped Nat

namespace DividedPowers

attribute [simp high] dpow_null dpow_zero dpow_one dpow_eval_zero

/-- Evaluating `hI.dpow n` at `0` gives `1` in degree `0` and `0` in positive degree. -/
@[simp]
theorem dpow_eval_zero_eq_ite {A : Type*} [CommSemiring A] {I : Ideal A} (hI : DividedPowers I)
    (n : ℕ) : hI.dpow n 0 = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [I.zero_mem]
  · simp [hn]

/-- Transporting a `DividedPowers` structure along an equality of ideals preserves `.dpow`. -/
@[simp]
theorem eqRec_dpow {A : Type*} [CommSemiring A] {I J : Ideal A} (h : I = J)
    (hI : DividedPowers I) : (h ▸ hI).dpow = hI.dpow := by
  subst h
  rfl

/-- For `x ∈ I`, the product of `x` and `hI.dpow n x` is `n + 1` times `hI.dpow (n + 1) x`. -/
theorem mul_dpow_eq_succ_mul {A : Type*} [CommSemiring A] {I : Ideal A} (hI : DividedPowers I)
    {x : A} (hx : x ∈ I) (n : ℕ) : x * hI.dpow n x = (n + 1) * hI.dpow (n + 1) x := by
  have h := hI.mul_dpow (m := 1) (n := n) hx
  rwa [hI.dpow_one hx, add_comm 1 n, Nat.choose_one_right, Nat.cast_succ] at h

/-- On a principal ideal `I = Ideal.span {x}`, every positive-degree divided power `hI.dpow n x`
(`n ≠ 0`) is a multiple of the generator `x`. -/
theorem exists_dpow_eq_mul {A : Type*} [CommSemiring A] {I : Ideal A} (hI : DividedPowers I)
    {x : A} (hIx : I = Ideal.span {x}) {n : ℕ} (hn : n ≠ 0) :
    ∃ a : A, hI.dpow n x = x * a :=
  Ideal.mem_span_singleton.mp (hIx ▸ hI.dpow_mem hn (hIx ▸ Ideal.mem_span_singleton_self x))

section

variable {A : Type*} [CommSemiring A] {I J : Ideal A} (γ : DividedPowers I) (ε : DividedPowers J)

/-- If `I ⊓ J = I * J`, any divided power structures on `I` and on `J` agree on `I ⊓ J`. -/
theorem coincide_on_inf (hIJ : I ⊓ J = I * J) {n : ℕ} {w : A} (hw : w ∈ I ⊓ J) :
    γ.dpow n w = ε.dpow n w :=
  γ.coincide_on_smul ε (by rwa [Ideal.smul_eq_mul, ← hIJ])

/-- Any divided power structure on `I` agrees with `dividedPowersBot A` on `I ⊓ ⊥`. -/
theorem coincide_on_inf_bot_right :
    ∀ n, ∀ w ∈ I ⊓ ⊥, γ.dpow n w = (dividedPowersBot A).dpow n w :=
  fun _ _ ↦ coincide_on_inf γ (dividedPowersBot A) ((inf_bot_eq I).trans (Ideal.mul_bot I).symm)

/-- `dividedPowersBot A` agrees with any divided power structure on `J` on `⊥ ⊓ J`. -/
theorem coincide_on_inf_bot_left :
    ∀ n, ∀ w ∈ ⊥ ⊓ J, (dividedPowersBot A).dpow n w = ε.dpow n w :=
  fun n w hw ↦ (coincide_on_inf_bot_right ε n w ⟨hw.2, hw.1⟩).symm

end

/-- Any ring homomorphism `g : D →+* A` into a `ℚ`-algebra sends `γ.dpow n x` (for `x ∈ I`) to
`(n ! : ℚ)⁻¹ • g x ^ n`. -/
theorem map_dpow_eq_inv_factorial_smul {D A : Type*} [CommSemiring D] [CommSemiring A]
    [Algebra ℚ A] {I : Ideal D} (γ : DividedPowers I) (g : D →+* A) {x : D} (hx : x ∈ I)
    (n : ℕ) : g (γ.dpow n x) = (n ! : ℚ)⁻¹ • g x ^ n := by
  have h : (n ! : ℚ) • g (γ.dpow n x) = g x ^ n := by
    have hfac := congrArg g (γ.factorial_mul_dpow_eq_pow (n := n) hx)
    rw [map_mul, map_natCast, map_pow, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ] at hfac
    exact hfac
  rw [← h, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

end DividedPowers
