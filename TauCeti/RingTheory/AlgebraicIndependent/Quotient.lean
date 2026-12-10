/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Algebraic independence modulo an integer

Let `A` be a commutative ring and `p > 1` a natural number that is a non-zero-divisor of `A`.
If the reductions modulo `p` of a family `x` of elements of `A` are algebraically independent over
`ZMod p`, then `x` itself is algebraically independent over `ℤ`.

Indeed, if `f(x) = 0` for an integer polynomial `f`, then the reduction of `f` modulo `p`
vanishes at the reduction of `x`, so every coefficient of `f` is divisible by `p`. Writing
`f = p g`, the element `p` cancels in `A`, so `g(x) = 0` as well. Repeating, the coefficients of
`f` are divisible by every power of `p`, hence zero.

Consequently reduction modulo `p` does not increase transcendence degree:
`trdeg (ZMod p) (A ⧸ (p)) ≤ trdeg ℤ A`. For a finitely generated domain `A` of characteristic
zero, the right-hand side is the transcendence degree over `ℚ` of the fraction field, so this
bounds the dimension of the fibre of `Spec A → Spec ℤ` over `p`.

## Main results

* `AlgebraicIndependent.of_comp_quotientMk_span_natCast`: a family whose reduction modulo `p` is
  algebraically independent over `ZMod p` is algebraically independent over `ℤ`.
* `Algebra.trdeg_quotient_span_natCast_le`: `trdeg (ZMod p) (A ⧸ (p)) ≤ trdeg ℤ A`.
-/

public section

open MvPolynomial

variable {A : Type*} [CommRing A] {p : ℕ}
  [Algebra (ZMod p) (A ⧸ Ideal.span {(p : A)})]

/-- If `p > 1` is a non-zero-divisor of `A` and the reductions modulo `p` of a family `x` are
algebraically independent over `ZMod p`, then `x` is algebraically independent over `ℤ`. -/
theorem AlgebraicIndependent.of_comp_quotientMk_span_natCast {ι : Type*} {x : ι → A}
    (hp : 1 < p) (hpA : (p : A) ∈ nonZeroDivisors A)
    (hx : AlgebraicIndependent (ZMod p) (Ideal.Quotient.mk (Ideal.span {(p : A)}) ∘ x)) :
    AlgebraicIndependent ℤ x := by
  -- A relation `f(x) = 0` is `p` times a relation with integer coefficients.
  have step : ∀ f : MvPolynomial ι ℤ, aeval x f = 0 →
      ∃ g : MvPolynomial ι ℤ, f = C (p : ℤ) * g ∧ aeval x g = 0 := by
    intro f hf
    have hmap : MvPolynomial.map (Int.castRingHom (ZMod p)) f = 0 := by
      refine hx ?_
      rw [map_zero]
      change aeval _ (MvPolynomial.map (algebraMap ℤ (ZMod p)) f) = 0
      rw [aeval_map_algebraMap]
      rw [← map_zero (Ideal.Quotient.mkₐ ℤ (Ideal.span {(p : A)})), ← hf, comp_aeval_apply]
      rfl
    obtain ⟨g, rfl⟩ := (C_dvd_iff_dvd_coeff (p : ℤ) f).2 fun m ↦ by
      have := congrArg (fun g ↦ g.coeff m) hmap
      simpa [coeff_map, ZMod.intCast_zmod_eq_zero_iff_dvd] using this
    refine ⟨g, rfl, ?_⟩
    rw [map_mul, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_natCast] at hf
    exact (mul_right_mem_nonZeroDivisors_eq_zero_iff hpA).1 (by rwa [mul_comm])
  -- Hence every coefficient of a relation is divisible by every power of `p`.
  have hdvd : ∀ n : ℕ, ∀ f : MvPolynomial ι ℤ, aeval x f = 0 → ∀ m, (p : ℤ) ^ n ∣ f.coeff m := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro f hf m
      obtain ⟨g, rfl, hg⟩ := step f hf
      rw [coeff_C_mul, pow_succ']
      exact mul_dvd_mul_left _ (ih g hg m)
  refine algebraicIndependent_iff.2 fun f hf ↦ ?_
  ext m
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hdvd (f.coeff m).natAbs f hf m) ?_
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.lt_pow_self hp

/-- Reduction modulo a natural number `p > 1` that is a non-zero-divisor of `A` does not increase
transcendence degree: `trdeg (ZMod p) (A ⧸ (p)) ≤ trdeg ℤ A`. -/
theorem Algebra.trdeg_quotient_span_natCast_le (hp : 1 < p) (hpA : (p : A) ∈ nonZeroDivisors A) :
    Algebra.trdeg (ZMod p) (A ⧸ Ideal.span {(p : A)}) ≤ Algebra.trdeg ℤ A := by
  refine ciSup_le' fun s ↦ ?_
  -- Lift the independent set `s` to `A` along the quotient map.
  let y : s.val → A := fun a ↦ Function.surjInv Ideal.Quotient.mk_surjective a.val
  have hy : Ideal.Quotient.mk _ ∘ y = fun a : s.val ↦ a.val :=
    funext fun a ↦ Function.surjInv_eq Ideal.Quotient.mk_surjective a.val
  have hs : AlgebraicIndependent (ZMod p) fun a : s.val ↦ a.val := s.property
  exact (AlgebraicIndependent.of_comp_quotientMk_span_natCast hp hpA
    (hy ▸ hs)).cardinalMk_le_trdeg
