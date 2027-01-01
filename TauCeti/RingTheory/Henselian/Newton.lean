/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Newton's lemma in Henselian rings

Hensel's lemma (`HenselianRing.exists_isRoot`) lifts a root of `f` modulo `J` at which the
derivative is a unit modulo `J`. *Newton's lemma* allows the derivative to be small as well, as
long as the value of `f` is smaller than the square of the derivative: if `f(a) = f'(a)² c` with
`c ∈ J`, then `f` has a root `a + f'(a) c s` for some unit `s`. For a henselian valuation ring
this is the familiar form: when `|f(a)| < |f'(a)|²`, there is a root `b` with
`|b - a| ≤ |f(a)| / |f'(a)|`.

The proof substitutes `X = a + f'(a) Y`. By Taylor's formula
`f(a + d Y) = f(a) + d² Y + d² Y² H(Y)` for `d = f'(a)` and some polynomial `H`, so it is `d²`
times `c + Y + Y² H(Y)`, a polynomial with the simple root `0` modulo `J`. Hensel's lemma gives a
root `t ∈ J`, and `t (1 + t H(t)) = -c` with `1 + t H(t)` a unit, because `J` lies in the Jacobson
radical; so `t` is a unit multiple of `c`.

For a bound on the derivative in terms of powers of `J`, divide the value by the derivative
twice. The first quotient controls the precision of the root. The second lies in `J` and
supplies the input to Newton's lemma.

## Main results

* `TauCeti.HenselianRing.exists_isRoot_add_mul_of_eval_eq_mul`: Newton's lemma: if
  `f(a) = f'(a) ^ 2 * c` with `c ∈ J`, then `f` has a root `a + f'(a) * c * s` for some unit `s`.

* `TauCeti.HenselianRing.exists_isRoot_sub_mem_pow`: if `J ^ h ⊆ (f'(a))` and
  `f(a) ∈ J ^ n` with `2 * h < n`, a root is congruent to `a` modulo `J ^ (n - h)`.

## References

* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005, §4.1
  (Newton's lemma among the characterizations of henselian valued fields).
-/

public section

open Polynomial

namespace TauCeti.HenselianRing

variable {R : Type*} [CommRing R] {J : Ideal R} [HenselianRing R J]

/-- **Newton's lemma.** In a ring Henselian at `J`, if `f(a) = f'(a) ^ 2 * c` with `c ∈ J`, then
`f` has a root `a + f'(a) * c * s` for some unit `s`. -/
theorem exists_isRoot_add_mul_of_eval_eq_mul {f : R[X]} {a c : R} (hc : c ∈ J)
    (hf : f.eval a = f.derivative.eval a ^ 2 * c) :
    ∃ s : R, IsUnit s ∧ f.IsRoot (a + f.derivative.eval a * c * s) := by
  set d := f.derivative.eval a
  -- Taylor's formula at `a`: `f(a + Y) = f(a) + d Y + Y² H(Y)`.
  obtain ⟨H, hH⟩ : X ^ 2 ∣ taylor a f - C (f.eval a) - C d * X := by
    rw [X_pow_dvd_iff]
    intro n hn
    interval_cases n <;> simp [d, coeff_X, coeff_C]
  -- `f(a + d Y) = d² (c + Y + Y² H(d Y))`; the second factor has the simple root `0` mod `J`.
  obtain ⟨t, ht, htJ⟩ := _root_.HenselianRing.exists_isRoot (I := J)
    (f := C c + X + X ^ 2 * H.comp (C d * X)) (a₀ := 0) (by simpa using hc) (by simp)
  rw [sub_zero] at htJ
  have hft : f.eval (a + d * t) = d ^ 2 * (c + t + t ^ 2 * H.eval (d * t)) := by
    have := congrArg (eval (d * t)) hH
    simp only [eval_sub, eval_C, eval_mul, eval_X, eval_pow, taylor_eval] at this
    rw [add_comm a, sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp this), hf]
    ring
  have ht0 : c + t + t ^ 2 * H.eval (d * t) = 0 := by simpa [IsRoot] using ht
  -- `t (1 + t H(d t)) = -c`, and `1 + t H(d t)` is a unit since `t` lies in the Jacobson radical.
  obtain ⟨u, hu⟩ := (Ring.mem_jacobson_iff.mp (HenselianRing.jac htJ)) (H.eval (d * t))
  refine ⟨-↑u⁻¹, u⁻¹.isUnit.neg, ?_⟩
  have htu : t = c * -↑u⁻¹ := by
    rw [mul_neg, eq_neg_iff_add_eq_zero, ← u.mul_inv_cancel_left t, hu]
    linear_combination (↑u⁻¹ : R) * ht0
  rw [IsRoot, mul_assoc, ← htu, hft, ht0, mul_zero]

/-- If the derivative at `a` generates an ideal containing `J ^ h` and the value at `a` lies
in `J ^ n` with `2 * h < n`, there is a root congruent to `a` modulo `J ^ (n - h)`. -/
theorem exists_isRoot_sub_mem_pow {f : R[X]} {a : R} {h n : ℕ} (hn : 2 * h < n)
    (ha : f.eval a ∈ J ^ n) (hd : J ^ h ≤ Ideal.span {f.derivative.eval a}) :
    ∃ b, f.IsRoot b ∧ b - a ∈ J ^ (n - h) := by
  have split {m : ℕ} (hm : h ≤ m) :
      J ^ m ≤ Ideal.span {f.derivative.eval a} * J ^ (m - h) := by
    calc
      J ^ m = J ^ h * J ^ (m - h) := by rw [← pow_add, Nat.add_sub_of_le hm]
      _ ≤ _ := Ideal.mul_mono_left hd
  obtain ⟨z, hz, he⟩ := Ideal.mem_span_singleton_mul.mp (split (by omega) ha)
  obtain ⟨c, hc, hc'⟩ := Ideal.mem_span_singleton_mul.mp (split (by omega) hz)
  have hcJ : c ∈ J := by
    simpa only [pow_one] using (Ideal.pow_le_pow_right (m := 1) (by omega) hc)
  obtain ⟨s, -, hs⟩ := exists_isRoot_add_mul_of_eval_eq_mul hcJ (f := f) (a := a)
    (by rw [sq, mul_assoc, hc', he])
  refine ⟨_, hs, ?_⟩
  rw [add_sub_cancel_left, hc']
  exact (J ^ (n - h)).mul_mem_right s hz

end TauCeti.HenselianRing
