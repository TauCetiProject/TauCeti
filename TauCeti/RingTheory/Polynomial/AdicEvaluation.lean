/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Basic

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Adic contraction of polynomial evaluation

When the derivative evaluates into an ideal at a point, polynomial evaluation improves the
adic precision of an approximation to that point by one. This applies in particular to
polynomials whose reduction is a power monomial with exponent zero in the quotient. Iterating
evaluation gains one power of the ideal at each step along such an orbit.

For a polynomial `Q` over a ring `O` with `Q ≡ X ^ q` modulo an element `π` and an `O`-algebra
`A` in which `π ∣ q`, this gives the congruences for evaluation at `Q` in `A`: `Q(a) ≡ a ^ q`
modulo `π` (`Polynomial.dvd_aeval_sub_pow`), `a ≡ b` modulo `π ^ i` with `i ≠ 0` implies
`Q(a) ≡ Q(b)` modulo `π ^ (i + 1)` (`Polynomial.pow_succ_dvd_aeval_sub_aeval`), and its iterated
form (`Polynomial.pow_succ_dvd_iterate_aeval_sub`). The iterates commute with `O`-algebra maps
(`Polynomial.algHom_iterate_aeval`) and fix `0` when `Q(0) = 0` (`Polynomial.iterate_aeval_zero`).
-/

public section

namespace Polynomial

/-- If a coefficient map sends a polynomial to `X ^ q`, it sends its values to `q`-th powers. -/
theorem map_eval_of_map_eq_X_pow {R S : Type*} [Semiring R] [Semiring S]
    {P : R[X]} {g : R →+* S} {q : ℕ} (hP : P.map g = X ^ q) (x : R) :
    g (P.eval x) = g x ^ q := by
  rw [← eval_map_apply, hP, eval_X_pow]

/-- If `P` reduces to `X ^ q` and `q` vanishes modulo `I`, all derivative values lie in `I`. -/
theorem derivative_eval_mem_of_map_eq_X_pow {R : Type*} [Ring R] {P : R[X]}
    {I : Ideal R} [I.IsTwoSided] {q : ℕ}
    (hq : (q : R) ∈ I) (hP : P.map (Ideal.Quotient.mk I) = X ^ q) (y : R) :
    P.derivative.eval y ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval_map_apply, ← derivative_map, hP, derivative_X_pow]
  have hq' : (q : R ⧸ I) = 0 := by
    simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hq
  simp [hq']

variable {R : Type*} [CommRing R]

/-- Evaluation at a polynomial improves any positive-order congruence with `y` by one power of `I`
if the derivative at `y` belongs to `I`. -/
theorem eval_sub_eval_mem_pow_succ (P : R[X]) {I : Ideal R} {x y : R} {n : ℕ}
    (hn : n ≠ 0) (hderiv : P.derivative.eval y ∈ I) (h : x - y ∈ I ^ n) :
    P.eval x - P.eval y ∈ I ^ (n + 1) := by
  let r := Ideal.Quotient.mk (I ^ (n + 1))
  have hsq : r (x - y) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_le_pow_right (show n + 1 ≤ n * 2 by omega) (by
      rw [pow_mul]
      exact Ideal.pow_mem_pow h 2)
  have hlin : r (P.derivative.eval y * (x - y)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_succ']
    exact Ideal.mul_mem_mul hderiv h
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem (P.eval x) (P.eval y)).mp
  have he := (P.map r).eval_add_of_sq_eq_zero (r y) (r (x - y)) hsq
  simpa only [← map_add, add_sub_cancel, derivative_map, eval_map_apply, ← map_mul, hlin,
    add_zero] using he

/-- After `m` iterations, points congruent modulo `I` agree modulo `I ^ (m + 1)` if the
derivative evaluates into `I` at each of the first `m` points of the orbit of `y`. -/
theorem iterate_eval_sub_eval_mem_pow_succ (P : R[X]) {I : Ideal R} {x y : R}
    (h : x - y ∈ I) (m : ℕ) (hderiv : ∀ k < m, P.derivative.eval ((P.eval)^[k] y) ∈ I) :
    (P.eval)^[m] x - (P.eval)^[m] y ∈ I ^ (m + 1) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact P.eval_sub_eval_mem_pow_succ m.succ_ne_zero (hderiv m (Nat.lt_succ_self m))
      (ih fun k hk ↦ hderiv k (Nat.lt_succ_of_lt hk))

section Algebra

variable {O : Type*} [CommRing O] {A : Type*} [CommRing A] [Algebra O A] {π : O} {Q : O[X]}
  {q : ℕ}

/-- An `O`-algebra map commutes with the iterates of evaluation at `Q`. -/
theorem algHom_iterate_aeval {B : Type*} [CommRing B] [Algebra O B] (f : A →ₐ[O] B) (n : ℕ)
    (a : A) : f ((fun c ↦ aeval c Q)^[n] a) = (fun c ↦ aeval c Q)^[n] (f a) :=
  Function.Semiconj.iterate_right (fun c ↦ (aeval_algHom_apply f c Q).symm) n a

/-- If `Q(0) = 0`, every iterate of evaluation at `Q` fixes `0`. -/
theorem iterate_aeval_zero (hQ : Q.eval 0 = 0) (n : ℕ) : (fun c : A ↦ aeval c Q)^[n] 0 = 0 :=
  Function.iterate_fixed (by rw [← coeff_zero_eq_aeval_zero', coeff_zero_eq_eval_zero, hQ,
    map_zero]) n

/-- The congruence `Q ≡ X ^ q` modulo `π` over `O` gives the same congruence for the image of `Q`
over an `O`-algebra `A`, modulo the image of `π`. -/
theorem map_map_mk_eq_X_pow (hQ : Q.map (Ideal.Quotient.mk (Ideal.span {π})) = X ^ q) :
    (Q.map (algebraMap O A)).map (Ideal.Quotient.mk (Ideal.span {algebraMap O A π})) = X ^ q := by
  have hle : Ideal.span {π} ≤ (Ideal.span {algebraMap O A π}).comap (algebraMap O A) :=
    (Ideal.span_singleton_le_iff_mem _).2
      (Ideal.mem_comap.2 (Ideal.mem_span_singleton_self _))
  rw [Polynomial.map_map, ← Ideal.quotientMap_comp_mk hle, ← Polynomial.map_map, hQ,
    Polynomial.map_pow, map_X]

/-- If `Q ≡ X ^ q` modulo `π`, then `Q(a) ≡ a ^ q` modulo `π` in every `O`-algebra. -/
theorem dvd_aeval_sub_pow (hQ : Q.map (Ideal.Quotient.mk (Ideal.span {π})) = X ^ q) (a : A) :
    algebraMap O A π ∣ aeval a Q - a ^ q := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← eval_map_algebraMap,
    map_eval_of_map_eq_X_pow (map_map_mk_eq_X_pow hQ), map_pow]

/-- If `Q ≡ X ^ q` modulo `π` and `π ∣ q`, then `a ≡ b` modulo `π ^ i` with `i ≠ 0` implies
`Q(a) ≡ Q(b)` modulo `π ^ (i + 1)`. -/
theorem pow_succ_dvd_aeval_sub_aeval (hq : algebraMap O A π ∣ (q : A))
    (hQ : Q.map (Ideal.Quotient.mk (Ideal.span {π})) = X ^ q) {i : ℕ} (hi : i ≠ 0) {a b : A}
    (h : algebraMap O A π ^ i ∣ a - b) :
    algebraMap O A π ^ (i + 1) ∣ aeval a Q - aeval b Q := by
  rw [← eval_map_algebraMap, ← eval_map_algebraMap, ← Ideal.mem_span_singleton,
    ← Ideal.span_singleton_pow]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow] at h
  exact (Q.map (algebraMap O A)).eval_sub_eval_mem_pow_succ hi
    (derivative_eval_mem_of_map_eq_X_pow (Ideal.mem_span_singleton.2 hq)
      (map_map_mk_eq_X_pow hQ) b) h

/-- **Contraction.** If `Q ≡ X ^ q` modulo `π` and `π ∣ q`, then `a ≡ b` modulo `π` implies
`Q_m(a) ≡ Q_m(b)` modulo `π ^ (m + 1)` for the `m`-fold iterate `Q_m` of evaluation at `Q`. -/
theorem pow_succ_dvd_iterate_aeval_sub (hq : algebraMap O A π ∣ (q : A))
    (hQ : Q.map (Ideal.Quotient.mk (Ideal.span {π})) = X ^ q) {a b : A}
    (h : algebraMap O A π ∣ a - b) (m : ℕ) :
    algebraMap O A π ^ (m + 1) ∣
      (fun c ↦ aeval c Q)^[m] a - (fun c ↦ aeval c Q)^[m] b := by
  have hP : (fun c ↦ aeval c Q) = (Q.map (algebraMap O A)).eval :=
    funext fun c ↦ (eval_map_algebraMap Q c).symm
  rw [hP, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  rw [← Ideal.mem_span_singleton] at h
  exact (Q.map (algebraMap O A)).iterate_eval_sub_eval_mem_pow_succ h m fun _ _ ↦
    derivative_eval_mem_of_map_eq_X_pow (Ideal.mem_span_singleton.2 hq) (map_map_mk_eq_X_pow hQ) _

end Algebra

end Polynomial
