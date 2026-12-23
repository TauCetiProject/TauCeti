/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Topology.Instances.ENat
public import TauCeti.RingTheory.Henselian.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import TauCeti.Algebra.Polynomial.Identities
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Henselian.Newton

/-!
# Hensel's lemma with an estimate over a discrete valuation ring

Let `A` be a discrete valuation ring with additive valuation `v = IsDiscreteValuationRing.addVal`,
and let `F` be a polynomial over `A`. If `y₀` is an approximate root of `F` in the sense that
`2 v(F'(y₀)) < v(F(y₀))`, then `F` has a root `z` with
`v(F(y₀)) = v(F'(y₀)) + v(z − y₀)`, and `z` is the only root of `F` with
`v(F'(y₀)) < v(z − y₀)`. This is Mathlib's `hensels_lemma`, which is stated over `ℤ_[p]` in norm
spelling, here over an arbitrary Henselian discrete valuation ring (for instance a complete one,
by `TauCeti.IsAdicComplete.henselianLocalRing`) in `addVal` spelling.

The quantitative statement is what distinguishes this from `HenselianLocalRing`, which lifts a
simple root modulo the maximal ideal without a distance bound: the estimate locates the root in a
ball around `y₀` whose radius is read off `F(y₀)` and `F'(y₀)`, which is what is needed to count
roots of nearby polynomials. If `U f + V f' = β` is a Bézout certificate for `f` and its
derivative, then every `g` whose coefficients differ from those of `f` by elements of order larger
than `2 v(β)` has as many roots as `f`: each root of `f` lifts to a root of `g` close to it, and
conversely.

The following estimates hold over any discrete valuation ring. Two distinct
roots `z ≠ z'` of `F` satisfy `v(z' − z) ≤ v(F'(z))`, by the Taylor expansion of `F` at `z`;
the order of `F'` is constant on the ball `v(y' − y) > v(F'(y))`; and a root at distance of
order at least `r ≥ d` from `x`, with `v(F'(x)) ≥ d`, forces `v(F(x)) ≥ r + d`.

## Main results

* `Polynomial.eq_of_isRoot_of_addVal_lt`: a root of `F` closer to a root `z` than the order of
  `F'(z)` is `z`.
* `Polynomial.addVal_derivative_eval_eq_of_lt`: the order of `F'` is constant on the ball
  `v(y' − y) > v(F'(y))`.
* `Polynomial.le_addVal_eval_of_isRoot`: a root in a ball of order `r ≥ d` forces the value
  at its center to have order at least `r + d`, if the derivative there has order at least `d`.
* `Polynomial.exists_isRoot_addVal_eval_eq`: Hensel's lemma with an estimate, a root `z` with
  `v(F(y₀)) = v(F'(y₀)) + v(z − y₀)`.
* `Polynomial.existsUnique_isRoot_addVal_lt`: that root is the unique root of `F` in the ball
  `v(z − y₀) > v(F'(y₀))`.
* `Polynomial.newtonStep` divides exactly and preserves `d = v(F'(y₀))` if `2 d < v(F(y₀))`.
* `Polynomial.le_addVal_sub_iterate_newtonStep` bounds the error order below by `d + 2 ^ n * e`
  after `n` steps for any root `z` with `v(z − y₀) > d` and `d + e ≤ v(z − y₀)` over any
  discrete valuation ring.
* `Polynomial.tendsto_addVal_sub_iterate_newtonStep` gives convergence to any such root
  over an arbitrary discrete valuation ring.
* `Polynomial.exists_isRoot_tendsto_addVal_sub_iterate_newtonStep` gives convergence to the
  estimated root under Hensel's strict inequality and Henselianity, without completeness.
* `Polynomial.existsUnique_isRoot_le_addVal_iff`: a closed ball of order `r > v(F'(y₀))`
  contains exactly one root if and only if `r + v(F'(y₀)) ≤ v(F(y₀))`.
* `Polynomial.addVal_derivative_eval_le_of_lt`: if `U F + V F' = β`, the order of `F'` is at most
  `v(β)` wherever `F` has order larger than `v(β)`.
* `Polynomial.exists_isRoot_addVal_lt_of_eq_add_C_mul`: a root `y` of `F` lifts to a nearby root
  of a perturbation `F + δ k`, when the order of `δ` exceeds twice that of `F'(y)`.
* `Polynomial.card_roots_le_of_eq_add_C_mul`: a perturbation `F + δ k` of `F`, with `δ` of order
  larger than twice that of `F'` at each root of `F`, has at least as many roots as `F`.
* `Polynomial.card_roots_eq_of_addVal_lt_coeff_sub`: a polynomial whose coefficients are close to
  those of `f`, compared with a Bézout certificate for `f` and `f'`, has as many roots as `f`.

## Implementation notes

Write `d = F'(y₀)`. The hypothesis makes `F(y₀) = d² c` with `c ∈ 𝔪`, so Newton's lemma
(`TauCeti.HenselianRing.exists_isRoot_add_mul_of_eval_eq_mul`) gives a root `z = y₀ + d c s` of
`F` with `s` a unit. Then `v(z - y₀) = v(d) + v(c)`, which is the estimate.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chap. II, §2.
-/

public section

open IsDiscreteValuationRing

namespace Polynomial

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

/-- **Separation of roots.** A root `z'` of `F` whose distance to a root `z` has order larger than
that of `F'(z)` is equal to `z`. Equivalently, two distinct roots `z ≠ z'` of `F` satisfy
`addVal (z' - z) ≤ addVal (F'(z))`. -/
theorem eq_of_isRoot_of_addVal_lt (F : A[X]) {z z' : A} (hz : F.IsRoot z) (hz' : F.IsRoot z')
    (hlt : addVal A (F.derivative.eval z) < addVal A (z' - z)) : z' = z := by
  obtain ⟨k, hk⟩ := exists_mul_sq_add_linear_part_eq_eval_add F z (z' - z)
  rw [add_sub_cancel, hz'.eq_zero, hz.eq_zero, add_zero] at hk
  by_contra hne
  -- The Taylor expansion at `z` gives `(k (z' - z) + F'(z)) (z' - z) = 0`.
  have hfac : (k * (z' - z) + F.derivative.eval z) * (z' - z) = 0 := by
    linear_combination hk
  have hder : F.derivative.eval z = -(k * (z' - z)) :=
    eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hne))
  refine hlt.not_ge ?_
  rw [hder, addVal_le_iff_dvd]
  exact (dvd_mul_left _ _).neg_right

/-- The order of the derivative is constant on a ball whose radius exceeds it: if
`addVal (F'(y)) < addVal (y' - y)`, then `F'(y')` and `F'(y)` have the same order. -/
theorem addVal_derivative_eval_eq_of_lt (F : A[X]) {y y' : A}
    (hlt : addVal A (F.derivative.eval y) < addVal A (y' - y)) :
    addVal A (F.derivative.eval y') = addVal A (F.derivative.eval y) := by
  have hdiff : addVal A (y' - y) ≤
      addVal A (F.derivative.eval y' - F.derivative.eval y) :=
    addVal_le_iff_dvd.mpr (sub_dvd_eval_sub y' y _)
  rw [← add_sub_cancel (F.derivative.eval y) (F.derivative.eval y')]
  exact (addVal A).map_add_eq_of_lt_left (hlt.trans_le hdiff)

/-- **The order of the derivative is bounded by a Bézout certificate.** If `U F + V F' = β`, then
at every point where `F` has order larger than `β` (for instance at a root of `F`, when
`β ≠ 0`), the order of `F'` is at most that of `β`. -/
theorem addVal_derivative_eval_le_of_lt {F U V : A[X]} {β : A}
    (hβ : U * F + V * derivative F = C β) {y : A} (hy : addVal A β < addVal A (F.eval y)) :
    addVal A (F.derivative.eval y) ≤ addVal A β := by
  by_contra! hlt
  have hβy : U.eval y * F.eval y + V.eval y * F.derivative.eval y = β := by
    simpa using congrArg (eval y) hβ
  refine ((lt_min ?_ ?_).trans_le ((addVal A).map_add _ _)).ne (congrArg _ hβy).symm
  · rw [addVal_mul]
    exact hy.trans_le le_add_self
  · rw [addVal_mul]
    exact hlt.trans_le le_add_self

/-- **Hensel's lemma with an estimate** over a Henselian discrete valuation ring. If the order of
`F` at `y₀` exceeds twice the order of its derivative there, then `F` has a root `z` whose
distance to `y₀` has order exactly `addVal (F(y₀)) - addVal (F'(y₀))`. This is the existence
part of Mathlib's `hensels_lemma` in `addVal` spelling; the uniqueness of `z` in that ball is
`Polynomial.existsUnique_isRoot_addVal_lt`. -/
theorem exists_isRoot_addVal_eval_eq [HenselianLocalRing A] (F : A[X]) (y₀ : A)
    (hlt : addVal A (F.derivative.eval y₀) + addVal A (F.derivative.eval y₀) <
      addVal A (F.eval y₀)) :
    ∃ z : A, F.IsRoot z ∧
      addVal A (F.eval y₀) = addVal A (F.derivative.eval y₀) + addVal A (z - y₀) := by
  set d := F.derivative.eval y₀
  -- Newton's lemma applies with `F(y₀) = d² c`, where `c` lies in the maximal ideal.
  obtain ⟨c, hc⟩ : d * d ∣ F.eval y₀ := by
    rw [← addVal_le_iff_dvd, addVal_mul]
    exact hlt.le
  have hval : addVal A (F.eval y₀) = addVal A d + addVal A d + addVal A c := by
    rw [hc, addVal_mul, addVal_mul]
  have hcm : c ∈ IsLocalRing.maximalIdeal A := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← addVal_eq_zero_iff]
    intro h0
    rw [hval, h0, add_zero] at hlt
    exact hlt.false
  obtain ⟨s, hs, hroot⟩ := TauCeti.HenselianRing.exists_isRoot_add_mul_of_eval_eq_mul hcm
    (f := F) (a := y₀) (by rw [hc, sq])
  refine ⟨_, hroot, ?_⟩
  rw [add_sub_cancel_left, hval, addVal_mul, addVal_mul, addVal_eq_zero_iff.mpr hs, add_zero,
    add_assoc]

/-- **Hensel's lemma with uniqueness** over a Henselian discrete valuation ring. If the order of
`F` at `y₀` exceeds twice the order of its derivative there, then `F` has exactly one root `z`
whose distance to `y₀` has order larger than that of `F'(y₀)`. Its distance to `y₀` is given by
`Polynomial.exists_isRoot_addVal_eval_eq`. -/
theorem existsUnique_isRoot_addVal_lt [HenselianLocalRing A] (F : A[X]) (y₀ : A)
    (hlt : addVal A (F.derivative.eval y₀) + addVal A (F.derivative.eval y₀) <
      addVal A (F.eval y₀)) :
    ∃! z : A, F.IsRoot z ∧ addVal A (F.derivative.eval y₀) < addVal A (z - y₀) := by
  obtain ⟨z, hz, hval⟩ := F.exists_isRoot_addVal_eval_eq y₀ hlt
  have hzlt : addVal A (F.derivative.eval y₀) < addVal A (z - y₀) :=
    lt_of_add_lt_add_left (hval ▸ hlt)
  refine ⟨z, ⟨hz, hzlt⟩, fun z' ⟨hz', hz'lt⟩ ↦ F.eq_of_isRoot_of_addVal_lt hz hz' ?_⟩
  rw [F.addVal_derivative_eval_eq_of_lt hzlt, ← sub_sub_sub_cancel_right z' z y₀]
  exact lt_min hz'lt hzlt |>.trans_le ((addVal A).map_sub _ _)

/-- A root in a ball of radius order `r ≥ d` forces the value at its center to have order
at least `r + d`, provided the derivative there has order at least `d`. No Henselian hypothesis
is needed, and infinite orders are allowed. -/
theorem le_addVal_eval_of_isRoot {F : A[X]} {x z : A} {d r : ℕ∞}
    (hd : d ≤ addVal A (F.derivative.eval x)) (hdr : d ≤ r)
    (hz : F.IsRoot z) (hball : r ≤ addVal A (z - x)) :
    r + d ≤ addVal A (F.eval x) := by
  obtain ⟨k, hk⟩ := exists_mul_sq_add_linear_part_eq_eval_add F x (z - x)
  rw [add_sub_cancel, hz.eq_zero] at hk
  have heq : F.eval x = -(k * (z - x) ^ 2 + F.derivative.eval x * (z - x)) := by
    linear_combination hk
  rw [heq, (addVal A).map_neg]
  refine (addVal A).map_le_add ?_ ?_
  · rw [addVal_mul, addVal_pow, two_nsmul]
    calc
      r + d ≤ addVal A (z - x) + addVal A (z - x) := add_le_add hball (hdr.trans hball)
      _ ≤ addVal A k + (addVal A (z - x) + addVal A (z - x)) := le_add_self
  · rw [addVal_mul, add_comm r]
    exact add_le_add hd hball

omit [IsDomain A] [IsDiscreteValuationRing A] in
section
variable (F : A[X]) {x : A}

/-- One Newton step using `IsDiscreteValuationRing.quotient`. Unlike `Polynomial.newtonMap`,
this can divide by a nonunit. It fixes `x` if the derivative vanishes or does not divide
the value. Otherwise it subtracts a quotient, unique over a domain. -/
noncomputable def newtonStep (x : A) : A := x - quotient (F.eval x) (F.derivative.eval x)

/-- A Newton step subtracts the quotient of the value by the derivative. -/
theorem newtonStep_apply (x : A) :
    F.newtonStep x = x - quotient (F.eval x) (F.derivative.eval x) := (rfl)

/-- A Newton step fixes a point where the derivative vanishes. -/
@[simp] theorem newtonStep_apply_of_derivative_eval_eq_zero (h : F.derivative.eval x = 0) :
    F.newtonStep x = x := by simp [newtonStep_apply, quotient, h]

/-- A Newton step fixes a point where the derivative does not divide the value. -/
@[simp] theorem newtonStep_apply_of_not_dvd (h : ¬ F.derivative.eval x ∣ F.eval x) :
    F.newtonStep x = x := by simp [newtonStep_apply, quotient, h]

/-- If the derivative divides the value, the Newton step solves the linearized equation. -/
theorem eval_eq_derivative_eval_mul_sub_newtonStep (h : F.derivative.eval x ∣ F.eval x) :
    F.eval x = F.derivative.eval x * (x - F.newtonStep x) := by
  simpa only [newtonStep_apply, sub_sub_cancel] using h.eq_mul_quotient

/-- Over a ring without zero divisors, a nonzero derivative determines the exact correction. -/
theorem newtonStep_eq_sub_of_eval_eq_mul [NoZeroDivisors A] (hd : F.derivative.eval x ≠ 0)
    {c : A} (h : F.eval x = F.derivative.eval x * c) : F.newtonStep x = x - c := by
  have he := F.eval_eq_derivative_eval_mul_sub_newtonStep (x := x) ⟨c, h⟩
  rw [mul_left_cancel₀ hd (h.symm.trans he), sub_sub_cancel]

/-- A Newton step fixes every root over a ring without zero divisors. -/
@[simp] theorem newtonStep_apply_of_eval_eq_zero [NoZeroDivisors A] (h : F.eval x = 0) :
    F.newtonStep x = x := by
  by_cases hd : F.derivative.eval x = 0
  · exact F.newtonStep_apply_of_derivative_eval_eq_zero hd
  rw [F.newtonStep_eq_sub_of_eval_eq_mul hd (c := 0) (by rwa [mul_zero]), sub_zero]

/-- Over a ring without zero divisors, if the derivative divides the value at `x`, then
the Newton step fixes `x` exactly when `x` is a root. -/
@[simp] theorem newtonStep_eq_self_iff [NoZeroDivisors A] (h : F.derivative.eval x ∣ F.eval x) :
    F.newtonStep x = x ↔ F.eval x = 0 := by
  refine ⟨fun hx ↦ ?_, F.newtonStep_apply_of_eval_eq_zero⟩
  simpa only [hx, sub_self, mul_zero] using F.eval_eq_derivative_eval_mul_sub_newtonStep h

/-- For an exact Newton step, the linearization at `x` agrees with `F` modulo `(z - x) ^ 2`. -/
theorem sub_sq_dvd_eval_sub_mul_sub_newtonStep (h : F.derivative.eval x ∣ F.eval x) (z : A) :
    (z - x) ^ 2 ∣ F.eval z - F.derivative.eval x * (z - F.newtonStep x) := by
  rw [← sub_add_sub_cancel z x (F.newtonStep x), mul_add,
    ← F.eval_eq_derivative_eval_mul_sub_newtonStep h, sq, add_comm, ← sub_sub]
  exact F.mul_dvd_eval_sub_eval_sub_mul (by simp) dvd_rfl dvd_rfl

end

section
variable (F : A[X]) {a : A}
    (h : addVal A (F.derivative.eval a) + addVal A (F.derivative.eval a) < addVal A (F.eval a))
include h

private theorem newtonStep_invariant (n : ℕ) :
    addVal A (F.derivative.eval (F.newtonStep^[n] a)) = addVal A (F.derivative.eval a) ∧
    addVal A (F.derivative.eval a) + addVal A (F.derivative.eval a) <
      addVal A (F.eval (F.newtonStep^[n] a)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set x := F.newtonStep^[n] a
    by_cases hroot : F.eval x = 0
    · simpa only [F.newtonStep_apply_of_eval_eq_zero hroot] using ih
    obtain ⟨hd, hx⟩ := ih
    have hdvd := addVal_le_iff_dvd.mp (hd.le.trans (le_self_add.trans hx.le))
    rw [F.eval_eq_derivative_eval_mul_sub_newtonStep hdvd, addVal_mul, hd,
      (addVal A).map_sub_swap x] at hx
    have hstep := lt_of_add_lt_add_left hx
    refine ⟨(F.addVal_derivative_eval_eq_of_lt (hd.trans_lt hstep)).trans hd, ?_⟩
    have hsq := F.sub_sq_dvd_eval_sub_mul_sub_newtonStep hdvd (F.newtonStep x)
    simp only [sub_self, mul_zero, sub_zero, ← addVal_le_iff_dvd, addVal_pow, two_nsmul] at hsq
    exact (ENat.add_lt_add hstep hstep).trans_le hsq

/-- Under Hensel's strict inequality the derivative keeps its initial order at every iterate. -/
theorem addVal_derivative_eval_iterate_newtonStep (n : ℕ) :
    addVal A (F.derivative.eval (F.newtonStep^[n] a)) = addVal A (F.derivative.eval a) :=
  (F.newtonStep_invariant h n).1

/-- Hensel's strict inequality holds at every Newton iterate if it holds at the start. -/
theorem addVal_derivative_eval_add_lt_addVal_eval_iterate_newtonStep (n : ℕ) :
    addVal A (F.derivative.eval (F.newtonStep^[n] a)) +
      addVal A (F.derivative.eval (F.newtonStep^[n] a)) <
      addVal A (F.eval (F.newtonStep^[n] a)) := by
  simpa only [F.addVal_derivative_eval_iterate_newtonStep h] using (F.newtonStep_invariant h n).2

/-- Under Hensel's strict inequality no Newton iterate is a zero of the derivative. -/
theorem derivative_eval_iterate_newtonStep_ne_zero (n : ℕ) :
    F.derivative.eval (F.newtonStep^[n] a) ≠ 0 := by
  rw [ne_eq, ← addVal_eq_top_iff, F.addVal_derivative_eval_iterate_newtonStep h]
  exact ne_top_of_lt (le_self_add.trans_lt h)

/-- Under Hensel's strict inequality the derivative divides the value at every iterate. -/
theorem derivative_eval_iterate_newtonStep_dvd_eval (n : ℕ) :
    F.derivative.eval (F.newtonStep^[n] a) ∣ F.eval (F.newtonStep^[n] a) :=
  addVal_le_iff_dvd.mp (le_self_add.trans
    (F.addVal_derivative_eval_add_lt_addVal_eval_iterate_newtonStep h n).le)

/-- Under Hensel's strict inequality the correction at each step solves the linearized equation. -/
theorem eval_iterate_newtonStep_eq_derivative_eval_mul_sub (n : ℕ) :
    F.eval (F.newtonStep^[n] a) =
      F.derivative.eval (F.newtonStep^[n] a) * (F.newtonStep^[n] a - F.newtonStep^[n + 1] a) := by
  rw [Function.iterate_succ_apply']
  exact F.eval_eq_derivative_eval_mul_sub_newtonStep
    (F.derivative_eval_iterate_newtonStep_dvd_eval h n)

end

/-- For a root in the Hensel ball, an initial error of order at least `d + e`, where
`d = v(F'(a))`, gives an error of order at least `d + 2 ^ n * e` after `n` Newton steps. -/
theorem le_addVal_sub_iterate_newtonStep (F : A[X]) {a z : A} (hz : F.IsRoot z)
    (ha : addVal A (F.derivative.eval a) < addVal A (z - a)) {e : ℕ∞}
    (he : addVal A (F.derivative.eval a) + e ≤ addVal A (z - a)) (n : ℕ) :
    addVal A (F.derivative.eval a) + 2 ^ n * e ≤ addVal A (z - F.newtonStep^[n] a) := by
  set d := addVal A (F.derivative.eval a)
  have hd := ne_top_of_lt ha
  have h : d + d < addVal A (F.eval a) :=
    ((ENat.add_lt_add_iff_right hd).2 ha).trans_le (le_addVal_eval_of_isRoot le_rfl ha.le hz le_rfl)
  induction n with
  | zero => simpa using he
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hsq := F.sub_sq_dvd_eval_sub_mul_sub_newtonStep
      (F.derivative_eval_iterate_newtonStep_dvd_eval h n) z
    rw [hz.eq_zero, zero_sub, dvd_neg, ← addVal_le_iff_dvd] at hsq
    rw [addVal_pow, two_nsmul, addVal_mul, F.addVal_derivative_eval_iterate_newtonStep h] at hsq
    apply (ENat.add_le_add_iff_left hd).1
    exact le_trans (le_of_eq (by ring)) ((add_le_add ih ih).trans hsq)

open Filter Topology in
/-- Over any discrete valuation ring, the Newton iterates from `a` converge in the maximal-ideal
topology to a given root `z` if `v(z - a) > v(F'(a))`. -/
theorem tendsto_addVal_sub_iterate_newtonStep (F : A[X]) {a z : A} (hz : F.IsRoot z)
    (ha : addVal A (F.derivative.eval a) < addVal A (z - a)) :
    Tendsto (fun n ↦ addVal A (z - F.newtonStep^[n] a)) atTop (𝓝 ⊤) := by
  refine tendsto_nhds_top_mono' ENat.tendsto_natCast_nhds_top fun n ↦ ?_
  have hbound := F.le_addVal_sub_iterate_newtonStep hz ha (Order.add_one_le_of_lt ha) n
  rw [mul_one] at hbound
  exact le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
    (le_add_self.trans hbound)

open Filter Topology in
/-- Under Hensel's strict inequality the Newton iterates converge in the maximal-ideal topology
to the root of `exists_isRoot_addVal_eval_eq`. -/
theorem exists_isRoot_tendsto_addVal_sub_iterate_newtonStep [HenselianLocalRing A]
    (F : A[X]) (a : A)
    (h : addVal A (F.derivative.eval a) + addVal A (F.derivative.eval a) < addVal A (F.eval a)) :
    ∃ z : A, F.IsRoot z ∧
      addVal A (F.eval a) = addVal A (F.derivative.eval a) + addVal A (z - a) ∧
      Tendsto (fun n ↦ addVal A (z - F.newtonStep^[n] a)) atTop (𝓝 ⊤) := by
  obtain ⟨z, hz, he⟩ := F.exists_isRoot_addVal_eval_eq a h
  rw [he] at h
  exact ⟨z, hz, he, F.tendsto_addVal_sub_iterate_newtonStep hz (lt_of_add_lt_add_left h)⟩

/-- A closed ball strictly smaller than the derivative scale contains exactly one root
precisely when evaluation at its center has the corresponding extra order. Radius orders
may be extended naturals; order `⊤` gives the singleton ball `{x}`. -/
theorem existsUnique_isRoot_le_addVal_iff [HenselianLocalRing A] (F : A[X]) (x : A)
    {r : ℕ∞} (hdr : addVal A (F.derivative.eval x) < r) :
    (∃! z : A, F.IsRoot z ∧ r ≤ addVal A (z - x)) ↔
      r + addVal A (F.derivative.eval x) ≤ addVal A (F.eval x) := by
  have hd : addVal A (F.derivative.eval x) ≠ ⊤ := ne_top_of_lt hdr
  constructor
  · rintro ⟨z, ⟨hz, hball⟩, -⟩
    exact le_addVal_eval_of_isRoot le_rfl hdr.le hz hball
  · intro hval
    have hlt : addVal A (F.derivative.eval x) + addVal A (F.derivative.eval x) <
        addVal A (F.eval x) :=
      ((ENat.add_lt_add_iff_right hd).2 hdr).trans_le hval
    obtain ⟨z, hz, hdist⟩ := F.exists_isRoot_addVal_eval_eq x hlt
    have hball : r ≤ addVal A (z - x) := by
      rw [hdist, add_comm r] at hval
      exact (ENat.add_le_add_iff_left hd).1 hval
    obtain ⟨w, -, huniq⟩ := F.existsUnique_isRoot_addVal_lt x hlt
    have hzw : z = w := huniq z ⟨hz, hdr.trans_le hball⟩
    exact ⟨z, ⟨hz, hball⟩, fun z' ⟨hz', h'⟩ ↦
      (huniq z' ⟨hz', hdr.trans_le h'⟩).trans hzw.symm⟩

/-- **Roots survive a small perturbation.** Let `G = F + δ k` and let `y` be a root of `F` at which
the order of `δ` exceeds twice that of `F'(y)`. Then `G` has a root `z` with `z - y` of order
greater than that of `F'(y)`. This is Hensel's lemma for `G` at `y`, where `G(y) = δ k(y)`. -/
theorem exists_isRoot_addVal_lt_of_eq_add_C_mul [HenselianLocalRing A] {F G k : A[X]} {δ : A}
    (hG : G = F + C δ * k) {y : A} (hy : F.IsRoot y)
    (hδ : addVal A (F.derivative.eval y) + addVal A (F.derivative.eval y) < addVal A δ) :
    ∃ z, G.IsRoot z ∧ addVal A (F.derivative.eval y) < addVal A (z - y) := by
  have hder : addVal A (G.derivative.eval y) = addVal A (F.derivative.eval y) := by
    rw [hG, derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C]
    refine (addVal A).map_add_eq_of_lt_left ?_
    rw [addVal_mul]
    exact (le_self_add.trans_lt hδ).trans_le le_self_add
  have h := G.existsUnique_isRoot_addVal_lt y <| by
    rw [hder, hG, eval_add, hy.eq_zero, zero_add, eval_mul, eval_C, addVal_mul]
    exact hδ.trans_le le_self_add
  rw [hder] at h
  exact h.exists

/-- **A small perturbation has at least as many roots.** Let `G = F + δ k`, where at
every root `y` of `F` the order of `δ` exceeds twice that of `F'(y)`. Then `G` has at least as
many roots as `F`, counted with multiplicity. -/
theorem card_roots_le_of_eq_add_C_mul [HenselianLocalRing A] {F G k : A[X]} {δ : A}
    (hG : G = F + C δ * k)
    (hδ : ∀ y, F.IsRoot y →
      addVal A (F.derivative.eval y) + addVal A (F.derivative.eval y) < addVal A δ) :
    F.roots.card ≤ G.roots.card := by
  classical
  rcases eq_or_ne F 0 with rfl | hF0
  · simp
  rcases eq_or_ne G 0 with rfl | hG0
  · -- Then `F = -δ k` has no roots, as the order of `F'` at a root would be at least that of `δ`.
    have hF : F = -(C δ * k) := eq_neg_of_add_eq_zero_left hG.symm
    have hroots : F.roots = 0 := Multiset.eq_zero_of_forall_notMem fun y hy ↦ by
      have hy := isRoot_of_mem_roots hy
      have hder : addVal A (F.derivative.eval y) = addVal A δ + addVal A (k.derivative.eval y) := by
        rw [hF, derivative_neg, derivative_C_mul, eval_neg, eval_mul, eval_C, (addVal A).map_neg,
          addVal_mul]
      have := hδ y hy
      rw [hder] at this
      exact not_le.mpr this (le_self_add.trans (add_le_add_left le_self_add _))
    simp [hroots]
  -- Hensel's lemma for `G` at a root `y` of `F`, where `G(y) = δ k(y)`.
  have hlift (y : A) (hy : F.IsRoot y) :
      ∃ z, G.IsRoot z ∧ addVal A (F.derivative.eval y) < addVal A (z - y) :=
    exists_isRoot_addVal_lt_of_eq_add_C_mul hG hy (hδ y hy)
  choose! φ hφ hφlt using hlift
  -- The roots of `F` are simple, since `F'` vanishes at none of them.
  have hnodup : F.roots.Nodup := by
    refine Multiset.nodup_iff_count_le_one.2 fun y ↦ ?_
    rw [count_roots, ← not_lt, one_lt_rootMultiplicity_iff_isRoot hF0]
    rintro ⟨hy, hy'⟩
    have := hδ y hy
    rw [hy'.eq_zero, addVal_zero, top_add] at this
    exact not_top_lt this
  rw [← Multiset.toFinset_card_of_nodup hnodup]
  refine (Finset.card_le_card_of_injOn φ (fun y hy ↦ ?_) fun y₁ hy₁ y₂ hy₂ h ↦ ?_).trans
    (Multiset.toFinset_card_le _)
  · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hG0]
    exact hφ y (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hy))
  -- Two roots of `F` lifting to the same root `z` of `G` are closer than the order of `F'`.
  rw [Finset.mem_coe, Multiset.mem_toFinset] at hy₁ hy₂
  have h₁ := hφlt y₁ (isRoot_of_mem_roots hy₁)
  have h₂ := hφlt y₂ (isRoot_of_mem_roots hy₂)
  have h₂' : addVal A (F.derivative.eval y₁) < addVal A (y₂ - φ y₁) := by
    rw [← F.addVal_derivative_eval_eq_of_lt h₁, h, F.addVal_derivative_eval_eq_of_lt h₂,
      (addVal A).map_sub_swap]
    exact h₂
  refine (F.eq_of_isRoot_of_addVal_lt (isRoot_of_mem_roots hy₁) (isRoot_of_mem_roots hy₂) ?_).symm
  rw [← sub_add_sub_cancel y₂ (φ y₁) y₁]
  exact (lt_min h₂' h₁).trans_le ((addVal A).map_add _ _)

/-- **Nearby polynomials have equally many roots.** Let `U f + V f' = β` be a Bézout certificate
for `f` and its derivative over a Henselian discrete valuation ring. If every coefficient of
`g - f` has order larger than `2 v(β)`, then `g` has as many roots as `f`. -/
theorem card_roots_eq_of_addVal_lt_coeff_sub [HenselianLocalRing A] {f g U V : A[X]} {β : A}
    (hβ : U * f + V * derivative f = C β)
    (hfg : ∀ i, addVal A β + addVal A β < addVal A ((g - f).coeff i)) :
    g.roots.card = f.roots.card := by
  set b := addVal A β
  have hb : b ≠ ⊤ := by
    intro htop
    have := hfg 0
    rw [htop, top_add] at this
    exact not_top_lt this
  have hbb : b + b ≠ ⊤ := by simpa using hb
  -- Write `g = f + δ k`, where `δ = β² ϖ` has order `2 v(β) + 1`.
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible A
  set δ := β * β * ϖ
  have hδ : addVal A δ = b + b + 1 := by rw [addVal_mul, addVal_mul, addVal_uniformizer hϖ]
  have hδb : b + b < addVal A δ := hδ ▸ (ENat.lt_add_one_iff hbb).2 le_rfl
  obtain ⟨k, hk⟩ : C δ ∣ g - f := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun i ↦ ?_
    rw [← addVal_le_iff_dvd, hδ]
    exact Order.add_one_le_of_lt (hfg i)
  have hg : g = f + C δ * k := by rw [← hk]; ring
  have hf : f = g + C δ * -k := by rw [hg]; ring
  have hδeval (x : A) : b < addVal A (δ * x) := by
    rw [addVal_mul]
    exact (le_self_add.trans_lt hδb).trans_le le_self_add
  -- At the roots of `f` and of `g`, the orders of `f'` and `g'` agree and are at most `v(β)`.
  have hfroot {y : A} (hy : f.IsRoot y) : addVal A (f.derivative.eval y) ≤ b :=
    addVal_derivative_eval_le_of_lt hβ (by rw [hy.eq_zero, addVal_zero]; exact hb.lt_top)
  have hgroot {y : A} (hy : g.IsRoot y) : addVal A (f.derivative.eval y) ≤ b := by
    refine addVal_derivative_eval_le_of_lt hβ ?_
    rw [hf, eval_add, hy.eq_zero, zero_add, eval_mul, eval_C]
    exact hδeval _
  have hder {y : A} (hy : addVal A (f.derivative.eval y) ≤ b) :
      addVal A (g.derivative.eval y) = addVal A (f.derivative.eval y) := by
    rw [hg, derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C]
    exact (addVal A).map_add_eq_of_lt_left (hy.trans_lt (hδeval _))
  refine le_antisymm (card_roots_le_of_eq_add_C_mul hf fun y hy ↦ ?_)
    (card_roots_le_of_eq_add_C_mul hg fun y hy ↦
      (add_le_add (hfroot hy) (hfroot hy)).trans_lt hδb)
  rw [hder (hgroot hy)]
  exact (add_le_add (hgroot hy) (hgroot hy)).trans_lt hδb

end Polynomial
