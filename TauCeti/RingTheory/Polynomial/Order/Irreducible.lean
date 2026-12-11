/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import TauCeti.RingTheory.Polynomial.Order
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Orders of irreducible polynomials and their roots

An irreducible polynomial over a field has the order of any root in a nontrivial algebra
(Lidl and Niederreiter, *Finite Fields*, Theorem 3.3). If `e` is nonzero in the field, this
identifies the irreducible polynomials of order `e` with the irreducible divisors of `Φₑ`.
-/

public section

namespace Polynomial

variable {K : Type*} [Field K] {f : K[X]}

/-- An irreducible polynomial has the multiplicative order of any root in a nontrivial
algebra, even if the algebra is noncommutative. -/
theorem order_eq_orderOf_of_aeval_eq_zero {A : Type*} [Ring A] [Nontrivial A] [Algebra K A]
    (hf : Irreducible f) {x : A} (hx : aeval x f = 0) : f.order = orderOf x := by
  apply Nat.dvd_right_iff_eq.mp
  intro n
  rw [← dvd_X_pow_sub_one_iff_order_dvd, ← hf.dvd_iff_aeval_eq_zero hx, map_sub, map_pow,
    aeval_X, map_one, sub_eq_zero, orderOf_dvd_iff_pow_eq_one]

/-- If `e` is nonzero in the field, the irreducible polynomials of order `e` are the
irreducible divisors of the `e`-th cyclotomic polynomial. -/
theorem order_eq_iff_dvd_cyclotomic (hf : Irreducible f) {e : ℕ} [NeZero (e : K)] :
    f.order = e ↔ f ∣ cyclotomic e K := by
  have : Fact (Irreducible f) := ⟨hf⟩
  have := NeZero.of_faithfulSMul K (AdjoinRoot f) e
  have hx : aeval (AdjoinRoot.root f) f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [order_eq_orderOf_of_aeval_eq_zero hf hx, ← hf.dvd_iff_aeval_eq_zero hx, aeval_def,
    eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff,
    IsPrimitiveRoot.iff_orderOf]

end Polynomial
