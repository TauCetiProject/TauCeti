/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.SymmetricPower.Cons

/-!
# Unordered pairs in elementary symmetric coordinates

The elementary symmetric chart `Sym.coeffEquiv K 2` sends the pair `x ::ₛ y ::ₛ .nil` to the lower
coefficients `(x y, -(x + y))` of `(X - x) (X - y)` (`Sym.coeffEquiv_pair`), and the monic
polynomial of `s : Sym K 2` is `X² + w₁ X + w₀` in the coordinates `w` of `s`
(`Sym.eval_toMonic_two`). The derivatives of the chart in the two points are the vectors `(y, -1)`
and `(x, -1)` (`TauCeti.rootDeriv_pair_zero`, `TauCeti.rootDeriv_pair_one`); the analytic statement
is in `TauCeti.Analysis.Polynomial.SymmetricPower.Pair`.
-/

public section

open Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The derivative of the elementary symmetric coordinates of the pair `{x, y}` in `x`. -/
@[simp]
theorem rootDeriv_pair_zero (x y : R) : rootDeriv ![x, y] 0 = ![y, -1] := by
  funext k
  have h : (Finset.univ.erase 0 : Finset (Fin 2)) = {1} := by decide
  rw [rootDeriv_apply, h, Lagrange.nodal_eq, Finset.prod_singleton]
  fin_cases k <;> simp [coeff_X, coeff_C]

/-- The derivative of the elementary symmetric coordinates of the pair `{x, y}` in `y`. -/
@[simp]
theorem rootDeriv_pair_one (x y : R) : rootDeriv ![x, y] 1 = ![x, -1] := by
  funext k
  have h : (Finset.univ.erase 1 : Finset (Fin 2)) = {0} := by decide
  rw [rootDeriv_apply, h, Lagrange.nodal_eq, Finset.prod_singleton]
  fin_cases k <;> simp [coeff_X, coeff_C]

end TauCeti

namespace Sym

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- The elementary symmetric coordinates of the pair `x ::ₛ y ::ₛ .nil` are `(x y, -(x + y))`. -/
theorem coeffEquiv_pair (x y : K) :
    coeffEquiv K 2 (x ::ₛ y ::ₛ .nil) = ![x * y, -(x + y)] :=
  coeffEquiv_two_apply <| by
    simp only [coe_cons, coe_nil, Multiset.cons_zero, Multiset.insert_eq_cons]

/-- The monic polynomial of an unordered pair, in its elementary symmetric coordinates `w`, is
`X² + w₁ X + w₀`. -/
theorem eval_toMonic_two (s : Sym K 2) (x : K) :
    (toMonic s : K[X]).eval x = x ^ 2 + coeffEquiv K 2 s 1 * x + coeffEquiv K 2 s 0 := by
  rw [toMonic_eq_monicOfCoeff_coeffEquiv, TauCeti.Polynomial.eval_monicOfCoeff, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  ring

end Sym
