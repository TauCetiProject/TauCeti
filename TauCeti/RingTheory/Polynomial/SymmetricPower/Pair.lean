/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.SymmetricPower

/-!
# Unordered pairs in elementary symmetric coordinates

The elementary symmetric chart `Sym.coeffEquiv K 2` sends the pair `x ::ₛ y ::ₛ .nil` to the lower
coefficients `(x y, -(x + y))` of `(X - x) (X - y)` (`Sym.coeffEquiv_pair`), and the monic
polynomial of `s : Sym K 2` is `X² + w₁ X + w₀` in the coordinates `w` of `s`
(`Sym.eval_toMonic_two`). The derivative of the chart is in
`TauCeti.Analysis.Polynomial.SymmetricPower.Pair`.
-/

public section

open Polynomial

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
