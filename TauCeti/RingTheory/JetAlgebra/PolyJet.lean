/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.OfFn

/-!
# Jets of polynomials

Let `f` be a polynomial in variables `xᵢ`, `i : σ`, over a commutative semiring `R`, and let
`m : ℕ`. Substituting for each `xᵢ` the generic jet `∑_{j ≤ m} xᵢ⁽ʲ⁾ uʲ`, where the `xᵢ⁽ʲ⁾` are new
variables, gives a polynomial in `u`. Its coefficient of `uᵏ` is `MvPolynomial.polyJet f m k`, a
polynomial in the variables `xᵢ⁽ʲ⁾ = X (i, j)`, `(i, j) : σ × Fin (m + 1)`. For instance, for
`f = x * y` and `1 ≤ m` the coefficient of `u` is `x⁽⁰⁾ y⁽¹⁾ + x⁽¹⁾ y⁽⁰⁾`.

For `k ≤ m` this is the `k`-th jet `f⁽ᵏ⁾` of `f`, written in the coordinates `xᵢ⁽ʲ⁾` of the jet
space of an affine space: for commutative rings, `TauCeti.JetAlgebra.mvPolynomialEquiv` identifies
the jet algebra of `MvPolynomial σ R` with `MvPolynomial (σ × Fin (m + 1)) R`, and `f⁽ᵏ⁾` with
`f.polyJet m k`. So these polynomials are the equations of the jet spaces of the affine schemes
defined by polynomial equations. For `k > m`, the polynomial `f.polyJet m k` need not vanish, but it
has no meaning for jets of order `m`.

## Main definitions

* `MvPolynomial.genericJet m`: the substitution `f ↦ f(∑_{j ≤ m} xᵢ⁽ʲ⁾ uʲ)`.
* `MvPolynomial.polyJet f m k`: the coefficient of `uᵏ` in `f(∑_{j ≤ m} xᵢ⁽ʲ⁾ uʲ)`.

## Main results

* `MvPolynomial.polyJet_X`, `MvPolynomial.polyJet_C`, `MvPolynomial.polyJet_add`,
  `MvPolynomial.polyJet_mul`: these compute the jets of every polynomial; the last one is the
  higher Leibniz rule.
* `MvPolynomial.polyJet_zero_right`: `f⁽⁰⁾` is `f` in the variables `xᵢ⁽⁰⁾`.
* `MvPolynomial.rename_castLE_polyJet`: for `k ≤ m`, the jet `f⁽ᵏ⁾` is independent of the order `m`.

## References

* P. Vojta, *Jets via Hasse–Schmidt derivations*, in *Diophantine geometry*, CRM Series 4,
  Ed. Norm., Pisa (2007), 335–361, Section 5.
-/

public section

noncomputable section

namespace MvPolynomial

variable {R σ : Type*} [CommSemiring R]

/-- The **generic jet of order `m`** of affine space: the substitution `f ↦ f(∑_{j ≤ m} xᵢ⁽ʲ⁾ uʲ)`,
where `xᵢ⁽ʲ⁾` is the variable `X (i, j)`. -/
def genericJet (m : ℕ) :
    MvPolynomial σ R →ₐ[R] Polynomial (MvPolynomial (σ × Fin (m + 1)) R) :=
  aeval fun i ↦ ∑ j : Fin (m + 1), Polynomial.monomial (j : ℕ) (X (i, j))

@[simp]
theorem genericJet_X (m : ℕ) (i : σ) : genericJet m (X i : MvPolynomial σ R) =
    ∑ j : Fin (m + 1), Polynomial.monomial (j : ℕ) (X (i, j)) :=
  aeval_X _ i

/-- The **jet `f⁽ᵏ⁾` of a polynomial** `f`: the coefficient of `uᵏ` in `f(∑_{j ≤ m} xᵢ⁽ʲ⁾ uʲ)`,
where `xᵢ⁽ʲ⁾` is the variable `X (i, j)`. It is the `k`-th jet of `f` in jets of order `m` only for
`k ≤ m`. -/
def polyJet (f : MvPolynomial σ R) (m k : ℕ) : MvPolynomial (σ × Fin (m + 1)) R :=
  (genericJet m f).coeff k

@[simp]
theorem coeff_genericJet (f : MvPolynomial σ R) (m k : ℕ) :
    (genericJet m f).coeff k = f.polyJet m k := (rfl)

variable (m k : ℕ)

/-- The jet of a variable: `xᵢ⁽ᵏ⁾` is the variable `X (i, k)` for `k ≤ m`, and `0` for `k > m`. -/
theorem polyJet_X (i : σ) : (X i : MvPolynomial σ R).polyJet m k =
    if h : k < m + 1 then X (i, ⟨k, h⟩) else 0 := by
  classical
  rw [← coeff_genericJet, genericJet_X, ← Polynomial.ofFn_eq_sum_monomial fun j ↦ X (i, j)]
  split_ifs with h
  · exact Polynomial.ofFn_coeff_eq_val_of_lt _ h
  · exact Polynomial.ofFn_coeff_eq_zero_of_ge _ (not_lt.1 h)

@[simp]
theorem polyJet_X_val {m : ℕ} (i : σ) (k : Fin (m + 1)) :
    (X i : MvPolynomial σ R).polyJet m k = X (i, k) := by
  rw [polyJet_X, dite_eq_left k.isLt]

@[simp]
theorem polyJet_C (r : R) : (C r : MvPolynomial σ R).polyJet m k = if k = 0 then C r else 0 := by
  rw [← coeff_genericJet, ← algebraMap_eq, AlgHom.commutes,
    IsScalarTower.algebraMap_apply R (MvPolynomial (σ × Fin (m + 1)) R),
    Polynomial.algebraMap_apply, Polynomial.coeff_C, Algebra.algebraMap_self, RingHom.id_apply,
    algebraMap_eq]

@[simp]
theorem polyJet_zero : (0 : MvPolynomial σ R).polyJet m k = 0 := by
  simp only [← coeff_genericJet, map_zero, Polynomial.coeff_zero]

@[simp]
theorem polyJet_one : (1 : MvPolynomial σ R).polyJet m k = if k = 0 then 1 else 0 := by
  simpa using polyJet_C m k (1 : R) (σ := σ)

@[simp]
theorem polyJet_add (f g : MvPolynomial σ R) :
    (f + g).polyJet m k = f.polyJet m k + g.polyJet m k := by
  simp only [← coeff_genericJet, map_add, Polynomial.coeff_add]

@[simp]
theorem polyJet_smul (r : R) (f : MvPolynomial σ R) :
    (r • f).polyJet m k = r • f.polyJet m k := by
  simp only [← coeff_genericJet, map_smul, AddMonoidAlgebra.coeff_smul_apply]

/-- The **higher Leibniz rule** for jets of polynomials. -/
theorem polyJet_mul (f g : MvPolynomial σ R) : (f * g).polyJet m k =
    ∑ p ∈ Finset.antidiagonal k, f.polyJet m p.1 * g.polyJet m p.2 := by
  simp only [← coeff_genericJet, map_mul, Polynomial.coeff_mul]

/-- The jet of order zero of `f` is `f` itself, in the variables `xᵢ⁽⁰⁾`. -/
@[simp]
theorem polyJet_zero_right (f : MvPolynomial σ R) :
    f.polyJet m 0 = rename (fun i ↦ (i, (0 : Fin (m + 1)))) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [polyJet_mul, hf, polyJet_X]

variable {m k}

/-- For `k ≤ m ≤ m'`, the jets `f⁽ᵏ⁾` computed in orders `m` and `m'` correspond under the inclusion
of the variables of order at most `m`. -/
theorem rename_castLE_polyJet {m' : ℕ} (h : m ≤ m') (hk : k ≤ m) (f : MvPolynomial σ R) :
    rename (Prod.map id (Fin.castLE (Nat.succ_le_succ h))) (f.polyJet m k) = f.polyJet m' k := by
  induction f using MvPolynomial.induction_on generalizing k with
  | C r => simp only [polyJet_C, apply_ite (rename _), rename_C, map_zero]
  | add f g hf hg => simp [hf hk, hg hk]
  | mul_X f i hf =>
    simp only [polyJet_mul, map_sum, map_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    have h₂ : p.2 < m + 1 := by omega
    have h₂' : p.2 < m' + 1 := by omega
    rw [hf (by omega), polyJet_X, polyJet_X, dite_eq_left h₂, dite_eq_left h₂', rename_X]
    rfl

end MvPolynomial
