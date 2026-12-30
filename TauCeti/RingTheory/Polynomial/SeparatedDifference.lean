/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import TauCeti.RingTheory.MvPolynomial.DividedDifference
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.Eval.Coeff
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Algebra.Polynomial.Coeff.ToMvPolynomial
import TauCeti.Data.Fin.VecNotation

/-!
# The separated difference `(f(x) - f(y)) / (x - y)`

For a polynomial `f = ∑ᵢ aᵢ Xⁱ` over a commutative semiring `R`, the **separated difference** is
the bivariate polynomial `(f(x) - f(y)) / (x - y) = ∑ᵢ aᵢ (xⁱ⁻¹ + xⁱ⁻² y + ⋯ + yⁱ⁻¹)` in
`R[x, y] = MvPolynomial (Fin 2) R`, with `x = X 0` and `y = X 1`. It is defined by this formula,
so no division and no domain hypothesis is needed. It is additive, satisfies a Leibniz rule, and
obeys a chain rule for composition. Over a commutative ring, `x - y` is a regular element of
`R[x, y]`, and the separated difference is characterised by `sd(f) · (x - y) = f(x) - f(y)`.

## Main definitions

* `Polynomial.separatedDifference`: the separated difference `(f(x) - f(y)) / (x - y)`.

## Main results

* `Polynomial.separatedDifference_monomial`, `Polynomial.separatedDifference_C`,
  `Polynomial.separatedDifference_X`, `Polynomial.separatedDifference_add`,
  `Polynomial.separatedDifference_C_mul`: values on monomials, constants and `X`, and linearity.
* `Polynomial.separatedDifference_mul_X` and `Polynomial.separatedDifference_leibniz`: the
  Leibniz rule `sd(p q) = sd(p) · q(y) + p(x) · sd(q)`, and its case `q = X`.
* `Polynomial.map_separatedDifference`: the separated difference commutes with coefficient maps.
* `Polynomial.separatedDifference_comp`: the chain rule
  `sd(g ∘ h) = sd(g)(h(x), h(y)) · sd(h)`.
* `Polynomial.separatedDifference_mul`: over a commutative ring, `sd(f) · (x - y) = f(x) - f(y)`.
* `Polynomial.separatedDifference_eq_iff`: over a commutative ring, `sd(f)` is the only `P` with
  `P · (x - y) = f(x) - f(y)`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.5, p. 52.

The definition is adapted from
`POLY/Composition/SeparatedDifference.lean` in B. Braams, `lean-POLY`,
<https://github.com/bjbraams/lean-POLY>; there the coefficient map and the chain rule are proved
over a domain by cancelling `x - y`, while here they are proved over every commutative semiring.
The defining identity and Leibniz rule specialize `MvPolynomial.firstDividedDifference`.
The chain rule follows from the Leibniz rule.
-/

public section

namespace Polynomial

section CommSemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The **separated difference** `(f(x) - f(y)) / (x - y)` of `f = ∑ᵢ aᵢ Xⁱ`, defined as
`∑ᵢ aᵢ ∑_{j < i} xʲ yⁱ⁻¹⁻ʲ` in `MvPolynomial (Fin 2) R`, with `x = X 0` and `y = X 1`. -/
noncomputable def separatedDifference (f : R[X]) : MvPolynomial (Fin 2) R :=
  f.sum fun i a ↦ MvPolynomial.C a *
    ∑ j ∈ Finset.range i, MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (i - 1 - j)

/-- The defining formula of the separated difference. -/
theorem separatedDifference_def (f : R[X]) :
    separatedDifference f = f.sum fun i a ↦ MvPolynomial.C a *
      ∑ j ∈ Finset.range i, MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (i - 1 - j) := by
  rw [separatedDifference]

/-- The separated difference of the monomial `a Xⁿ` is `a ∑_{j < n} xʲ yⁿ⁻¹⁻ʲ`. -/
@[simp]
theorem separatedDifference_monomial (n : ℕ) (a : R) :
    separatedDifference (monomial n a) = MvPolynomial.C a *
      ∑ j ∈ Finset.range n, MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (n - 1 - j) := by
  rw [separatedDifference_def, sum_monomial_index _ _ (by rw [map_zero, zero_mul])]

/-- Viewing `f` as a polynomial in the first variable, its first divided difference
specializes to the separated difference at `(u, u′, v) = (y, x, 0)`. -/
theorem separatedDifference_eq_aeval_firstDividedDifference (f : R[X]) :
    separatedDifference f =
      MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 0, 0]
        (MvPolynomial.firstDividedDifference (f.toMvPolynomial 0)) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [separatedDifference_def, sum_add_index p q _ (by simp) (by simp [add_mul])]
    rw [← separatedDifference_def, ← separatedDifference_def, hp, hq, map_add, map_add, map_add]
  | monomial n a =>
    rw [separatedDifference_monomial, ← C_mul_X_pow_eq_monomial]
    simp [map_sum]

/-- The separated difference is additive. -/
@[simp]
theorem separatedDifference_add (f g : R[X]) :
    separatedDifference (f + g) = separatedDifference f + separatedDifference g := by
  simp only [separatedDifference_eq_aeval_firstDividedDifference, map_add]

/-- The separated difference of a constant is `0`. -/
@[simp]
theorem separatedDifference_C (a : R) : separatedDifference (C a) = 0 := by
  rw [← monomial_zero_left, separatedDifference_monomial, Finset.range_zero, Finset.sum_empty,
    mul_zero]

/-- The separated difference of zero is `0`. -/
@[simp]
theorem separatedDifference_zero : separatedDifference (0 : R[X]) = 0 := by
  simp only [separatedDifference_eq_aeval_firstDividedDifference, map_zero]

/-- The separated difference of one is `0`. -/
@[simp]
theorem separatedDifference_one : separatedDifference (1 : R[X]) = 0 := by
  simpa only [map_one] using separatedDifference_C (1 : R)

/-- The separated difference of a natural number is `0`. -/
@[simp]
theorem separatedDifference_natCast (n : ℕ) : separatedDifference (↑n : R[X]) = 0 := by
  simpa only [map_natCast] using separatedDifference_C (n : R)

/-- The separated difference of a numeral is `0`. -/
@[simp]
theorem separatedDifference_ofNat (n : ℕ) [n.AtLeastTwo] :
    separatedDifference (ofNat(n) : R[X]) = 0 := by
  simpa only [C_ofNat] using separatedDifference_C (ofNat(n) : R)

/-- The separated difference of `X` is `1`. -/
@[simp]
theorem separatedDifference_X : separatedDifference (X : R[X]) = 1 := by
  simp [← monomial_one_one_eq_X]

/-- The separated difference of `Xⁿ` is the two-variable geometric sum. -/
@[simp]
theorem separatedDifference_X_pow (n : ℕ) :
    separatedDifference (X ^ n : R[X]) =
      ∑ j ∈ Finset.range n, MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (n - 1 - j) := by
  simpa [← C_mul_X_pow_eq_monomial] using separatedDifference_monomial n (1 : R)

/-- The coefficient of `xⁱ yʲ` in the separated difference is the coefficient of `Xⁱ⁺ʲ⁺¹` in `f`. -/
@[simp]
theorem coeff_separatedDifference (f : R[X]) (m : Fin 2 →₀ ℕ) :
    (separatedDifference f).coeff m = f.coeff (m 0 + m 1 + 1) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [separatedDifference_monomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum,
      coeff_monomial, Finsupp.single_apply]
    have h (j : ℕ) :
        (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (n - 1 - j) :
          MvPolynomial (Fin 2) R).coeff m =
          if j = m 0 then (if n - 1 - m 0 = m 1 then 1 else 0) else 0 := by
      by_cases hj : j = m 0 <;>
        simpa [Fin.prod_univ_two, Fin.forall_fin_two, hj] using
          MvPolynomial.coeff_prod_univ_X_pow (A := R) ![j, n - 1 - j] m
    simp only [h, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs <;> first | omega | simp

/-- The separated difference commutes with any zero-preserving action on coefficients. -/
@[simp]
theorem separatedDifference_smul {T : Type*} [SMulZeroClass T R] (a : T) (f : R[X]) :
    separatedDifference (a • f) = a • separatedDifference f := by
  ext m
  simp only [AddMonoidAlgebra.coeff_smul_apply, coeff_separatedDifference]

/-- The separated difference commutes with finite sums. -/
@[simp]
theorem separatedDifference_sum {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    separatedDifference (∑ i ∈ s, f i) = ∑ i ∈ s, separatedDifference (f i) := by
  simp only [separatedDifference_eq_aeval_firstDividedDifference, map_sum]

/-- The separated difference commutes with multiplication by constants. -/
@[simp]
theorem separatedDifference_C_mul (a : R) (f : R[X]) :
    separatedDifference (C a * f) = MvPolynomial.C a * separatedDifference f := by
  rw [← smul_eq_C_mul, separatedDifference_smul, MvPolynomial.smul_eq_C_mul]

/-- The **Leibniz rule** for separated differences: `sd(p q) = sd(p) · q(y) + p(x) · sd(q)`. -/
theorem separatedDifference_leibniz (p q : R[X]) :
    separatedDifference (p * q) =
      separatedDifference p * q.eval₂ MvPolynomial.C (MvPolynomial.X 1) +
        p.eval₂ MvPolynomial.C (MvPolynomial.X 0) * separatedDifference q := by
  rw [mul_comm p q]
  simp only [separatedDifference_eq_aeval_firstDividedDifference, map_mul,
    MvPolynomial.firstDividedDifference_mul, map_add, MvPolynomial.rename_toMvPolynomial,
    MvPolynomial.aeval_toMvPolynomial, Matrix.cons_val_zero, Matrix.cons_val_one,
    aeval_X_eq_toMvPolynomial, eval₂_C_X_eq_toMvPolynomial]
  ring

/-- Multiplication by `X`: `sd(f X) = sd(f) · y + f(x)`. -/
theorem separatedDifference_mul_X (f : R[X]) :
    separatedDifference (f * X) =
      separatedDifference f * MvPolynomial.X 1 + f.eval₂ MvPolynomial.C (MvPolynomial.X 0) := by
  rw [separatedDifference_leibniz, eval₂_X, separatedDifference_X, mul_one]

/-- The separated difference commutes with every ring homomorphism of the coefficients. -/
@[simp]
theorem map_separatedDifference (f : R[X]) (φ : R →+* S) :
    (separatedDifference f).map φ = separatedDifference (f.map φ) := by
  have h : (f.map φ).toMvPolynomial (0 : Fin 2) =
      MvPolynomial.map φ (f.toMvPolynomial 0) := by
    simp only [← eval₂_C_X_eq_toMvPolynomial, eval₂_map, hom_eval₂,
      MvPolynomial.map_X, MvPolynomial.map_comp_C]
  rw [separatedDifference_eq_aeval_firstDividedDifference,
    separatedDifference_eq_aeval_firstDividedDifference, h, MvPolynomial.firstDividedDifference_map,
    MvPolynomial.map_aeval_eq_aeval_map_map]
  congr 2
  simpa only [Function.comp_def, MvPolynomial.map_X, map_zero] using
    Matrix.comp_vec3 (MvPolynomial.map φ) (MvPolynomial.X (1 : Fin 2)) (MvPolynomial.X 0) 0

/-- The **chain rule** for separated differences: with `u = h(x)` and `v = h(y)`,
`sd(g ∘ h) = sd(g)(u, v) · sd(h)`. -/
theorem separatedDifference_comp (g h : R[X]) :
    separatedDifference (g.comp h) =
      MvPolynomial.aeval (fun i ↦ h.eval₂ MvPolynomial.C (MvPolynomial.X i))
        (separatedDifference g) * separatedDifference h := by
  set ψ := MvPolynomial.aeval (R := R) fun i ↦ h.eval₂ MvPolynomial.C (MvPolynomial.X i)
  -- The case of a power `g = Xⁿ`, by the Leibniz rule.
  have hpow (n : ℕ) :
      separatedDifference (h ^ n) = ψ (separatedDifference (X ^ n)) * separatedDifference h := by
    induction n with
    | zero => rw [pow_zero, pow_zero, ← C_1, separatedDifference_C, map_zero, zero_mul]
    | succ n ih =>
      rw [pow_succ, pow_succ, separatedDifference_leibniz, ih, separatedDifference_mul_X]
      simp only [map_add, map_pow, eval₂_pow, eval₂_X, MvPolynomial.aeval_X, map_mul, ψ]
      ring
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, separatedDifference_add, separatedDifference_add, hp, hq,
      map_add, add_mul]
  | monomial n a =>
    rw [monomial_comp, ← C_mul_X_pow_eq_monomial]
    simp only [separatedDifference_C_mul, hpow, map_mul, ψ, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, mul_assoc]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- The separated difference commutes with negation. -/
@[simp]
theorem separatedDifference_neg (f : R[X]) :
    separatedDifference (-f) = -separatedDifference f := by
  simp only [separatedDifference_eq_aeval_firstDividedDifference, map_neg]

/-- The separated difference commutes with subtraction. -/
@[simp]
theorem separatedDifference_sub (f g : R[X]) :
    separatedDifference (f - g) = separatedDifference f - separatedDifference g := by
  simp only [separatedDifference_eq_aeval_firstDividedDifference, map_sub]

/-- The separated difference of an integer is `0`. -/
@[simp]
theorem separatedDifference_intCast (n : ℤ) : separatedDifference (↑n : R[X]) = 0 := by
  simpa only [map_intCast] using separatedDifference_C (n : R)

/-- The defining identity of the separated difference: `sd(f) · (x - y) = f(x) - f(y)`. -/
theorem separatedDifference_mul (f : R[X]) :
    separatedDifference f * (MvPolynomial.X 0 - MvPolynomial.X 1) =
      f.eval₂ MvPolynomial.C (MvPolynomial.X 0) - f.eval₂ MvPolynomial.C (MvPolynomial.X 1) := by
  rw [separatedDifference_eq_aeval_firstDividedDifference, mul_comm]
  have h := MvPolynomial.sub_mul_eval₂_firstDividedDifference (f.toMvPolynomial 0)
    MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) (MvPolynomial.X 0) 0
  rw [← MvPolynomial.algebraMap_eq, ← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def,
    ← MvPolynomial.aeval_def] at h
  simpa only [MvPolynomial.aeval_toMvPolynomial, Matrix.cons_val_zero,
    aeval_X_eq_toMvPolynomial, eval₂_C_X_eq_toMvPolynomial] using h

/-- The separated difference is the unique `P` with `P · (x - y) = f(x) - f(y)`, over every
commutative ring. -/
theorem separatedDifference_eq_iff {f : R[X]} {P : MvPolynomial (Fin 2) R} :
    separatedDifference f = P ↔ P * (MvPolynomial.X 0 - MvPolynomial.X 1) =
      f.eval₂ MvPolynomial.C (MvPolynomial.X 0) - f.eval₂ MvPolynomial.C (MvPolynomial.X 1) := by
  refine ⟨fun h ↦ h ▸ separatedDifference_mul f, fun h ↦ ?_⟩
  exact (TauCeti.isRegular_X_sub_X (R := R) (by decide : (0 : Fin 2) ≠ 1)).right
    ((separatedDifference_mul f).trans h.symm)

end CommRing

end Polynomial
