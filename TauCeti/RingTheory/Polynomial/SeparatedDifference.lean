/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.RingTheory.MvPolynomial.Prime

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

The definition and the proof of the defining identity are adapted from
`POLY/Composition/SeparatedDifference.lean` in B. Braams, `lean-POLY`,
<https://github.com/bjbraams/lean-POLY>; there the coefficient map and the chain rule are proved
over a domain by cancelling `x - y`, while here they are proved over every commutative semiring.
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

private noncomputable def separatedDifferenceLinearMap : R[X] →ₗ[R] MvPolynomial (Fin 2) R :=
  Polynomial.lsum fun i ↦
    (LinearMap.mulRight R (∑ j ∈ Finset.range i,
      MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (i - 1 - j))).comp (Algebra.linearMap R _)

/-- The separated difference is additive. -/
@[simp]
theorem separatedDifference_add (f g : R[X]) :
    separatedDifference (f + g) = separatedDifference f + separatedDifference g :=
  map_add separatedDifferenceLinearMap f g

/-- The separated difference of a constant is `0`. -/
@[simp]
theorem separatedDifference_C (a : R) : separatedDifference (C a) = 0 := by
  rw [← monomial_zero_left, separatedDifference_monomial, Finset.range_zero, Finset.sum_empty,
    mul_zero]

/-- The separated difference of zero is `0`. -/
@[simp]
theorem separatedDifference_zero : separatedDifference (0 : R[X]) = 0 :=
  map_zero separatedDifferenceLinearMap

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

/-- The separated difference commutes with multiplication by constants. -/
@[simp]
theorem separatedDifference_C_mul (a : R) (f : R[X]) :
    separatedDifference (C a * f) = MvPolynomial.C a * separatedDifference f := by
  rw [← smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul]
  exact map_smul separatedDifferenceLinearMap a f

/-- Multiplication by `X`: `sd(f X) = sd(f) · y + f(x)`. -/
theorem separatedDifference_mul_X (f : R[X]) :
    separatedDifference (f * X) =
      separatedDifference f * MvPolynomial.X 1 + f.eval₂ MvPolynomial.C (MvPolynomial.X 0) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, separatedDifference_add, separatedDifference_add, hp, hq, eval₂_add]
    ring
  | monomial n a =>
    simp only [monomial_mul_X, separatedDifference_monomial, eval₂_monomial,
      Nat.add_sub_cancel, TauCeti.geom_sum₂_succ_mul_right, mul_add, mul_assoc]

/-- The **Leibniz rule** for separated differences: `sd(p q) = sd(p) · q(y) + p(x) · sd(q)`. -/
theorem separatedDifference_leibniz (p q : R[X]) :
    separatedDifference (p * q) =
      separatedDifference p * q.eval₂ MvPolynomial.C (MvPolynomial.X 1) +
        p.eval₂ MvPolynomial.C (MvPolynomial.X 0) * separatedDifference q := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [mul_comm, separatedDifference_C_mul, separatedDifference_C, eval₂_C]
    ring
  | add q r hq hr =>
    rw [mul_add, separatedDifference_add, separatedDifference_add, hq, hr, eval₂_add]
    ring
  | monomial n a h =>
    rw [show p * (C a * X ^ (n + 1)) = p * (C a * X ^ n) * X by ring,
      show C a * X ^ (n + 1) = C a * X ^ n * X by ring, separatedDifference_mul_X,
      separatedDifference_mul_X, h]
    simp only [eval₂_mul, eval₂_X]
    ring

/-- The separated difference commutes with every ring homomorphism of the coefficients. -/
theorem map_separatedDifference (f : R[X]) (φ : R →+* S) :
    (separatedDifference f).map φ = separatedDifference (f.map φ) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [separatedDifference_add, map_add, hp, hq, Polynomial.map_add,
      separatedDifference_add]
  | monomial n a => simp [map_sum]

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
    separatedDifference (-f) = -separatedDifference f :=
  map_neg separatedDifferenceLinearMap f

/-- The separated difference commutes with subtraction. -/
@[simp]
theorem separatedDifference_sub (f g : R[X]) :
    separatedDifference (f - g) = separatedDifference f - separatedDifference g :=
  map_sub separatedDifferenceLinearMap f g

/-- The separated difference of an integer is `0`. -/
@[simp]
theorem separatedDifference_intCast (n : ℤ) : separatedDifference (↑n : R[X]) = 0 := by
  simpa only [map_intCast] using separatedDifference_C (n : R)

/-- The defining identity of the separated difference: `sd(f) · (x - y) = f(x) - f(y)`. -/
theorem separatedDifference_mul (f : R[X]) :
    separatedDifference f * (MvPolynomial.X 0 - MvPolynomial.X 1) =
      f.eval₂ MvPolynomial.C (MvPolynomial.X 0) - f.eval₂ MvPolynomial.C (MvPolynomial.X 1) := by
  simp only [separatedDifference_def, eval₂_eq_sum, Polynomial.sum_def]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, (Commute.all (MvPolynomial.X 0) (MvPolynomial.X 1)).geom_sum₂_mul, mul_sub]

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
