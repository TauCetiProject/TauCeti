/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.Basis.Prod
public import TauCeti.RingTheory.Polynomial.Pinch

/-!
# Coordinates on the pinch along a monic quadratic

Let `q` be a monic quadratic over a commutative ring `R`, and let `A_q = R + q R[X]` be the pinch
of `R[X]` along `q`. Every element of `A_q` can be written uniquely as

`f = P(q) + X q Q(q)`

with `P, Q : R[X]`. This file packages these coordinates as an `R`-linear equivalence

`Polynomial.pinchCoordinates hq : (R[X] × R[X]) ≃ₗ[R] A_q`,

and transports the product of the monomial bases through it, which gives the `R`-basis
`Polynomial.pinchBasis hq` of `A_q`, indexed by `ℕ ⊕ ℕ`, with vectors `q ^ n` and `X q ^ (n + 1)`.
These have degrees `2 n` and `2 n + 3`, so no basis vector has degree one.

The coordinates are linear over the parameter ring `R[q]`: multiplying both coordinates by `H`
multiplies the element by `H(q)` (`Polynomial.pinchCoordinates_mul_mul`). They are not
multiplicative for the componentwise product on `R[X] × R[X]`: for `q = X ^ 2` the pair `(0, 1)`
is its own square, while `(X q) ^ 2 = X ^ 6` has coordinates `(X ^ 3, 0)`. In general the square
of `X q` is governed by the cubic relation `(X q) ^ 2 = q ^ 3 - b q ^ 2 - a q (X q)` for
`q = X ^ 2 + a X + b`, the relation `TauCeti.pinchRelation` of the plane cubic presentation.

No separability, irreducibility or characteristic assumption is made: `q = X ^ 2`, which gives
the cusp `R[X ^ 2, X ^ 3]`, and inseparable quadratics in characteristic two are included. The
coordinates are the quadratic normal form `P(q) + X Q'(q)` of
`TauCeti.RingTheory.Polynomial.QuadraticNormalForm`, restricted to the pinch, where the second
coordinate `Q'` becomes divisible by `X`.

## Main definitions

* `Polynomial.pinchCoordinates hq`: the `R`-linear equivalence `(P, Q) ↦ P(q) + X q Q(q)` from
  `R[X] × R[X]` onto the pinch along a monic quadratic `q`.
* `Polynomial.pinchBasis hq`: the `R`-basis of the pinch with vectors `q ^ n` and
  `X q ^ (n + 1)`.

## Main results

* `Polynomial.coe_pinchCoordinates`: the formula `P(q) + X q Q(q)` for the coordinates.
* `Polynomial.pinchCoordinates_symm_eq_iff`: the coordinates of `f` are `(P, Q)` exactly when
  `f = P(q) + X q Q(q)`.
* `Polynomial.pinchCoordinates_mul_mul`: the coordinates are linear over `R[q]`.
* `Polynomial.coe_pinchBasis_inl`, `Polynomial.coe_pinchBasis_inr`: the basis vectors.
* `Polynomial.pinchBasis_repr_inl`, `Polynomial.pinchBasis_repr_inr`: the basis coordinates are
  the coefficients of the two coordinate polynomials.
* `Polynomial.natDegree_coe_pinchBasis_ne_one`: no basis vector has degree one.

## References

* S. Schröer, *There is no Enriques surface over the integers*, arXiv:2004.07025v3, §3
  (the conductor squares before Proposition 3.2).
-/

public section

noncomputable section

namespace Polynomial

variable {R : Type*} [CommRing R] {q : R[X]}

/-- The `R`-linear map `(P, Q) ↦ P(q) + X q Q(q)` into the pinch along `q`, before it is known
to be bijective. -/
private def pinchCoordinatesAux (q : R[X]) : (R[X] × R[X]) →ₗ[R] pinch q :=
  (aeval (⟨q, self_mem_pinch⟩ : pinch q)).toLinearMap.coprod
    (LinearMap.mulLeft R (⟨X * q, mul_mem_pinch' X⟩ : pinch q) ∘ₗ
      (aeval (⟨q, self_mem_pinch⟩ : pinch q)).toLinearMap)

private theorem coe_pinchCoordinatesAux (PQ : R[X] × R[X]) :
    (pinchCoordinatesAux q PQ : R[X]) = PQ.1.comp q + X * q * PQ.2.comp q := by
  simp [pinchCoordinatesAux, comp_eq_aeval, aeval_subalgebra_coe]

private theorem pinchCoordinatesAux_bijective (hq : q.IsMonicOfDegree 2) :
    Function.Bijective (pinchCoordinatesAux q) := by
  refine ⟨fun ⟨P, Q⟩ ⟨P', Q'⟩ h ↦ ?_, fun f ↦ ?_⟩
  · -- `X q Q(q) = X (X Q)(q)`, so this is the quadratic normal form of the pair `(P, X Q)`.
    have h' := comp_add_X_mul_comp_injective hq (a₁ := (P, X * Q)) (a₂ := (P', X * Q'))
      (by simpa [coe_pinchCoordinatesAux, mul_assoc] using congrArg Subtype.val h)
    simp only [Prod.mk.injEq] at h' ⊢
    exact ⟨h'.1, isRegular_X.left h'.2⟩
  · -- Write `f = c + q h` and `h = P(q) + X Q(q)`; then `f = (c + X P)(q) + X q Q(q)`.
    obtain ⟨c, h, hf⟩ := mem_pinch_iff.mp f.property
    obtain ⟨P, Q, rfl⟩ := exists_comp_add_X_mul_comp_eq hq h
    refine ⟨(C c + X * P, Q), Subtype.ext ?_⟩
    rw [coe_pinchCoordinatesAux, hf]
    simp only [add_comp, C_comp, mul_comp, X_comp]
    ring

/-- The coordinates of a polynomial in the monomial basis are its coefficients. -/
private theorem basisMonomials_repr_apply (p : R[X]) (n : ℕ) :
    (basisMonomials R).repr p n = p.coeff n :=
  (basisMonomials R).repr_apply_eq (fun p ↦ p.coeff) (fun _ _ ↦ by ext; simp)
    (fun _ _ ↦ by ext; simp) (fun _ ↦ by ext; simp [coeff_monomial, Finsupp.single_apply]) p n

/-- **Coordinates on the pinch along a monic quadratic.** For `q` monic of degree two, the
`R`-linear equivalence `(P, Q) ↦ P(q) + X q Q(q)` from `R[X] × R[X]` onto the pinch
`R + q R[X]`. -/
def pinchCoordinates (hq : q.IsMonicOfDegree 2) : (R[X] × R[X]) ≃ₗ[R] pinch q :=
  LinearEquiv.ofBijective (pinchCoordinatesAux q) (pinchCoordinatesAux_bijective hq)

variable (hq : q.IsMonicOfDegree 2)

/-- The element of the pinch with coordinates `(P, Q)` is `P(q) + X q Q(q)`. -/
@[simp]
theorem coe_pinchCoordinates (P Q : R[X]) :
    (pinchCoordinates hq (P, Q) : R[X]) = P.comp q + X * q * Q.comp q :=
  coe_pinchCoordinatesAux (P, Q)

/-- **Characterization of the coordinates.** The coordinates of `f` in the pinch are `(P, Q)`
exactly when `f = P(q) + X q Q(q)`. -/
theorem pinchCoordinates_symm_eq_iff {f : pinch q} {P Q : R[X]} :
    (pinchCoordinates hq).symm f = (P, Q) ↔ (f : R[X]) = P.comp q + X * q * Q.comp q := by
  rw [LinearEquiv.symm_apply_eq, ← coe_pinchCoordinates hq, Subtype.ext_iff]

/-- Every element of the pinch is `P(q) + X q Q(q)`, for its coordinates `(P, Q)`. -/
theorem coe_eq_pinchCoordinates_symm (f : pinch q) :
    (f : R[X]) = ((pinchCoordinates hq).symm f).1.comp q +
      X * q * ((pinchCoordinates hq).symm f).2.comp q :=
  (pinchCoordinates_symm_eq_iff hq).mp rfl

/-- The element of the pinch with coordinates `(P, 0)` is the evaluation of `P` at `q`. -/
theorem pinchCoordinates_mk_zero (P : R[X]) :
    pinchCoordinates hq (P, 0) = aeval (⟨q, self_mem_pinch⟩ : pinch q) P := by
  ext1
  simp [comp_eq_aeval, aeval_subalgebra_coe]

/-- The element of the pinch with coordinates `(0, 1)` is `X q`. -/
@[simp]
theorem pinchCoordinates_zero_one :
    pinchCoordinates hq (0, 1) = ⟨X * q, mul_mem_pinch' X⟩ := by
  ext1
  simp

/-- **The coordinates are linear over `R[q]`.** Multiplying both coordinates by `H` multiplies
the element of the pinch by `H(q)`. -/
theorem pinchCoordinates_mul_mul (H P Q : R[X]) :
    pinchCoordinates hq (H * P, H * Q) =
      aeval (⟨q, self_mem_pinch⟩ : pinch q) H * pinchCoordinates hq (P, Q) := by
  ext1
  simp only [coe_pinchCoordinates, Subalgebra.coe_mul, aeval_subalgebra_coe, comp_eq_aeval,
    map_mul]
  ring

/-- **The monomial basis of the pinch along a monic quadratic.** For `q` monic of degree two,
the `R`-basis of the pinch `R + q R[X]` indexed by `ℕ ⊕ ℕ`, with vectors `q ^ n`
(`Polynomial.coe_pinchBasis_inl`) and `X q ^ (n + 1)` (`Polynomial.coe_pinchBasis_inr`). It is
the image of the product of the monomial bases under `Polynomial.pinchCoordinates hq`. -/
def pinchBasis : Module.Basis (ℕ ⊕ ℕ) R (pinch q) :=
  ((basisMonomials R).prod (basisMonomials R)).map (pinchCoordinates hq)

/-- The basis vector of the pinch of index `Sum.inl n` is `q ^ n`. -/
@[simp]
theorem coe_pinchBasis_inl (n : ℕ) : (pinchBasis hq (.inl n) : R[X]) = q ^ n := by
  simp [pinchBasis, ← C_mul_X_pow_eq_monomial]

/-- The basis vector of the pinch of index `Sum.inr n` is `X q ^ (n + 1)`. -/
@[simp]
theorem coe_pinchBasis_inr (n : ℕ) : (pinchBasis hq (.inr n) : R[X]) = X * q ^ (n + 1) := by
  simp [pinchBasis, ← C_mul_X_pow_eq_monomial]
  ring

/-- The coordinate of index `Sum.inl n` of `f` in the basis of the pinch is the `n`-th coefficient
of the first coordinate polynomial of `f`. -/
@[simp]
theorem pinchBasis_repr_inl (f : pinch q) (n : ℕ) :
    (pinchBasis hq).repr f (.inl n) = ((pinchCoordinates hq).symm f).1.coeff n := by
  simp [pinchBasis, basisMonomials_repr_apply]

/-- The coordinate of index `Sum.inr n` of `f` in the basis of the pinch is the `n`-th coefficient
of the second coordinate polynomial of `f`. -/
@[simp]
theorem pinchBasis_repr_inr (f : pinch q) (n : ℕ) :
    (pinchBasis hq).repr f (.inr n) = ((pinchCoordinates hq).symm f).2.coeff n := by
  simp [pinchBasis, basisMonomials_repr_apply]

/-- The basis vector `q ^ n` of the pinch has degree `2 n`. -/
theorem natDegree_coe_pinchBasis_inl (n : ℕ) :
    (pinchBasis hq (.inl n) : R[X]).natDegree = 2 * n := by
  rw [coe_pinchBasis_inl, (hq.pow n).natDegree_eq]

/-- The basis vector `X q ^ (n + 1)` of the pinch has degree `2 n + 3`. -/
theorem natDegree_coe_pinchBasis_inr (n : ℕ) :
    (pinchBasis hq (.inr n) : R[X]).natDegree = 2 * n + 3 := by
  have : Nontrivial R := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    simpa [Subsingleton.elim q 0] using hq.natDegree_eq
  rw [coe_pinchBasis_inr, ((isMonicOfDegree_X R).mul (hq.pow (n + 1))).natDegree_eq]
  ring

/-- No vector of the basis of the pinch has degree one. -/
theorem natDegree_coe_pinchBasis_ne_one (i : ℕ ⊕ ℕ) :
    (pinchBasis hq i : R[X]).natDegree ≠ 1 := by
  rcases i with n | n
  · rw [natDegree_coe_pinchBasis_inl]
    omega
  · rw [natDegree_coe_pinchBasis_inr]
    omega

end Polynomial
