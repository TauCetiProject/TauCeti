/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous components of graded maps into polynomials

An additive map `F` from a direct sum `⨁ n, A n` over `ℕ` into a polynomial ring that sends the
summand of degree `n` into the polynomials homogeneous of degree `n` commutes with taking
homogeneous components: the component of degree `n` of `F x` is the image of the summand of `x` of
degree `n` (`MvPolynomial.homogeneousComponent_addMonoidHom_directSum`). The specializations of
the rings of symmetric and of quasisymmetric functions to finite alphabets are such maps.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R] {A : ℕ → Type*} [∀ n, AddCommMonoid (A n)]

/-- **The homogeneous component of degree `n` of a graded map into polynomials**: if `F` sends the
summand of degree `m` of `⨁ m, A m` into the polynomials homogeneous of degree `m`, then the
component of degree `n` of `F x` is the image of the summand of `x` of degree `n`. -/
theorem homogeneousComponent_addMonoidHom_directSum (F : (DirectSum ℕ A) →+ MvPolynomial σ R)
    (hF : ∀ m a, (F (DirectSum.of A m a)).IsHomogeneous m) (n : ℕ) (x : DirectSum ℕ A) :
    homogeneousComponent n (F x) = F (DirectSum.of A n (x n)) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m a =>
    rw [homogeneousComponent_of_mem (hF m a)]
    obtain rfl | hmn := eq_or_ne n m
    · simp
    · simp [hmn, DirectSum.of_eq_of_ne _ _ _ hmn]
  | add x y hx hy => rw [map_add, map_add, hx, hy, DirectSum.add_apply, map_add, map_add]

end MvPolynomial
