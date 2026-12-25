/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# Constructors for derivations and biderivations of polynomial algebras

The linear equivalence `MvPolynomial.mkDerivationEquiv` sends generator values to
`MvPolynomial.mkDerivation`. Its inverse records the values of a derivation on
`MvPolynomial.X`. These application equations allow users to normalize either
map without unfolding the implementation of the equivalence.

A biderivation of `MvPolynomial σ R` with values in a module, written as a derivation with values in
derivations, can be prescribed freely on pairs of variables: this is `MvPolynomial.mkBiderivation`.

A derivation `D` of `MvPolynomial σ R` is a vector field on affine space, and `D p` is the
first-order change of `p` along it: `MvPolynomial.aeval_add_mul_derivation_of_sq_eq_zero`.
-/

public section

namespace MvPolynomial

variable {σ R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [Module (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]

/-- The constructor equivalence sends generator values to the corresponding derivation. -/
@[simp]
theorem mkDerivationEquiv_apply (f : σ → A) :
    mkDerivationEquiv R f = mkDerivation R f :=
  (rfl)

/-- The inverse constructor equivalence records the values on polynomial variables. -/
@[simp]
theorem mkDerivationEquiv_symm_apply (D : Derivation R (MvPolynomial σ R) A) :
    (mkDerivationEquiv R).symm D = fun i => D (X i) :=
  (rfl)

variable (R) in
/-- The biderivation of a polynomial algebra with prescribed values `P i j` on the pairs of
variables `(X i, X j)`, as a derivation with values in derivations. -/
noncomputable def mkBiderivation (P : σ → σ → A) :
    Derivation R (MvPolynomial σ R) (Derivation R (MvPolynomial σ R) A) :=
  mkDerivation R fun i ↦ mkDerivation R (P i)

/-- `mkBiderivation R P` sends the variable `X i` to the derivation with values `P i` on the
variables. -/
@[simp]
theorem mkBiderivation_X (P : σ → σ → A) (i : σ) :
    mkBiderivation R P (X i) = mkDerivation R (P i) :=
  mkDerivation_X ..

/-- `mkBiderivation R P` takes the prescribed value on a pair of variables. -/
theorem mkBiderivation_X_X (P : σ → σ → A) (i j : σ) :
    mkBiderivation R P (X i) (X j) = P i j := by simp

/-- **The first-order flow of a derivation.** Let `D` be a derivation of `MvPolynomial σ R` and `a`
a point with coordinates in a commutative `R`-algebra `S`. Moving the point by `d` times the values
of `D` on the variables, where `d ^ 2 = 0`, changes the value of a polynomial `p` by `d` times the
value of `D p`. -/
theorem aeval_add_mul_derivation_of_sq_eq_zero {S : Type*} [CommSemiring S] [Algebra R S]
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) {d : S} (hd : d ^ 2 = 0) (a : σ → S)
    (p : MvPolynomial σ R) :
    aeval (fun i ↦ a i + d * aeval a (D (X i))) p = aeval a p + d * aeval a (D p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p i hp =>
    simp only [map_mul, map_add, hp, aeval_X, D.leibniz, smul_eq_mul]
    calc
      _ = aeval a p * a i + d * (aeval a p * aeval a (D (X i)) + a i * aeval a (D p)) +
          d ^ 2 * (aeval a (D p) * aeval a (D (X i))) := by ring
      _ = _ := by rw [hd, zero_mul, add_zero]

end MvPolynomial
