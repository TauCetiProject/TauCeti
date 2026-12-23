/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Basic
public import TauCeti.RingTheory.PolynomialIdentity.Basic

/-!
# Generic matrices

The *generic `n × n` matrices* on a set `X` of letters are the matrices of independent variables
`(x_{a,i,j})_{i,j}`, one for each letter `a`, over the integer polynomial ring
`ℤ[x_{a,i,j}]` (compare `Matrix.mvPolynomialX`, the single matrix of variables). The
`ℤ`-algebra map `TauCeti.genericMatrices X n` from the free algebra `ℤ⟨X⟩` to the `n × n` matrices
over `ℤ[x_{a,i,j}]` sends the letter `a` to its generic matrix.

Every evaluation of a noncommutative polynomial at `n × n` matrices `x` over a commutative ring
`R` factors through the generic matrices: it is the image of the generic value under the
specialization `x_{a,i,j} ↦ (x a) i j`, applied entrywise
(`TauCeti.mapMatrix_aeval_genericMatrices`). Hence a polynomial with integer coefficients that
vanishes on the generic matrices is a polynomial identity of the `n × n` matrices over every
commutative ring (`TauCeti.isPolynomialIdentity_of_genericMatrices_eq_zero`), and conversely
(`TauCeti.genericMatrices_eq_zero_iff`). This is how the Amitsur–Levitzki theorem passes from
rings in which `n!` is a non-zero-divisor to all commutative rings.

## References

* C. Procesi, *The invariant theory of `n × n` matrices*, Adv. Math. 19 (1976), 306–381.
-/

public section

open FreeAlgebra

namespace TauCeti

variable (X n : Type*) [Fintype n] [DecidableEq n]

/-- The generic `n × n` matrices on the letters `X`: the `ℤ`-algebra map from the free algebra
`ℤ⟨X⟩` to the `n × n` matrices over the polynomial ring `ℤ[x_{a,i,j}]` that sends the letter `a`
to the matrix of variables `(x_{a,i,j})_{i,j}`. -/
noncomputable def genericMatrices :
    FreeAlgebra ℤ X →ₐ[ℤ] Matrix n n (MvPolynomial (X × n × n) ℤ) :=
  lift ℤ fun a ↦ Matrix.of fun i j ↦ MvPolynomial.X (a, i, j)

/-- The generic matrices are the evaluation of the free algebra at the matrices of variables. -/
theorem genericMatrices_def :
    genericMatrices X n = lift ℤ fun a ↦ Matrix.of fun i j ↦ MvPolynomial.X (a, i, j) :=
  (rfl)

variable {X n}

/-- The generic matrix of the letter `a` is the matrix of variables `(x_{a,i,j})_{i,j}`. -/
@[simp]
theorem genericMatrices_ι (a : X) :
    genericMatrices X n (ι ℤ a) = Matrix.of fun i j ↦ MvPolynomial.X (a, i, j) := by
  rw [genericMatrices_def, lift_ι_apply]

variable {R : Type*} [CommRing R]

/-- **Specialization of the generic matrices.** Evaluating the free algebra at `n × n` matrices
`x` over a commutative ring factors through the generic matrices, followed entrywise by the
specialization `x_{a,i,j} ↦ (x a) i j`. -/
theorem mapMatrix_aeval_comp_genericMatrices (x : X → Matrix n n R) :
    (MvPolynomial.aeval fun p : X × n × n ↦ x p.1 p.2.1 p.2.2).mapMatrix.comp
      (genericMatrices X n) = lift ℤ x :=
  hom_ext <| funext fun a ↦ by ext i j; simp

/-- **Specialization of the generic matrices.** The value of a noncommutative polynomial at
`n × n` matrices `x` over a commutative ring is obtained from its value at the generic matrices
by the specialization `x_{a,i,j} ↦ (x a) i j`, applied entrywise. -/
theorem mapMatrix_aeval_genericMatrices (x : X → Matrix n n R) (f : FreeAlgebra ℤ X) :
    (MvPolynomial.aeval fun p : X × n × n ↦ x p.1 p.2.1 p.2.2).mapMatrix (genericMatrices X n f) =
      lift ℤ x f :=
  AlgHom.congr_fun (mapMatrix_aeval_comp_genericMatrices x) f

/-- A noncommutative polynomial with integer coefficients that vanishes on the generic `n × n`
matrices is a polynomial identity of the `n × n` matrices over every commutative ring. -/
theorem isPolynomialIdentity_of_genericMatrices_eq_zero {f : FreeAlgebra ℤ X}
    (hf : genericMatrices X n f = 0) :
    f.IsPolynomialIdentity (Matrix n n R) := isPolynomialIdentity_iff.2 fun x ↦ by
  rw [← mapMatrix_aeval_genericMatrices, hf, map_zero]

/-- A noncommutative polynomial with integer coefficients vanishes on the generic `n × n` matrices
if and only if it is a polynomial identity of the `n × n` matrices over the polynomial ring
`ℤ[x_{a,i,j}]`, and then it is one over every commutative ring
(`TauCeti.isPolynomialIdentity_of_genericMatrices_eq_zero`). -/
theorem genericMatrices_eq_zero_iff {f : FreeAlgebra ℤ X} :
    genericMatrices X n f = 0 ↔
      f.IsPolynomialIdentity (Matrix n n (MvPolynomial (X × n × n) ℤ)) := by
  refine ⟨fun hf ↦ isPolynomialIdentity_of_genericMatrices_eq_zero hf, fun hf ↦ ?_⟩
  rw [genericMatrices_def]
  exact hf.lift_eq_zero _

end TauCeti
