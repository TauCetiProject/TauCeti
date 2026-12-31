/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.RingTheory.MvPolynomial.AlgebraicSet
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ

/-!
# Matrices with a given characteristic polynomial form an algebraic set

The coefficients of the characteristic polynomial of a square matrix are polynomials in its entries.
So the matrices with a given characteristic polynomial are the common zeros of polynomials in the
entries (`Polynomial.isAlgebraicSet_setOf_charpoly_eq`). Together with the stability of algebraic
sets under intersections and polynomial preimages this shows that conjugacy classes and other
orbits which are determined by characteristic polynomials are Zariski closed.
-/

public section

open TauCeti

namespace Polynomial

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The square matrices with a given characteristic polynomial form an algebraic set in the
coordinates given by the entries. -/
theorem isAlgebraicSet_setOf_charpoly_eq (p : R[X]) :
    IsAlgebraicSet (fun (x : Matrix n n R) (ij : n × n) => x ij.1 ij.2)
      {x : Matrix n n R | x.charpoly = p} := by
  have h (x : Matrix n n R) (i : ℕ) :
      MvPolynomial.eval (fun ij => x ij.1 ij.2) ((Matrix.charpoly.univ R n).coeff i) =
        x.charpoly.coeff i := by
    have hx : Matrix.of (fun ij : n × n => x ij.1 ij.2).curry = x := by
      ext
      simp
    rw [← MvPolynomial.eval₂_id, ← MvPolynomial.coe_eval₂Hom, Matrix.charpoly.univ_coeff_eval₂Hom,
      hx]
  convert isAlgebraicSet_iInter fun i : ℕ => isAlgebraicSet_setOf_eval_eq_zero
    (fun (x : Matrix n n R) (ij : n × n) => x ij.1 ij.2)
    ((Matrix.charpoly.univ R n).coeff i - MvPolynomial.C (p.coeff i)) using 1
  ext x
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, map_sub, h, MvPolynomial.eval_C, sub_eq_zero]
  exact ⟨fun hx i => by rw [hx], fun hx => by ext i; exact hx i⟩

end Polynomial
