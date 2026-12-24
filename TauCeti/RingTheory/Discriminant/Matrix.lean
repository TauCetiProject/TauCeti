/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Discriminant.Regular
public import TauCeti.RingTheory.Trace.Regular.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.GroupTheory.Perm.Sign

/-!
# The regular discriminant of a matrix algebra

Let `S` be an algebra of rank `m` over a commutative ring `R`. In the matrix basis induced by an
`R`-basis of `S`, a position `(i, j)` pairs only with the position `(j, i)` under the regular
trace form. Each such block is the regular trace form of `S` multiplied by the matrix size `n`.
Consequently the discriminant acquires a sign `(-1) ^ (n.choose 2 * m)` as well as the factor
`n ^ (n ^ 2 * m)` from scaling the form.

This extends the square calculation of D. Masser and G. Wüstholz,
*Factorization estimates for abelian varieties*, Lemma 5.1, to all matrix sizes.
-/

public section

open Matrix Module
open scoped Kronecker

namespace Algebra

variable {R S ι : Type*} [CommRing R] [Ring S] [Algebra R S] [Fintype ι] [DecidableEq ι]

/-- The signed regular discriminant of the matrix basis induced by a finite basis of the
coefficient algebra. The algebra can be noncommutative and the trace form can be singular. -/
theorem regularDiscr_matrix (n : Type*) [Fintype n] [DecidableEq n] (b : Basis ι R S) :
    regularDiscr R (b.matrix n n) =
      (-1) ^ ((Fintype.card n).choose 2 * Fintype.card ι) *
        (Fintype.card n : R) ^ (Fintype.card n ^ 2 * Fintype.card ι) *
        regularDiscr R b ^ (Fintype.card n ^ 2) := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  let G := Matrix.of fun i j => regularTraceForm R S (b i) (b j)
  let σ : Equiv.Perm (n × n) := Equiv.prodComm n n
  let e := Equiv.prodAssoc n n ι
  have hG : (Matrix.of fun i j => regularTraceForm R (Matrix n n S)
      (b.matrix n n (e i)) (b.matrix n n (e j))) =
      (Fintype.card n : R) • ((1 : Matrix (n × n) (n × n) R).submatrix σ _root_.id ⊗ₖ G) := by
    ext ⟨⟨i, j⟩, a⟩ ⟨⟨k, l⟩, c⟩
    simp only [e, Equiv.prodAssoc_apply, of_apply, Basis.matrix_apply, regularTraceForm_apply,
      coe_lmul_eq_mul, Matrix.trace_lmul, trace_single_mul]
    by_cases h : j = k ∧ i = l <;> simp [G, σ, Matrix.one_apply, eq_comm, h]
  rw [← regularDiscr_reindex (R := R) (b.matrix n n) e.symm, Equiv.symm_symm,
    regularDiscr_def, regularDiscr_def, Function.comp_def, hG]
  rw [det_smul, det_kronecker, det_permute, det_one, mul_one]
  simp [G, σ, pow_mul, sq, mul_left_comm, mul_assoc]

end Algebra
