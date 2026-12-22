/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# Specializing norms and splitting the norm and trace by evaluation

A ring map taking one basis to another carries the norm to the new norm
when the maps on the algebras and their scalar rings agree on scalars.

Suppose ring maps into a common ring agree on the scalars of a finite free algebra.
By `Module.Basis.mul_leftMulMatrix_map`, the evaluation matrix intertwines left
multiplication with the diagonal matrix of the evaluations. If its determinant is a
nonzerodivisor, the norm and trace map to the product and sum of the evaluations.
The determinant need not be a unit.

This generalizes the Vandermonde argument of
`TauCeti.algebraMap_norm_standardTameCover_eq_prod` to arbitrary finite bases.
-/

public section

namespace Module.Basis

open Matrix

variable {R A S ι : Type*}

variable [CommRing R] [CommRing S]

/-- A map of algebras over a change of scalars preserves the norm when it carries
one basis to the other. -/
theorem map_norm_eq_norm {B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra S B]
    (b : Basis ι R A) (c : Basis ι S B) (σ : R →+* S) (ψ : A →+* B)
    (hψ : ∀ r, ψ (algebraMap R A r) = algebraMap S B (σ r))
    (hb : ∀ i, c i = ψ (b i)) (x : A) :
    σ (Algebra.norm R x) = Algebra.norm S (ψ x) := by
  classical
  cases fintypeOrInfinite ι
  · rw [Algebra.norm_eq_matrix_det b, RingHom.map_det, RingHom.mapMatrix_apply,
      Algebra.norm_eq_matrix_det c, Algebra.leftMulMatrix_map b c σ ψ hψ hb]
  · nontriviality S
    have := σ.domain_nontrivial
    rw [Algebra.norm_eq_one_of_not_module_finite (Module.not_finite_of_infinite_basis b),
      Algebra.norm_eq_one_of_not_module_finite (Module.not_finite_of_infinite_basis c), map_one]

variable [Fintype ι] [DecidableEq ι]

/-- A regular evaluation determinant splits the norm into a product. -/
theorem map_norm_eq_prod_of_det_mem_nonZeroDivisors [Ring A] [Algebra R A]
    (b : Basis ι R A) (g : R →+* S) (t : ι → A →+* S)
    (ht : ∀ i a, t i (algebraMap R A a) = g a) {V : Matrix ι ι S}
    (hV : ∀ i j, V i j = t i (b j)) (hd : V.det ∈ nonZeroDivisors S) (x : A) :
    g (Algebra.norm R x) = ∏ i, t i x := by
  have h := congrArg Matrix.det (b.mul_leftMulMatrix_map g t ht hV x)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm _ V.det,
    mul_cancel_left_mem_nonZeroDivisors hd] at h
  rw [Algebra.norm_eq_matrix_det b, RingHom.map_det, RingHom.mapMatrix_apply, h]

/-- A regular evaluation determinant splits the trace into a sum. -/
theorem map_trace_eq_sum_of_det_mem_nonZeroDivisors [CommRing A] [Algebra R A]
    (b : Basis ι R A) (g : R →+* S) (t : ι → A →+* S)
    (ht : ∀ i a, t i (algebraMap R A a) = g a) {V : Matrix ι ι S}
    (hV : ∀ i j, V i j = t i (b j)) (hd : V.det ∈ nonZeroDivisors S) (x : A) :
    g (Algebra.trace R A x) = ∑ i, t i x := by
  have h := Matrix.trace_eq_of_mul_eq_mul hd (b.mul_leftMulMatrix_map g t ht hV x).symm
  rw [Algebra.trace_eq_matrix_trace b, AddMonoidHom.map_trace, ← h, Matrix.trace_diagonal]

end Module.Basis
