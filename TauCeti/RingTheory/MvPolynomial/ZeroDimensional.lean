/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.LinearAlgebra.Eigenspace.Lmul
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.Algebra.Algebra.Spectrum

/-!
# Multiplication eigenvalues for zero-dimensional ideals

For a finite-dimensional polynomial quotient `MvPolynomial σ K ⧸ I` over a field `K`,
evaluating `f` at a point of `zeroLocus K I` gives an eigenvalue of multiplication
by the class of `f` (`MvPolynomial.hasEigenvalue_lmul_of_mem_zeroLocus`).

More generally, for an ideal `I` of `MvPolynomial σ k` with finite-dimensional quotient
`A = MvPolynomial σ k ⧸ I` over a field `k`, and an algebraically closed extension `K` of `k`,
the eigenvalues of multiplication by the class of `f` are exactly the values `f(a)` lying in `k`
at the points `a ∈ zeroLocus K I`: this is the eigenvalue theorem, stated as
`MvPolynomial.hasEigenvalue_lmul_iff`. For `K = k` algebraically closed, the eigenvalues are the
values of `f` at the points of `I`.

The eigenvalues are the spectrum of the class of `f` in `A`
(`Algebra.hasEigenvalue_lmul_iff_mem_spectrum`). A scalar `μ` lies in that spectrum exactly when
some `k`-algebra homomorphism `A → K` sends the class of `f` to `μ`
(`spectrum.mem_iff_exists_algHom`), and these homomorphisms are the evaluations at the points of
`I` over `K`.

## References

* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, Theorem 1.1.
* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Theorem 2.6.
-/

public section

namespace MvPolynomial

/-- Evaluation of `f` at a point of `zeroLocus K I` gives an eigenvalue of multiplication by
the class of `f` in the finite-dimensional quotient by `I`, over any field `K`. -/
theorem hasEigenvalue_lmul_of_mem_zeroLocus {σ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} [Module.Finite K (MvPolynomial σ K ⧸ I)]
    (f : MvPolynomial σ K) {a : σ → K} (ha : a ∈ zeroLocus K I) :
    (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).HasEigenvalue (eval a f) := by
  let g := Ideal.Quotient.liftₐ I (aeval a) (mem_zeroLocus_iff.mp ha)
  have hg : g (Ideal.Quotient.mk I f) = eval a f := by
    dsimp only [g]
    rw [Ideal.Quotient.liftₐ_apply]
    exact (Ideal.Quotient.lift_mk I (aeval (R := K) a).toRingHom
      (mem_zeroLocus_iff.mp ha)).trans (congrFun (aeval_eq_eval a) f)
  rw [Algebra.hasEigenvalue_lmul_iff_mem_spectrum, ← hg]
  exact AlgHom.apply_mem_spectrum g (Ideal.Quotient.mk I f)

/-- **The eigenvalue theorem.** Let `I` be an ideal of `MvPolynomial σ k` with finite-dimensional
quotient `A` and let `K` be an algebraically closed extension of `k`. A scalar `μ : k` is an
eigenvalue of multiplication by the class of `f` on `A` if and only if `f(a) = μ` for some point
`a` of `I` over `K` (Cox, *Stickelberger and the Eigenvalue Theorem*, Theorem 1.1). For `K = k`
the eigenvalues are the values of `f` at the points of `I`. -/
theorem hasEigenvalue_lmul_iff {σ k : Type*} [Field k] (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra k K] (f : MvPolynomial σ k) (I : Ideal (MvPolynomial σ k))
    [Module.Finite k (MvPolynomial σ k ⧸ I)] (μ : k) :
    (Algebra.lmul k (MvPolynomial σ k ⧸ I) (Ideal.Quotient.mk I f)).HasEigenvalue μ ↔
      ∃ a ∈ zeroLocus K I, aeval a f = algebraMap k K μ := by
  rw [Algebra.hasEigenvalue_lmul_iff_mem_spectrum, spectrum.mem_iff_exists_algHom (K := K)]
  constructor
  · rintro ⟨χ, hχ⟩
    -- `χ` is evaluation at the point `a i = χ (x_i)`.
    have hcomp : χ.comp (Ideal.Quotient.mkₐ k I) = aeval fun i ↦ χ (Ideal.Quotient.mk I (X i)) :=
      algHom_ext fun i ↦ by simp
    refine ⟨fun i ↦ χ (Ideal.Quotient.mk I (X i)), mem_zeroLocus_iff.2 fun p hp ↦ ?_, ?_⟩
    · rw [← hcomp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]
    · rw [← hcomp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hχ]
  · rintro ⟨a, ha, hfa⟩
    -- Evaluation at a point of `I` factors through the quotient.
    have hI := mem_zeroLocus_iff.1 ha
    exact ⟨Ideal.Quotient.liftₐ I (aeval a) hI,
      (DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I (aeval a) hI) f).trans hfa⟩

end MvPolynomial
