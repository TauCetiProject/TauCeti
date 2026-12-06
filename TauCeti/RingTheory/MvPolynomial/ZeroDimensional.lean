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

For an ideal `I` of `MvPolynomial σ k` with finite-dimensional quotient
`A = MvPolynomial σ k ⧸ I` over a field `k`, and an algebraically closed extension `K` of `k`,
the eigenvalues of multiplication by the class of `f` are exactly the values `f(a)` lying in `k`
at the points `a ∈ zeroLocus K I`: this is the eigenvalue theorem, stated as
`MvPolynomial.hasEigenvalue_lmul_iff`. For `K = k` algebraically closed, the eigenvalues are the
values of `f` at the points of `I`. The direction from points to eigenvalues holds over any
field `K` with `[Algebra k K]` (`MvPolynomial.hasEigenvalue_lmul_of_mem_zeroLocus`).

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

/-- If `f` takes a value `μ : k` at a point `a` of `zeroLocus K I` over a field `K` with
`[Algebra k K]`, then `μ` is an eigenvalue of multiplication by the class of `f` in the
finite-dimensional quotient by `I`. -/
theorem hasEigenvalue_lmul_of_mem_zeroLocus {σ k K : Type*} [Field k] [Field K] [Algebra k K]
    {I : Ideal (MvPolynomial σ k)} [Module.Finite k (MvPolynomial σ k ⧸ I)]
    (f : MvPolynomial σ k) {a : σ → K} (ha : a ∈ zeroLocus K I) {μ : k}
    (hfa : aeval a f = algebraMap k K μ) :
    (Algebra.lmul k (MvPolynomial σ k ⧸ I) (Ideal.Quotient.mk I f)).HasEigenvalue μ := by
  -- Evaluation at a point of `I` factors through the quotient and sends `μ - f` to zero.
  have hI := mem_zeroLocus_iff.1 ha
  have hg := (DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I (aeval a) hI) f).trans hfa
  rw [Algebra.hasEigenvalue_lmul_iff_mem_spectrum, spectrum.mem_iff]
  intro hu
  have := hu.map (Ideal.Quotient.liftₐ I (aeval a) hI)
  rw [map_sub, AlgHom.commutes, ← Ideal.Quotient.mkₐ_eq_mk k, ← AlgHom.comp_apply, hg,
    sub_self] at this
  exact not_isUnit_zero this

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
  refine ⟨fun h ↦ ?_, fun ⟨a, ha, hfa⟩ ↦ hasEigenvalue_lmul_of_mem_zeroLocus f ha hfa⟩
  rw [Algebra.hasEigenvalue_lmul_iff_mem_spectrum, spectrum.mem_iff_exists_algHom (K := K)] at h
  obtain ⟨χ, hχ⟩ := h
  -- `χ` is evaluation at the point `a i = χ (x_i)`.
  have hcomp := aeval_unique (χ.comp (Ideal.Quotient.mkₐ k I))
  refine ⟨χ.comp (Ideal.Quotient.mkₐ k I) ∘ X, mem_zeroLocus_iff.2 fun p hp ↦ ?_, ?_⟩
  · rw [← hcomp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]
  · rw [← hcomp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hχ]

end MvPolynomial
