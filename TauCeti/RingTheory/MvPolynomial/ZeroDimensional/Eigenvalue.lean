/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.Algebra.Algebra.Bilinear
import TauCeti.Algebra.Algebra.Spectrum

/-!
# The eigenvalue theorem for zero-dimensional ideals

Let `I` be an ideal of `MvPolynomial σ k` over a field `k` whose quotient
`A = MvPolynomial σ k ⧸ I` is finite-dimensional over `k`, and let `K` be an algebraically closed
extension of `k`. For a polynomial `f`, multiplication by the class of `f` is a `k`-linear
endomorphism `m_f = Algebra.lmul k A (mk I f)` of `A`.
`MvPolynomial.hasEigenvalue_lmul_iff` says that the eigenvalues of `m_f` are the values
`f(a)` lying in `k` at the points `a ∈ zeroLocus K I`. For `K = k` algebraically closed, the
eigenvalues of `m_f` are exactly the values of `f` at the points of `I`.

The eigenvalues of `m_f` form its spectrum, which is the spectrum of the class of `f` in `A`
because left multiplication reflects units. A scalar `μ` lies in that spectrum exactly when some
`k`-algebra homomorphism `A → K` sends the class of `f` to `μ`
(`spectrum.mem_iff_exists_algHom`), and these homomorphisms are the evaluations at the points of
`I` over `K`.

The eigenvalue theorem is the first step towards Stickelberger's formula for the characteristic
polynomial of `m_f`.

## References

* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, Theorem 1.1.
* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Theorem 2.6.
-/

public section

namespace MvPolynomial

/-- **The eigenvalue theorem.** Let `I` be an ideal of `MvPolynomial σ k` with finite-dimensional
quotient `A` and let `K` be an algebraically closed extension of `k`. A scalar `μ : k` is an
eigenvalue of multiplication by the class of `f` on `A` if and only if `f(a) = μ` for some point
`a` of `I` over `K`. For `K = k` the eigenvalues are the values of `f` at the points of `I`. -/
theorem hasEigenvalue_lmul_iff {σ k : Type*} [Field k] (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra k K] {I : Ideal (MvPolynomial σ k)} [Module.Finite k (MvPolynomial σ k ⧸ I)]
    (f : MvPolynomial σ k) (μ : k) :
    (Algebra.lmul k (MvPolynomial σ k ⧸ I) (Ideal.Quotient.mk I f)).HasEigenvalue μ ↔
      ∃ a ∈ zeroLocus K I, aeval a f = algebraMap k K μ := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, AlgHom.spectrum_apply_eq,
    spectrum.mem_iff_exists_algHom (K := K)]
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
