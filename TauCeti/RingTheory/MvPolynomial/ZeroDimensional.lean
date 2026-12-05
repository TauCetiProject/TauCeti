/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.Lmul
public import TauCeti.RingTheory.Nullstellensatz

/-!
# Multiplication eigenvalues for zero-dimensional ideals

The converse uses residue-field evaluation from `Ideal.exists_mem_zeroLocus_of_isMaximal`.
For a finite-dimensional quotient, `MvPolynomial.hasEigenvalue_lmul_of_mem_zeroLocus` gives
an eigenvalue of multiplication at each such point via `AlgHom.apply_mem_spectrum`.
Over an algebraically closed field, `Ideal.hasEigenvalue_lmul_iff` gives the converse.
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

/-- Over an algebraically closed field `K`, multiplication by the class of `f` in the
finite-dimensional quotient by `I` has eigenvalue `μ` exactly when `f` takes the value `μ`
at some point of `zeroLocus K I`. This is the eigenvalue theorem (Cox,
*Stickelberger and the Eigenvalue Theorem*, Theorem 1.1). -/
theorem _root_.Ideal.hasEigenvalue_lmul_iff {σ K : Type*} [Field K] [IsAlgClosed K]
    (I : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ I)]
    (f : MvPolynomial σ K) (μ : K) :
    (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).HasEigenvalue μ ↔
      ∃ a ∈ zeroLocus K I, eval a f = μ := by
  constructor
  · intro h
    have hn := spectrum.mem_iff.mp (Algebra.hasEigenvalue_lmul_iff_mem_spectrum.mp h)
    obtain ⟨M, hM, hm⟩ := exists_max_ideal_of_mem_nonunits hn
    let := Ideal.Quotient.field M
    obtain ⟨a, ha, heval⟩ := Ideal.exists_mem_zeroLocus_of_isMaximal M
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rw [map_sub, Ideal.Quotient.mk_algebraMap, heval f, sub_eq_zero] at hz
    exact ⟨a, ha, (FaithfulSMul.algebraMap_injective K _ hz).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact hasEigenvalue_lmul_of_mem_zeroLocus f ha

end MvPolynomial
