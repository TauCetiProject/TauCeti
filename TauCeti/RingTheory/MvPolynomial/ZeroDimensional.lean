/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Multiplication eigenvalues for zero-dimensional ideals

`MvPolynomial.exists_mem_zeroLocus_of_isMaximal` represents an integral residue field
of a polynomial quotient over an algebraically closed field by evaluation on its zero locus.
For a finite-dimensional quotient, `MvPolynomial.hasEigenvalue_lmul_of_mem_zeroLocus` gives
an eigenvalue of multiplication at each such point via `AlgHom.apply_mem_spectrum`.
Over an algebraically closed field, `MvPolynomial.hasEigenvalue_lmul_iff` gives the converse.
-/

public section

namespace MvPolynomial

/-- If the residue field at a maximal ideal `M` of the polynomial quotient by `I` is integral
over an algebraically closed field `K`, reduction modulo `M` is evaluation at a point of
`zeroLocus K I` followed by the residue-field algebra map. -/
theorem exists_mem_zeroLocus_of_isMaximal {σ K : Type*} [Field K] [IsAlgClosed K]
    {I : Ideal (MvPolynomial σ K)} (M : Ideal (MvPolynomial σ K ⧸ I)) [M.IsMaximal]
    [Algebra.IsIntegral K ((MvPolynomial σ K ⧸ I) ⧸ M)] :
    ∃ a : σ → K, a ∈ zeroLocus K I ∧ ∀ p : MvPolynomial σ K,
      Ideal.Quotient.mk M (Ideal.Quotient.mk I p) =
        algebraMap K _ (self := Ideal.Quotient.algebra K (I := M)) (eval a p) := by
  let := Ideal.Quotient.field M
  let e : K ≃ₐ[K] ((MvPolynomial σ K ⧸ I) ⧸ M) :=
    AlgEquiv.ofBijective (Algebra.ofId K _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let q := (Ideal.Quotient.mkₐ K M).comp (Ideal.Quotient.mkₐ K I)
  let φ := e.symm.toAlgHom.comp q
  have heval : φ = aeval (φ ∘ X) := aeval_unique φ
  have hq (p : MvPolynomial σ K) : e (aeval (φ ∘ X) p) = q p := by
    rw [← heval]
    exact e.apply_symm_apply (q p)
  refine ⟨φ ∘ X, mem_zeroLocus_iff.mpr (fun p hp ↦ ?_), fun p ↦ ?_⟩
  · apply e.injective
    simp only [hq, q, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  · rw [← aeval_eq_eval]
    exact (hq p).symm

/-- Evaluation of `f` at a point of `zeroLocus K I` gives an eigenvalue of multiplication by
the class of `f` in the finite-dimensional quotient by `I`, over any field `K`. -/
theorem hasEigenvalue_lmul_of_mem_zeroLocus {σ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} [Module.Finite K (MvPolynomial σ K ⧸ I)]
    (f : MvPolynomial σ K) {a : σ → K} (ha : a ∈ zeroLocus K I) :
    (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).HasEigenvalue (eval a f) := by
  let g := Ideal.Quotient.liftₐ I (aeval a) (mem_zeroLocus_iff.mp ha)
  have hg : g (Ideal.Quotient.mk I f) = eval a f := by
    simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, aeval_eq_eval] using
      DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I (aeval a) (mem_zeroLocus_iff.mp ha)) f
  simpa only [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum.mem_iff,
    ← (Algebra.lmul K _).commutes, ← map_sub, Algebra.lmul_isUnit_iff, hg] using
    AlgHom.apply_mem_spectrum g (Ideal.Quotient.mk I f)

/-- Over an algebraically closed field `K`, multiplication by the class of `f` in the
finite-dimensional quotient by `I` has eigenvalue `μ` exactly when `f` takes the value `μ`
at some point of `zeroLocus K I`. This is the eigenvalue theorem (Cox,
*Stickelberger and the Eigenvalue Theorem*, Theorem 1.1). -/
theorem hasEigenvalue_lmul_iff {σ K : Type*} [Field K] [IsAlgClosed K]
    (I : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ I)]
    (f : MvPolynomial σ K) (μ : K) :
    (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).HasEigenvalue μ ↔
      ∃ a ∈ zeroLocus K I, eval a f = μ := by
  constructor
  · intro h
    have hn : ¬ IsUnit (algebraMap K (MvPolynomial σ K ⧸ I) μ - Ideal.Quotient.mk I f) := by
      simpa only [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum.mem_iff,
        ← (Algebra.lmul K _).commutes, ← map_sub, Algebra.lmul_isUnit_iff] using h
    obtain ⟨M, hM, hm⟩ := exists_max_ideal_of_mem_nonunits hn
    let := Ideal.Quotient.field M
    obtain ⟨a, ha, heval⟩ := exists_mem_zeroLocus_of_isMaximal M
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rw [map_sub, Ideal.Quotient.mk_algebraMap, heval, sub_eq_zero] at hz
    exact ⟨a, ha, (FaithfulSMul.algebraMap_injective K _ hz).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact hasEigenvalue_lmul_of_mem_zeroLocus f ha

end MvPolynomial
