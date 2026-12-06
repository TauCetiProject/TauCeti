/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.Lmul
public import TauCeti.RingTheory.Nullstellensatz
import TauCeti.LinearAlgebra.Eigenspace.Aeval
import TauCeti.RingTheory.Artinian.Socle

/-!
# Multiplication eigenvalues and joint eigenvectors for zero-dimensional ideals

For a finite-dimensional polynomial quotient `MvPolynomial σ K ⧸ I` over a field `K`,
evaluating `f` at a point of `zeroLocus K I` gives an eigenvalue of multiplication
by the class of `f` (`MvPolynomial.hasEigenvalue_lmul_of_mem_zeroLocus`).
When `K` is algebraically closed, these values are exactly the eigenvalues:
this is the eigenvalue theorem (Cox, *Stickelberger and the Eigenvalue Theorem*),
stated as `MvPolynomial.hasEigenvalue_lmul_iff`.

Over any field `K`, the points of `I` are exactly the joint eigenvalues of the multiplications by
the classes `x_i` of the variables: `a ∈ zeroLocus K I` if and only if some nonzero `v` in the
quotient satisfies `x_i * v = a i * v` for every `i`
(`MvPolynomial.zeroLocus_eq_setOf_exists_eigenvector`). Every polynomial `p` acts on such a joint
eigenvector by the scalar `p (a)`, and the members of `I` act by zero, so they vanish at `a`; this
direction needs no finiteness (`MvPolynomial.mem_zeroLocus_of_forall_mk_X_mul_eq`). Conversely the
kernel of evaluation at a point is a maximal ideal of the Artinian quotient, and it kills a nonzero
vector; that vector is an eigenvector of multiplication by the class of every `f`, with eigenvalue
`f (a)` (`MvPolynomial.exists_ne_zero_forall_mk_mul_eq_of_mem_zeroLocus`). The ideal `I` need not
be radical.

## References

* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, Theorem 1.1.
* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Theorem 2.6 and display (2.5).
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
theorem hasEigenvalue_lmul_iff {σ K : Type*} [Field K] [IsAlgClosed K]
    (f : MvPolynomial σ K) (I : Ideal (MvPolynomial σ K))
    [Module.Finite K (MvPolynomial σ K ⧸ I)] (μ : K) :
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

/-- A joint eigenvalue of the multiplications by the classes of the variables in
`MvPolynomial σ K ⧸ I` is a point of `I`: if a nonzero `v` satisfies `x_i * v = a i * v` for every
variable `i`, then `a ∈ zeroLocus K I`. No finiteness of the quotient is needed. -/
theorem mem_zeroLocus_of_forall_mk_X_mul_eq {σ K : Type*} [Field K] {I : Ideal (MvPolynomial σ K)}
    {a : σ → K} {v : MvPolynomial σ K ⧸ I} (hv : v ≠ 0)
    (h : ∀ i, Ideal.Quotient.mk I (X i) * v = algebraMap K (MvPolynomial σ K ⧸ I) (a i) * v) :
    a ∈ zeroLocus K I := by
  let ρ := (Algebra.lmul K (MvPolynomial σ K ⧸ I)).comp (Ideal.Quotient.mkₐ K I)
  refine mem_zeroLocus_iff.2 fun p hp ↦ ?_
  -- Every polynomial `p` acts on `v` by its value `p (a)`, and `p ∈ I` acts by zero.
  have hρ := algHom_apply_eq_aeval_smul_of_jointEigenvector ρ (χ := a) (v := v)
    (fun i ↦ by simpa [ρ, Algebra.smul_def] using h i) p
  simp only [ρ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hp,
    map_zero, LinearMap.zero_apply] at hρ
  exact (smul_eq_zero.1 hρ.symm).resolve_right hv

/-- Every point `a` of `I` has a joint eigenvector in the finite-dimensional quotient
`MvPolynomial σ K ⧸ I`: a nonzero `v` on which multiplication by the class of every polynomial `f`
acts by the scalar `f (a)`. -/
theorem exists_ne_zero_forall_mk_mul_eq_of_mem_zeroLocus {σ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} [Module.Finite K (MvPolynomial σ K ⧸ I)] {a : σ → K}
    (ha : a ∈ zeroLocus K I) :
    ∃ v : MvPolynomial σ K ⧸ I, v ≠ 0 ∧
      ∀ f, Ideal.Quotient.mk I f * v = algebraMap K (MvPolynomial σ K ⧸ I) (eval a f) * v := by
  have := IsArtinianRing.of_finite K (MvPolynomial σ K ⧸ I)
  obtain ⟨v, hv, hχ⟩ := (Ideal.Quotient.liftₐ I (aeval a)
    (mem_zeroLocus_iff.1 ha)).exists_ne_zero_forall_smul_eq_smul (V := MvPolynomial σ K ⧸ I)
  refine ⟨v, hv, fun f ↦ ?_⟩
  rw [← Algebra.smul_def]
  simpa [aeval_eq_eval] using hχ (Ideal.Quotient.mk I f)

/-- **Joint eigenvectors.** For a finite-dimensional quotient `MvPolynomial σ K ⧸ I` over any field
`K`, the points of `I` are exactly the joint eigenvalues of the multiplications by the classes
`x_i` of the variables: the `a : σ → K` for which some nonzero `v` satisfies `x_i * v = a i * v`
for every `i` (Sturmfels, *Solving Systems of Polynomial Equations*, Theorem 2.6, display (2.5)).
The ideal `I` need not be radical. -/
theorem zeroLocus_eq_setOf_exists_eigenvector {σ K : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ I)] :
    zeroLocus K I = {a : σ → K | ∃ v : MvPolynomial σ K ⧸ I, v ≠ 0 ∧
      ∀ i, Ideal.Quotient.mk I (X i) * v = algebraMap K (MvPolynomial σ K ⧸ I) (a i) * v} := by
  ext a
  refine ⟨fun ha ↦ ?_, fun ⟨v, hv, h⟩ ↦ mem_zeroLocus_of_forall_mk_X_mul_eq hv h⟩
  obtain ⟨v, hv, h⟩ := exists_ne_zero_forall_mk_mul_eq_of_mem_zeroLocus ha
  exact ⟨v, hv, fun i ↦ by simpa using h (X i)⟩

end MvPolynomial
