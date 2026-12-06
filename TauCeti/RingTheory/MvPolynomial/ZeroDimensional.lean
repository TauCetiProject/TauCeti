/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.Lmul
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.ZeroLocus
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.Quotient.Basic

/-!
# Zero-dimensional ideals

Let `I` be an ideal of `MvPolynomial σ k` over a field `k`, and let `K` be a field with
`[Algebra k K]`. The points of `I` over `K`, Mathlib's `zeroLocus K I`, are the `k`-algebra maps
`MvPolynomial σ k ⧸ I →ₐ[k] K` (`Ideal.zeroLocusEquivAlgHom`). The ideal is
*zero-dimensional* when its quotient is finite-dimensional over `k`; this file relates that
condition to the points of `I` and to the classes of the variables, and studies the
multiplication maps on the quotient.

## Finite dimension

* `Ideal.finite_zeroLocus`: a zero-dimensional ideal has finitely many points over every
  field `K`, since distinct `k`-algebra maps to `K` are linearly independent.
* `Ideal.finite_quotient_iff_forall_exists_aeval_X_mem`: for finitely many variables the
  quotient is finite-dimensional exactly when every variable satisfies a nonzero univariate
  polynomial modulo `I`.
* `Ideal.finite_quotient_iff_finite_zeroLocus`: for finitely many variables and an
  algebraically closed `K`, the quotient is finite-dimensional exactly when `I` has finitely many
  points over `K`. The converse of `finite_zeroLocus` extends `I` to `MvPolynomial σ K`, which has
  the same points (`Ideal.zeroLocus_map_algebraMap`), uses the Nullstellensatz there and
  descends finite dimension along the faithfully flat extension `K / k`.

These are the equivalences of conditions 1, 4 and 5 of the finiteness theorem for zero-dimensional
ideals (Cox–Little–O'Shea, *Ideals, Varieties, and Algorithms*, Chapter 5, §3, Theorem 6, as cited
by Cox, *Stickelberger and the Eigenvalue Theorem*, p. 1); the conditions on standard monomials
are in `TauCeti.RingTheory.MvPolynomial.Groebner.ZeroDimensional`.

## Multiplication eigenvalues

For a finite-dimensional polynomial quotient `MvPolynomial σ K ⧸ I` over a field `K`,
evaluating `f` at a point of `zeroLocus K I` gives an eigenvalue of multiplication
by the class of `f` (`MvPolynomial.hasEigenvalue_lmul_of_mem_zeroLocus`).
When `K` is algebraically closed, these values are exactly the eigenvalues:
this is the eigenvalue theorem (Cox, *Stickelberger and the Eigenvalue Theorem*),
stated as `MvPolynomial.hasEigenvalue_lmul_iff`.
-/

public section

namespace Ideal

section Finiteness

open MvPolynomial
open scoped TensorProduct

variable {σ k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A zero-dimensional ideal has finitely many points over every field: its points are
`k`-algebra maps from the finite-dimensional quotient to `K`, which are linearly independent. -/
theorem finite_zeroLocus (I : Ideal (MvPolynomial σ k)) [Module.Finite k (MvPolynomial σ k ⧸ I)] :
    (zeroLocus K I).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (zeroLocusEquivAlgHom I).symm)

/-- If the quotient by `I` is finite-dimensional, every variable satisfies a nonzero univariate
polynomial modulo `I`, namely the minimal polynomial of its class. -/
theorem exists_aeval_X_mem_of_finite (I : Ideal (MvPolynomial σ k))
    [Module.Finite k (MvPolynomial σ k ⧸ I)] (i : σ) :
    ∃ p : Polynomial k, p ≠ 0 ∧ Polynomial.aeval (X i : MvPolynomial σ k) p ∈ I := by
  refine ⟨minpoly k (Ideal.Quotient.mk I (X i)),
    minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k,
    ← Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, minpoly.aeval]

/-- For finitely many variables, the quotient by `I` is finite-dimensional exactly when every
variable satisfies a nonzero univariate polynomial modulo `I`. -/
theorem finite_quotient_iff_forall_exists_aeval_X_mem [Finite σ] (I : Ideal (MvPolynomial σ k)) :
    Module.Finite k (MvPolynomial σ k ⧸ I) ↔
      ∀ i, ∃ p : Polynomial k, p ≠ 0 ∧ Polynomial.aeval (X i : MvPolynomial σ k) p ∈ I := by
  refine ⟨fun _ ↦ exists_aeval_X_mem_of_finite I, fun h ↦ ?_⟩
  have hint (i : σ) : IsIntegral k (Ideal.Quotient.mk I (X i)) := by
    obtain ⟨p, hp, hpI⟩ := h i
    refine IsAlgebraic.isIntegral ⟨p, hp, ?_⟩
    rw [← Ideal.Quotient.mkₐ_eq_mk k, Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hpI]
  have := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _)
    (Set.forall_mem_range.mpr hint)
  rw [Ideal.adjoin_range_quotient_mk_X_eq_top] at this
  exact Module.Finite.equiv Subalgebra.topEquiv.toLinearEquiv

/-- For finitely many variables and an algebraically closed field `K`, the quotient by `I` is
finite-dimensional exactly when `I` has finitely many points over `K`. -/
theorem finite_quotient_iff_finite_zeroLocus [Finite σ] [IsAlgClosed K]
    (I : Ideal (MvPolynomial σ k)) :
    Module.Finite k (MvPolynomial σ k ⧸ I) ↔ (zeroLocus K I).Finite := by
  refine ⟨fun _ ↦ finite_zeroLocus I, fun h ↦ ?_⟩
  obtain ⟨s, hs⟩ := h.exists_finset_coe
  -- Over `K`, the polynomial `∏ₐ (X i - a i)` vanishes at every point, so by the
  -- Nullstellensatz a power of it lies in the extended ideal.
  have : Module.Finite K (MvPolynomial σ K ⧸ I.map (MvPolynomial.map (algebraMap k K))) := by
    refine (finite_quotient_iff_forall_exists_aeval_X_mem _).mpr fun i ↦ ?_
    let q : Polynomial K := ∏ a ∈ s, (Polynomial.X - Polynomial.C (a i))
    have hq : Polynomial.aeval (X i : MvPolynomial σ K) q ∈
        vanishingIdeal K (zeroLocus K (I.map (MvPolynomial.map (algebraMap k K)))) := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [zeroLocus_map_algebraMap, ← hs, Finset.mem_coe] at hx
      rw [← Polynomial.aeval_algHom_apply, aeval_X, map_prod]
      exact Finset.prod_eq_zero hx (by simp)
    rw [vanishingIdeal_zeroLocus_eq_radical] at hq
    obtain ⟨n, hn⟩ := hq
    refine ⟨q ^ n, pow_ne_zero n ?_, by rwa [map_pow]⟩
    exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ Polynomial.X_sub_C_ne_zero _
  have : Module.Finite K (K ⊗[k] (MvPolynomial σ k ⧸ I)) := .equiv <|
    AlgEquiv.toLinearEquiv (R := K) (A₂ := K ⊗[k] (MvPolynomial σ k ⧸ I))
      (Ideal.tensorQuotientMvPolynomialEquiv I).symm
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat K

end Finiteness

end Ideal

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

end MvPolynomial
