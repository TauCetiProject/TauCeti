/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.Lmul
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.ZeroLocus
import Mathlib.LinearAlgebra.Lagrange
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
  field extension `K/k`, since distinct `k`-algebra maps to `K` are linearly independent.
* `Ideal.finite_quotient_iff_forall_exists_monic_aeval_X_mem`: over a commutative ring `R` and
  for finitely many variables, the quotient is a finite `R`-module exactly when every variable
  satisfies a monic univariate polynomial modulo `I`.
* `Ideal.finite_quotient_iff_forall_exists_aeval_X_mem`: the same criterion over a field, with
  nonzero polynomials in place of monic ones.
* `Ideal.finite_quotient_iff_finite_zeroLocus`: for finitely many variables and an
  algebraically closed field extension `K/k`, the quotient is finite-dimensional exactly when `I`
  has finitely many points over `K`. The converse of `finite_zeroLocus` extends `I` to
  `MvPolynomial σ K`, which has the same points (`Ideal.zeroLocus_map_algebraMap`), uses the
  Nullstellensatz there and descends finite dimension along the faithfully flat extension `K / k`.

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

/-- A univariate polynomial vanishes at the class of `x` modulo `I` exactly when its value at `x`
lies in `I`. -/
@[simp]
theorem Quotient.aeval_mk_eq_zero_iff {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    (I : Ideal A) [I.IsTwoSided] (x : A) (p : Polynomial R) :
    Polynomial.aeval (Ideal.Quotient.mk I x) p = 0 ↔ Polynomial.aeval x p ∈ I := by
  rw [← Ideal.Quotient.mkₐ_eq_mk R, Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]

section Finiteness

open MvPolynomial
open scoped TensorProduct

section CommRing

variable {σ R : Type*} [CommRing R]

/-- If the quotient by `I` is a finite `R`-module, every variable satisfies a monic univariate
polynomial modulo `I`, since its class is integral over `R`. -/
theorem exists_monic_aeval_X_mem_of_finite (I : Ideal (MvPolynomial σ R))
    [Module.Finite R (MvPolynomial σ R ⧸ I)] (i : σ) :
    ∃ p : Polynomial R, p.Monic ∧ Polynomial.aeval (X i : MvPolynomial σ R) p ∈ I := by
  obtain ⟨p, hp, hpI⟩ := Algebra.IsIntegral.isIntegral (R := R) (Ideal.Quotient.mk I (X i))
  rw [← Polynomial.aeval_def, Quotient.aeval_mk_eq_zero_iff] at hpI
  exact ⟨p, hp, hpI⟩

/-- For finitely many variables, the quotient by `I` is a finite `R`-module exactly when every
variable satisfies a monic univariate polynomial modulo `I`. -/
theorem finite_quotient_iff_forall_exists_monic_aeval_X_mem [Finite σ]
    (I : Ideal (MvPolynomial σ R)) :
    Module.Finite R (MvPolynomial σ R ⧸ I) ↔
      ∀ i, ∃ p : Polynomial R, p.Monic ∧ Polynomial.aeval (X i : MvPolynomial σ R) p ∈ I := by
  refine ⟨fun _ ↦ exists_monic_aeval_X_mem_of_finite I, fun h ↦ ?_⟩
  have hint (i : σ) : IsIntegral R (Ideal.Quotient.mk I (X i)) := by
    obtain ⟨p, hp, hpI⟩ := h i
    refine ⟨p, hp, ?_⟩
    rw [← Polynomial.aeval_def, Quotient.aeval_mk_eq_zero_iff]
    exact hpI
  have := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _)
    (Set.forall_mem_range.mpr hint)
  rw [Ideal.adjoin_range_quotient_mk_X_eq_top] at this
  exact Module.Finite.equiv Subalgebra.topEquiv.toLinearEquiv

end CommRing

variable {σ k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A zero-dimensional ideal has finitely many points over every field extension `K/k`: its
points are `k`-algebra maps from the finite-dimensional quotient to `K`, and Mathlib's
`Finite.algHom` shows that there are finitely many of these, since distinct ones are linearly
independent (Dedekind independence). -/
theorem finite_zeroLocus (I : Ideal (MvPolynomial σ k)) [Module.Finite k (MvPolynomial σ k ⧸ I)] :
    (zeroLocus K I).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (zeroLocusEquivAlgHom I).symm)

/-- If the quotient by `I` is finite-dimensional, every variable satisfies a nonzero univariate
polynomial modulo `I`. -/
theorem exists_aeval_X_mem_of_finite (I : Ideal (MvPolynomial σ k))
    [Module.Finite k (MvPolynomial σ k ⧸ I)] (i : σ) :
    ∃ p : Polynomial k, p ≠ 0 ∧ Polynomial.aeval (X i : MvPolynomial σ k) p ∈ I :=
  let ⟨p, hp, hpI⟩ := exists_monic_aeval_X_mem_of_finite I i
  ⟨p, hp.ne_zero, hpI⟩

/-- For finitely many variables, the quotient by `I` is finite-dimensional exactly when every
variable satisfies a nonzero univariate polynomial modulo `I`. -/
theorem finite_quotient_iff_forall_exists_aeval_X_mem [Finite σ] (I : Ideal (MvPolynomial σ k)) :
    Module.Finite k (MvPolynomial σ k ⧸ I) ↔
      ∀ i, ∃ p : Polynomial k, p ≠ 0 ∧ Polynomial.aeval (X i : MvPolynomial σ k) p ∈ I := by
  refine ⟨fun _ ↦ exists_aeval_X_mem_of_finite I, fun h ↦ ?_⟩
  refine (finite_quotient_iff_forall_exists_monic_aeval_X_mem I).mpr fun i ↦ ?_
  -- Dividing by the leading coefficient makes the polynomial monic.
  obtain ⟨p, hp, hpI⟩ := h i
  refine ⟨p * Polynomial.C p.leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv hp, ?_⟩
  rw [map_mul]
  exact I.mul_mem_right _ hpI

/-- For finitely many variables and an algebraically closed field extension `K/k`, the quotient by
`I` is finite-dimensional exactly when `I` has finitely many points over `K`. -/
theorem finite_quotient_iff_finite_zeroLocus [Finite σ] [IsAlgClosed K]
    (I : Ideal (MvPolynomial σ k)) :
    Module.Finite k (MvPolynomial σ k ⧸ I) ↔ (zeroLocus K I).Finite := by
  refine ⟨fun _ ↦ finite_zeroLocus I, fun h ↦ ?_⟩
  obtain ⟨s, hs⟩ := h.exists_finset_coe
  -- Over `K`, the nodal polynomial `∏ₐ (X i - a i)` vanishes at every point, so by the
  -- Nullstellensatz a power of it lies in the extended ideal.
  have : Module.Finite K (MvPolynomial σ K ⧸ I.map (MvPolynomial.map (algebraMap k K))) := by
    refine (finite_quotient_iff_forall_exists_monic_aeval_X_mem _).mpr fun i ↦ ?_
    let q : Polynomial K := Lagrange.nodal s (fun a ↦ a i)
    have hq : Polynomial.aeval (X i : MvPolynomial σ K) q ∈
        vanishingIdeal K (zeroLocus K (I.map (MvPolynomial.map (algebraMap k K)))) := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [zeroLocus_map_algebraMap, ← hs, Finset.mem_coe] at hx
      rw [← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.coe_aeval_eq_eval]
      exact Lagrange.eval_nodal_at_node (v := fun a ↦ a i) hx
    rw [vanishingIdeal_zeroLocus_eq_radical] at hq
    obtain ⟨n, hn⟩ := hq
    exact ⟨q ^ n, (Lagrange.nodal_monic : q.Monic).pow n, by rwa [map_pow]⟩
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
