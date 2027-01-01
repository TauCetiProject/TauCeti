/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.Semisimple.Trace.Reduced
import Mathlib.Algebra.Central.Matrix
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Algebra.CentralSimple.Splitting
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.IsIntegral
import TauCeti.LinearAlgebra.Matrix.Trace.Realization
import TauCeti.RingTheory.Ideal.IntegralClosure.IntegralExtension
import TauCeti.RingTheory.Semisimple.Trace.Reduced.Functorial
import TauCeti.RingTheory.Semisimple.Trace.Reduced.Integral

/-!
# The reduced trace as the trace of a matrix representation

Let `B` be a finite-dimensional semisimple algebra over a field `F`, and `L` an algebraically closed
field containing `F`. The reduced trace `TauCeti.Algebra.semisimpleReducedTrace F B` is the trace of
a homomorphism of `F`-algebras from `B` to matrices over `L`
(`TauCeti.Algebra.exists_algHom_trace_eq_semisimpleReducedTrace`). For a central simple algebra `A`
over a finite separable extension `Z` of `F`, whose degree is nonzero in `F`, it is the block sum,
over the embeddings `σ : Z → L`, of the splittings `A → L ⊗[Z] A ≃ M_d(L)`, and its trace is
`∑ σ, σ (Trd_{A/Z}) = Tr_{Z/F} (Trd_{A/Z})`. On a simple factor whose degree is zero in `F`, or
whose centre is inseparable over `F`, the function `semisimpleReducedTrace` is zero, and the
representation is the zero-dimensional one.

Hence the reduced trace of `b` is a sum of eigenvalues, and every polynomial killing `b` vanishes at
them. Let `F` be the fraction field of an integrally closed domain `R`, and `I` a radical ideal of
`R`. If `b` is a root of a monic polynomial over `R` whose non-leading coefficients lie in `I`, then
the reduced trace of `b` lies in `I`
(`TauCeti.Algebra.exists_mem_algebraMap_eq_semisimpleReducedTrace`). This is how elements of an
order which are nilpotent modulo a prime are seen to have reduced trace in the prime.

## References

* I. Reiner, *Maximal Orders*, §9.
-/

public section

open Matrix Module Polynomial
open scoped TensorProduct

namespace TauCeti.Algebra

variable {F B : Type*} [Field F] [Ring B] [Algebra F B]

/-- The simple case of `exists_algHom_trace_eq_semisimpleReducedTrace`. -/
private theorem exists_algHom_trace_eq_of_isCentral (Z L : Type*) [Field Z] [Algebra F Z]
    [Algebra Z B] [IsScalarTower F Z B] [Algebra.IsCentral Z B] [IsSimpleRing B]
    [FiniteDimensional F Z] [FiniteDimensional Z B] [Field L] [IsAlgClosed L] [Algebra F L] :
    ∃ (m : ℕ) (φ : B →ₐ[F] Matrix (Fin m) (Fin m) L),
      ∀ b, (φ b).trace = algebraMap F L (semisimpleReducedTrace F B b) := by
  -- The representation on the zero module has trace zero.
  let ψ₀ : B →ₐ[F] Matrix (Fin 0) (Fin 0) L :=
    AlgHom.ofLinearMap 0 (Subsingleton.elim _ _) fun _ _ ↦ Subsingleton.elim _ _
  by_cases hdeg : (deg Z B : F) = 0
  · -- The definition of the reduced trace inverts the degree, so here it is zero.
    exact ⟨0, ψ₀, fun b ↦ by
      rw [trace_eq_zero_of_isEmpty,
        semisimpleReducedTrace_eq_inv_deg_mul_trace_of_isScalarTower Z, hdeg]
      simp⟩
  simp_rw [semisimpleReducedTrace_eq_trace_reducedTrace_of_ne_zero Z hdeg]
  by_cases hsep : Algebra.IsSeparable F Z
  · -- Every embedding `σ` of `Z` in `L` gives a splitting of `B`, whose trace is `σ (Trd b)`.
    have key (σ : Z →ₐ[F] L) : ∃ φ : B →ₐ[F] Matrix (Fin (deg Z B)) (Fin (deg Z B)) L,
        ∀ b, (φ b).trace = σ (reducedTrace Z B b) := by
      let : Algebra Z L := σ.toAlgebra
      have : IsScalarTower F Z L := .of_algebraMap_eq fun r ↦ (σ.commutes r).symm
      obtain ⟨e⟩ := (isSplittingField_of_isSepClosed Z B L).nonempty_algEquiv_matrix_deg
      exact ⟨(e.toAlgHom.restrictScalars F).comp
        ((Algebra.TensorProduct.includeRight : B →ₐ[Z] L ⊗[Z] B).restrictScalars F),
        fun b ↦ (algebraMap_reducedTrace e b).symm⟩
    choose φ hφ using key
    obtain ⟨ψ, hψ⟩ := exists_algHom_trace_eq_sum (Fintype.card_fin _) φ
    exact ⟨_, ψ, fun b ↦ by simp_rw [hψ, hφ, trace_eq_sum_embeddings]⟩
  · exact ⟨0, ψ₀, fun b ↦ by
      rw [trace_eq_zero_of_isEmpty, Algebra.trace_eq_zero_of_not_isSeparable hsep]; simp⟩

/-- **The reduced trace is the trace of a matrix representation.** Let `B` be a finite-dimensional
semisimple algebra over a field `F` and `L` an algebraically closed field containing `F`. Some
homomorphism of `F`-algebras from `B` to a matrix algebra over `L` has trace
`TauCeti.Algebra.semisimpleReducedTrace F B`. This is the reduced trace on the simple factors of `B`
whose degree is nonzero in `F`, composed with the trace of the centre over `F`; the simple factors
whose degree is zero in `F`, or whose centre is inseparable over `F`, contribute zero. -/
theorem exists_algHom_trace_eq_semisimpleReducedTrace [FiniteDimensional F B] [IsSemisimpleRing B]
    (L : Type*) [Field L] [IsAlgClosed L] [Algebra F L] :
    ∃ (m : ℕ) (φ : B →ₐ[F] Matrix (Fin m) (Fin m) L),
      ∀ b, (φ b).trace = algebraMap F L (semisimpleReducedTrace F B b) := by
  obtain ⟨n, D, d, _, _, _, _, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite F B
  have key (i : Fin n) :
      ∃ (m : ℕ) (φ : Matrix (Fin (d i)) (Fin (d i)) (D i) →ₐ[F] Matrix (Fin m) (Fin m) L),
        ∀ b, (φ b).trace = algebraMap F L (semisimpleReducedTrace F _ b) := by
    have := Subalgebra.finite_centerAlgebra_of_finite (R := F) (A := D i)
    exact exists_algHom_trace_eq_of_isCentral (Subalgebra.center F (D i)) L
  choose m φ hφ using key
  obtain ⟨ψ, hψ⟩ := exists_algHom_trace_eq_sum (Fintype.card_fin _)
    fun i ↦ (φ i).comp ((Pi.evalAlgHom F _ i).comp e.toAlgHom)
  refine ⟨_, ψ, fun b ↦ ?_⟩
  rw [hψ, ← semisimpleReducedTrace_algEquiv e, semisimpleReducedTrace_pi, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hφ i (e b i)

/-- **The reduced trace of an element integral over an ideal.** Let `R` be an integrally closed
domain with fraction field `F`, and `B` a finite-dimensional semisimple `F`-algebra. If `b : B` is a
root of a monic polynomial over `R` whose non-leading coefficients lie in a radical ideal `I`, then
the reduced trace of `b` lies in `I`. -/
theorem exists_mem_algebraMap_eq_semisimpleReducedTrace [FiniteDimensional F B]
    [IsSemisimpleRing B] {R : Type*} [CommRing R] [IsIntegrallyClosed R] [Algebra R F]
    [IsFractionRing R F] [Algebra R B] [IsScalarTower R F B] {I : Ideal R} (hI : I.IsRadical)
    {b : B} {q : R[X]} (hq : q.Monic) (hqb : aeval b q = 0)
    (hqI : ∀ i ≠ q.natDegree, q.coeff i ∈ I) :
    ∃ t ∈ I, algebraMap R F t = semisimpleReducedTrace F B b := by
  let L := AlgebraicClosure F
  let O := integralClosure R L
  let J : Ideal O := (I.map (algebraMap R O)).radical
  obtain ⟨m, φ, hφ⟩ := exists_algHom_trace_eq_semisimpleReducedTrace (F := F) (B := B) L
  have hφq : aeval (φ b) q = 0 := by
    have := aeval_algHom_apply (φ.restrictScalars R) b q
    rwa [hqb, map_zero, AlgHom.restrictScalars_apply] at this
  -- The eigenvalues of `φ b` are roots of `q`, so they lie in `J = √(I O)`, and so does their sum.
  have hroot : ∀ μ ∈ (φ b).charpoly.roots,
      μ ∈ J.toAddSubmonoid.map (algebraMap O L).toAddMonoidHom := fun μ hμ ↦ by
    have hμq : aeval μ q = 0 :=
      Matrix.aeval_eq_zero_of_isRoot_charpoly hφq (isRoot_of_mem_roots hμ)
    let y : O := ⟨μ, q, hq, hμq⟩
    have hy : aeval y q = 0 := Subtype.val_injective <| by
      rw [← Subalgebra.aeval_coe, hμq, ZeroMemClass.coe_zero]
    have hqI' : q.IsWeaklyEisensteinAt I := ⟨fun {i} hi ↦ hqI i hi.ne⟩
    exact ⟨y, Ideal.mem_radical_of_pow_mem <| Ideal.le_radical <|
      hqI'.pow_natDegree_le_of_aeval_zero_of_monic_mem_map hy hq _ le_rfl, rfl⟩
  obtain ⟨y, hy, hyb⟩ := AddSubmonoid.multiset_sum_mem _ _ hroot
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp <|
    isIntegral_semisimpleReducedTrace (F := F) (B := B) (b := b) ⟨q, hq, hqb⟩
  have hty : algebraMap R O t = y := by
    refine FaithfulSMul.algebraMap_injective O L ?_
    rw [← IsScalarTower.algebraMap_apply R O L, IsScalarTower.algebraMap_apply R F L, ht, ← hφ,
      Matrix.trace_eq_sum_roots_charpoly]
    exact hyb.symm
  have : FaithfulSMul R L := .trans R F L
  have : FaithfulSMul R O := .tower_bot R O L
  refine ⟨t, ?_, ht⟩
  rw [← hI.radical, ← Ideal.comap_radical_map_of_isIntegral (S := O), Ideal.mem_comap, hty]
  exact hy

end TauCeti.Algebra
