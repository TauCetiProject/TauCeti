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
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Algebra.CentralSimple.Splitting
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.IsIntegral
import TauCeti.RingTheory.Semisimple.Trace.Reduced.Functorial
import TauCeti.RingTheory.Semisimple.Trace.Reduced.Integral

/-!
# The reduced trace as the trace of a matrix representation

Let `B` be a finite-dimensional semisimple algebra over a field `F`, and `L` an algebraically closed
field containing `F`. The reduced trace `TauCeti.Algebra.semisimpleReducedTrace F B` is the trace of
a homomorphism of `F`-algebras from `B` to matrices over `L`
(`TauCeti.Algebra.exists_algHom_trace_eq_semisimpleReducedTrace`). For a central simple algebra `A`
over a finite separable extension `Z` of `F` it is the block sum, over the embeddings `σ : Z → L`,
of the splittings `A → L ⊗[Z] A ≃ M_d(L)`, and its trace is
`∑ σ, σ (Trd_{A/Z}) = Tr_{Z/F} (Trd_{A/Z})`.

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

/-- A finite family of matrix representations has a block sum, whose trace is the sum of the
traces. -/
private theorem exists_algHom_trace_eq_sum {L ι : Type*} [CommRing L] [Algebra F L] [Fintype ι]
    {m : ι → ℕ} (φ : ∀ i, B →ₐ[F] Matrix (Fin (m i)) (Fin (m i)) L) :
    ∃ (k : ℕ) (ψ : B →ₐ[F] Matrix (Fin k) (Fin k) L), ∀ b, (ψ b).trace = ∑ i, (φ i b).trace := by
  classical
  let e := Fintype.equivFin (Σ i, Fin (m i))
  refine ⟨_, ((reindexAlgEquiv F L e).toAlgHom.comp
    (blockDiagonal'AlgHom (fun i ↦ Fin (m i)) F L)).comp (AlgHom.pi φ), fun b ↦ ?_⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, blockDiagonal'AlgHom_apply]
  exact (trace_reindex_self e _).trans (trace_blockDiagonal' _)

/-- The simple case of `exists_algHom_trace_eq_semisimpleReducedTrace`. -/
private theorem exists_algHom_trace_eq_of_isCentral (Z L : Type*) [Field Z] [Algebra F Z]
    [Algebra Z B] [IsScalarTower F Z B] [Algebra.IsCentral Z B] [IsSimpleRing B]
    [FiniteDimensional F Z] [FiniteDimensional Z B] [Field L] [IsAlgClosed L] [Algebra F L] :
    ∃ (m : ℕ) (φ : B →ₐ[F] Matrix (Fin m) (Fin m) L),
      ∀ b, (φ b).trace = algebraMap F L (semisimpleReducedTrace F B b) := by
  by_cases hdeg : (deg Z B : F) = 0
  · -- The definition of the reduced trace inverts the degree, so here it is zero.
    obtain ⟨k, ψ, hψ⟩ := exists_algHom_trace_eq_sum (B := B) (L := L) (ι := Empty) (F := F)
      (m := nofun) nofun
    exact ⟨k, ψ, fun b ↦ by
      rw [hψ, semisimpleReducedTrace_eq_inv_deg_mul_trace_of_isScalarTower Z, hdeg]; simp⟩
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
    obtain ⟨k, ψ, hψ⟩ := exists_algHom_trace_eq_sum φ
    exact ⟨k, ψ, fun b ↦ by simp_rw [hψ, hφ, trace_eq_sum_embeddings]⟩
  · obtain ⟨k, ψ, hψ⟩ := exists_algHom_trace_eq_sum (B := B) (L := L) (ι := Empty) (F := F)
      (m := nofun) nofun
    exact ⟨k, ψ, fun b ↦ by
      rw [hψ, Algebra.trace_eq_zero_of_not_isSeparable hsep]; simp⟩

/-- **The reduced trace is the trace of a matrix representation.** Let `B` be a finite-dimensional
semisimple algebra over a field `F` and `L` an algebraically closed field containing `F`. Some
homomorphism of `F`-algebras from `B` to a matrix algebra over `L` has trace the reduced trace of
`B`. -/
theorem exists_algHom_trace_eq_semisimpleReducedTrace [FiniteDimensional F B] [IsSemisimpleRing B]
    (L : Type*) [Field L] [IsAlgClosed L] [Algebra F L] :
    ∃ (m : ℕ) (φ : B →ₐ[F] Matrix (Fin m) (Fin m) L),
      ∀ b, (φ b).trace = algebraMap F L (semisimpleReducedTrace F B b) := by
  obtain ⟨n, D, d, _, _, _, _, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite F B
  have key (i : Fin n) := by
    have := Subalgebra.finite_centerAlgebra_of_finite (R := F) (A := D i)
    exact exists_algHom_trace_eq_of_isCentral (F := F) (B := Matrix (Fin (d i)) (Fin (d i)) (D i))
      (Subalgebra.center F (D i)) L
  choose m φ hφ using key
  obtain ⟨k, ψ, hψ⟩ := exists_algHom_trace_eq_sum
    fun i ↦ (φ i).comp ((Pi.evalAlgHom F _ i).comp e.toAlgHom)
  refine ⟨k, ψ, fun b ↦ ?_⟩
  rw [hψ, ← semisimpleReducedTrace_algEquiv e, semisimpleReducedTrace_pi, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hφ i (e b i)

/-- The case of a prime ideal in `exists_mem_algebraMap_eq_semisimpleReducedTrace`. -/
private theorem exists_mem_algebraMap_eq_semisimpleReducedTrace_of_isPrime [FiniteDimensional F B]
    [IsSemisimpleRing B] {R : Type*} [CommRing R] [IsIntegrallyClosed R] [Algebra R F]
    [IsFractionRing R F] [Algebra R B] [IsScalarTower R F B] {P : Ideal R} [P.IsPrime] {b : B}
    {q : R[X]} (hq : q.Monic) (hqb : aeval b q = 0) (hqP : ∀ i ≠ q.natDegree, q.coeff i ∈ P) :
    ∃ t ∈ P, algebraMap R F t = semisimpleReducedTrace F B b := by
  let L := AlgebraicClosure F
  let O := integralClosure R L
  obtain ⟨m, φ, hφ⟩ := exists_algHom_trace_eq_semisimpleReducedTrace (F := F) (B := B) L
  have hinj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective R F)
  have hinjO : Function.Injective (algebraMap R O) := by
    refine .of_comp (f := algebraMap O L) ?_
    rwa [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
  -- A prime `Q` of the integral closure `O` of `R` in `L` lying over `P`.
  obtain ⟨Q, -, _, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal O) <| by
    intro x hx
    rw [Ideal.mem_under, Ideal.mem_bot, map_eq_zero_iff _ hinjO] at hx
    exact hx ▸ P.zero_mem
  -- The eigenvalues of `φ b` are roots of `q`, so they lie in `Q`, and so does their sum.
  have hroot (μ : L) (hμ : μ ∈ (φ b).charpoly.roots) : ∃ y ∈ Q, algebraMap O L y = μ := by
    have hφq : aeval (φ b) q = 0 := by
      have := aeval_algHom_apply (φ.restrictScalars R) b q
      rwa [hqb, map_zero, AlgHom.restrictScalars_apply] at this
    have hμq : aeval μ q = 0 :=
      Matrix.aeval_eq_zero_of_isRoot_charpoly hφq (isRoot_of_mem_roots hμ)
    let y : O := ⟨μ, q, hq, hμq⟩
    have hy : aeval y q = 0 := Subtype.val_injective <| by
      rw [← Subalgebra.val_apply, ← aeval_algHom_apply]
      exact hμq
    have hqP' : q.IsWeaklyEisensteinAt P := ⟨fun {i} hi ↦ hqP i hi.ne⟩
    have hle : P.map (algebraMap R O) ≤ Q := Ideal.map_le_iff_le_comap.mpr hQP.ge
    exact ⟨y, Ideal.IsPrime.mem_of_pow_mem ‹_› _ <| hle <|
      hqP'.pow_natDegree_le_of_aeval_zero_of_monic_mem_map hy hq _ le_rfl, rfl⟩
  have hsum : ∃ y ∈ Q, algebraMap O L y = (φ b).trace := by
    rw [Matrix.trace_eq_sum_roots_charpoly]
    refine Multiset.sum_induction (fun μ ↦ ∃ y ∈ Q, algebraMap O L y = μ) _ ?_
      ⟨0, Q.zero_mem, map_zero _⟩ hroot
    rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨y + z, Q.add_mem hy hz, map_add _ _ _⟩
  obtain ⟨y, hy, hyb⟩ := hsum
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp <|
    isIntegral_semisimpleReducedTrace (F := F) (B := B) (b := b) ⟨q, hq, hqb⟩
  refine ⟨t, ?_, ht⟩
  rw [← hQP, Ideal.mem_under]
  convert hy
  refine Subtype.val_injective ?_
  rw [hφ, ← ht] at hyb
  exact hyb.symm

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
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp <|
    isIntegral_semisimpleReducedTrace (F := F) (B := B) (b := b) ⟨q, hq, hqb⟩
  refine ⟨t, ?_, ht⟩
  rw [← hI.radical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨hIP, _⟩
  obtain ⟨t', ht', h⟩ := exists_mem_algebraMap_eq_semisimpleReducedTrace_of_isPrime (F := F)
    (P := P) hq hqb fun i hi ↦ hIP (hqI i hi)
  rwa [← IsFractionRing.injective R F (h.trans ht.symm)]

end TauCeti.Algebra
