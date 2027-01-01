/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.Ideal.Nonunits
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.SInteger.Basic
import TauCeti.RingTheory.DedekindDomain.SelmerGroup

/-!
# Finite sets of elements are `S`-integral for almost all `S`

Every finite subset of the fraction field `K` of a Dedekind domain `R` lies in the `S`-integers
for all `S` containing a suitable finite set of places
(`Finset.exists_finset_forall_subset_integer`), since each element of `K` is integral away from
finitely many places (`IsDedekindDomain.HeightOneSpectrum.Support.finite`).

Applied to the inverse of a nonzero element, this shows that the element is a unit of the
`S`-integers for all such `S` (`IsDedekindDomain.exists_finset_forall_isUnit_algebraMap_integer`).
Likewise a nonzero element is a unit in the rings of integers `𝒪_v` of the completions at almost all
places `v` (`IsDedekindDomain.exists_finset_forall_isUnit_algebraMap_adicCompletionIntegers`).
-/

public section

namespace Finset

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Every finite set of elements of `K` lies in the `S`-integers for all `S` containing a suitable
finite set of places. -/
theorem exists_finset_forall_subset_integer (F : Finset K) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ S : Set (HeightOneSpectrum R), (S₀ : Set _) ⊆ S →
      (F : Set K) ⊆ S.integer K := by
  classical
  refine ⟨F.biUnion fun f ↦ (HeightOneSpectrum.Support.finite R f).toFinset, fun S hS f hf ↦ ?_⟩
  rw [SetLike.mem_coe, Set.mem_integer_iff]
  intro v hv
  by_contra h
  exact hv (hS (Finset.mem_biUnion.mpr ⟨f, hf, by simpa [HeightOneSpectrum.Support] using h⟩))

end Finset

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- An element of a ring `A` over which `K` is an algebra, for instance of a ring of integers of
`K`, whose image in `K` is nonzero becomes a unit in the `S`-integers for all `S` containing a
suitable finite set of places. -/
theorem exists_finset_forall_isUnit_algebraMap_integer {A : Type*} [CommSemiring A] [Algebra A K]
    {a : A} (ha : algebraMap A K a ≠ 0) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ S : Set (HeightOneSpectrum R), (S₀ : Set _) ⊆ S →
      ∀ [Algebra A (S.integer K)] [IsScalarTower A (S.integer K) K],
        IsUnit (algebraMap A (S.integer K) a) := by
  obtain ⟨S₀, hS₀⟩ := Finset.exists_finset_forall_subset_integer (R := R) {(algebraMap A K a)⁻¹}
  refine ⟨S₀, fun S hS _ _ ↦ ?_⟩
  have hcoe : (algebraMap A (S.integer K) a : K) = algebraMap A K a := by
    rw [← Subalgebra.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rw [Submonoid.isUnit_iff_of_ne_zero (hcoe ▸ ha), hcoe]
  exact hS₀ S hS (by simp)

/-- An element of a ring `A` over which `K` is an algebra, for instance of a ring of integers of
`K`, whose image in `K` is nonzero becomes a unit in the ring of integers of the completion of `K`
at all places outside a finite set. -/
theorem exists_finset_forall_isUnit_algebraMap_adicCompletionIntegers {A : Type*} [CommSemiring A]
    [Algebra A K] {a : A} (ha : algebraMap A K a ≠ 0) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ v ∉ S₀, ∀ [Algebra A (v.adicCompletionIntegers K)]
      [Algebra A (v.adicCompletion K)] [IsScalarTower A K (v.adicCompletion K)]
      [IsScalarTower A (v.adicCompletionIntegers K) (v.adicCompletion K)],
        IsUnit (algebraMap A (v.adicCompletionIntegers K) a) := by
  refine ⟨(HeightOneSpectrum.finite_setOfPred_valuation_ne_one (R := R) ha).toFinset,
    fun v hv _ _ _ _ ↦ ?_⟩
  rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
    ← ValuationSubring.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply A K, HeightOneSpectrum.valuedAdicCompletion_algebraMap]
  simpa using hv

end IsDedekindDomain
