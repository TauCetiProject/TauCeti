/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.SelmerGroup

/-!
# Integrality in the completions at almost all places

Let `R` be a Dedekind domain with fraction field `K`. A nonzero element of `K` has trivial valuation
at almost all height one primes `v` of `R`, so it is a unit in the ring of integers `𝒪_v` of the
completion `K_v` for almost all `v`. This file states that for elements of a ring `A` that acts
compatibly on `K` and on `𝒪_v`. The criterion at a single `v`, for elements of `R`, is
`IsDedekindDomain.HeightOneSpectrum.isUnit_algebraMap_adicCompletionIntegers_iff`.

## Main results

* `exists_finset_forall_isUnit_algebraMap_adicCompletionIntegers` (in the namespace
  `IsDedekindDomain.HeightOneSpectrum`): an element of a ring `A` with nonzero image in `K` maps to
  a unit of `𝒪_v` for all `v` outside a finite set for which `𝒪_v` is compatibly an `A`-algebra.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- An element of a ring `A` over which `K` is an algebra, for instance of a ring of integers of
`K`, whose image in `K` is nonzero becomes a unit in the ring of integers of the completion of `K`
at all places outside a finite set. -/
theorem exists_finset_forall_isUnit_algebraMap_adicCompletionIntegers {A : Type*} [CommSemiring A]
    [Algebra A K] {a : A} (ha : algebraMap A K a ≠ 0) :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ v ∉ S₀, ∀ [Algebra A (v.adicCompletionIntegers K)]
      [Algebra A (v.adicCompletion K)] [IsScalarTower A K (v.adicCompletion K)]
      [IsScalarTower A (v.adicCompletionIntegers K) (v.adicCompletion K)],
        IsUnit (algebraMap A (v.adicCompletionIntegers K) a) := by
  refine ⟨(finite_setOfPred_valuation_ne_one (R := R) ha).toFinset, fun v hv _ _ _ _ ↦ ?_⟩
  rw [adicCompletionIntegers.isUnit_iff_valued_eq_one, ← ValuationSubring.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A K,
    algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation']
  simpa using hv

end IsDedekindDomain.HeightOneSpectrum
