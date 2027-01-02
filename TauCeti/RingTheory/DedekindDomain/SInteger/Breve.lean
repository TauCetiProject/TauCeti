/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Completion
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.SInteger.AdicCompletion
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation

/-!
# The integers of the completed unramified extension as an algebra over the `S`-integers

Let `R` be a Dedekind domain with finite quotients, `K` its fraction field, and `S` a set of
height-one primes of `R`. For a place `v ∉ S` let `Breve K_v` be the completion of the maximal
unramified extension of `K_v`. Every `S`-integer is integral at `v`, so the ring of integers
`𝒪[Breve K_v]` is an algebra over the `S`-integers, as `𝒪_v` is
(`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersSubalgebra`). It is the coefficient ring
of the points of an integral model over the `S`-integers on which the Frobenius of `Breve K_v` acts.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.breveIntegersSubalgebra`: the ring `𝒪[Breve K_v]`, for
  `v ∉ S`, as a subalgebra of `Breve K_v` over the `S`-integers.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.algebraMap_mem_integer_breve_iff`: an element of `K_v` lies in
  `𝒪_v` exactly when its image in `Breve K_v` is integral.
-/

public section

open TauCeti TauCeti.MaxUnramifiedCompletion ValuativeRel

namespace IsDedekindDomain.HeightOneSpectrum

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- An element of `K_v` lies in `𝒪_v` exactly when its image in `Breve K_v` is integral. -/
theorem algebraMap_mem_integer_breve_iff {v : HeightOneSpectrum R} {x : v.adicCompletion K} :
    algebraMap (v.adicCompletion K) (Breve (v.adicCompletion K)) x ∈
      𝒪[Breve (v.adicCompletion K)] ↔ x ∈ v.adicCompletionIntegers K := by
  rw [MaxUnramifiedCompletion.algebraMap_mem_integer_breve_iff, Valuation.mem_integer_iff,
    v.mem_adicCompletionIntegers_iff_valuation_le_one]

variable {S : Set (HeightOneSpectrum R)}

variable (K) in
/-- For `v ∉ S`, the ring of integers `𝒪[Breve K_v]` of the completed maximal unramified extension
of `K_v`, as a subalgebra over the `S`-integers. -/
noncomputable def breveIntegersSubalgebra (v : HeightOneSpectrum R) (hv : v ∉ S) :
    Subalgebra (S.integer K) (Breve (v.adicCompletion K)) where
  toSubsemiring := 𝒪[Breve (v.adicCompletion K)].toSubsemiring
  algebraMap_mem' x := by
    rw [IsScalarTower.algebraMap_apply (S.integer K) (v.adicCompletion K)]
    exact algebraMap_mem_integer_breve_iff.2 <|
      (v.mem_adicCompletionIntegersSubalgebra K hv).1 (Subalgebra.algebraMap_mem _ x)

@[simp]
theorem mem_breveIntegersSubalgebra (v : HeightOneSpectrum R) (hv : v ∉ S)
    {x : Breve (v.adicCompletion K)} :
    x ∈ v.breveIntegersSubalgebra K hv ↔ x ∈ 𝒪[Breve (v.adicCompletion K)] :=
  Iff.rfl

end IsDedekindDomain.HeightOneSpectrum
