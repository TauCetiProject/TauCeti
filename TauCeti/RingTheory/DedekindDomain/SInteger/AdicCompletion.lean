/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# The ring of integers of a completion as an algebra over the `S`-integers

Let `R` be a Dedekind domain with fraction field `K` and `S` a set of height-one primes of `R`.
Every `S`-integer is integral at each place `v ∉ S`, so the ring of integers `𝒪_v` of the
completion `K_v` is an algebra over the `S`-integers `S.integer K`. This file records this as the
subalgebra `IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersSubalgebra` of `K_v` over
`S.integer K`. It is the coefficient ring of the integral points `Hom_{𝒪_{K,S}}(𝓗, 𝒪_v)` of an
integral model `𝓗` over the `S`-integers.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- For a place `v ∉ S`, the ring of integers `𝒪_v` of the completion `K_v`, as a subalgebra of
`K_v` over the `S`-integers `S.integer K`: an `S`-integer is integral at every place outside `S`. -/
noncomputable def adicCompletionIntegersSubalgebra (v : HeightOneSpectrum R)
    {S : Set (HeightOneSpectrum R)} (hv : v ∉ S) :
    Subalgebra (S.integer K) (v.adicCompletion K) where
  toSubsemiring := (v.adicCompletionIntegers K).toSubring.toSubsemiring
  algebraMap_mem' x := (algebraMap_mem_adicCompletionIntegers_iff v (x : K)).2 (x.property v hv)

/-- Membership in `adicCompletionIntegersSubalgebra` is membership in the ring of integers. -/
@[simp]
theorem mem_adicCompletionIntegersSubalgebra (v : HeightOneSpectrum R)
    {S : Set (HeightOneSpectrum R)} (hv : v ∉ S) {x : v.adicCompletion K} :
    x ∈ v.adicCompletionIntegersSubalgebra K hv ↔ x ∈ v.adicCompletionIntegers K :=
  Iff.rfl

end IsDedekindDomain.HeightOneSpectrum
