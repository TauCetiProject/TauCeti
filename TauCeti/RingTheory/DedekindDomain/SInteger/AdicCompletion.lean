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
integral model `𝓗` over the `S`-integers. The algebra structure on the type `𝒪_v` itself, which
depends on the proof of `v ∉ S` and is not an instance, is
`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersAlgebra`.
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

/-- For a place `v ∉ S`, the ring of integers `𝒪_v` of the completion `K_v` is an algebra over the
`S`-integers `S.integer K`. This is not an instance, since it depends on the proof of `v ∉ S`. -/
noncomputable abbrev adicCompletionIntegersAlgebra (v : HeightOneSpectrum R)
    {S : Set (HeightOneSpectrum R)} (hv : v ∉ S) :
    Algebra (S.integer K) (v.adicCompletionIntegers K) :=
  ((algebraMap (S.integer K) (v.adicCompletion K)).codRestrict (v.adicCompletionIntegers K)
    fun x ↦ (v.mem_adicCompletionIntegersSubalgebra K hv).1
      ((v.adicCompletionIntegersSubalgebra K hv).algebraMap_mem x)).toAlgebra

/-- The algebra structure of `𝒪_v` over the `S`-integers is compatible with that of `K_v`. -/
theorem isScalarTower_adicCompletionIntegersAlgebra (v : HeightOneSpectrum R)
    {S : Set (HeightOneSpectrum R)} (hv : v ∉ S) :
    letI := v.adicCompletionIntegersAlgebra K hv
    IsScalarTower (S.integer K) (v.adicCompletionIntegers K) (v.adicCompletion K) :=
  letI := v.adicCompletionIntegersAlgebra K hv
  .of_algebraMap_eq fun _ ↦ rfl

/-- The image of `𝒪_v` in `K_v`, as a subalgebra over the `S`-integers, is
`adicCompletionIntegersSubalgebra`. -/
theorem range_toAlgHom_adicCompletionIntegers (v : HeightOneSpectrum R)
    {S : Set (HeightOneSpectrum R)} (hv : v ∉ S)
    [Algebra (S.integer K) (v.adicCompletionIntegers K)]
    [IsScalarTower (S.integer K) (v.adicCompletionIntegers K) (v.adicCompletion K)] :
    (IsScalarTower.toAlgHom (S.integer K) (v.adicCompletionIntegers K)
      (v.adicCompletion K)).range = v.adicCompletionIntegersSubalgebra K hv := by
  ext x
  simp

end IsDedekindDomain.HeightOneSpectrum
