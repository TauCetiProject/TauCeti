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

As a ring it is the ring of integers `v.adicCompletionIntegers K`
(`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersSubalgebraEquiv`), which is a discrete
valuation ring complete for its maximal ideal. The resulting algebra structure on
`v.adicCompletionIntegers K` is
`IsDedekindDomain.HeightOneSpectrum.algebraIntegerAdicCompletionIntegers`.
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

/-- The identification of `adicCompletionIntegersSubalgebra`, which is a subalgebra of `K_v` over
the `S`-integers, with the ring of integers `𝒪_v`, which is a valuation subring of `K_v`. -/
noncomputable def adicCompletionIntegersSubalgebraEquiv (v : HeightOneSpectrum R)
    {S : Set (HeightOneSpectrum R)} (hv : v ∉ S) :
    v.adicCompletionIntegersSubalgebra K hv ≃+* v.adicCompletionIntegers K :=
  RingEquiv.subsemiringCongr (s := (v.adicCompletionIntegersSubalgebra K hv).toSubsemiring)
    (t := (v.adicCompletionIntegers K).toSubring.toSubsemiring) rfl

/-- The identification of `adicCompletionIntegersSubalgebra` with `𝒪_v` does not change the
underlying element of `K_v`. -/
@[simp]
theorem coe_adicCompletionIntegersSubalgebraEquiv (v : HeightOneSpectrum R)
    {S : Set (HeightOneSpectrum R)} (hv : v ∉ S) (x : v.adicCompletionIntegersSubalgebra K hv) :
    (v.adicCompletionIntegersSubalgebraEquiv K hv x : v.adicCompletion K) = x :=
  (rfl)

/-- The inverse identification does not change the underlying element of `K_v` either. -/
@[simp]
theorem coe_adicCompletionIntegersSubalgebraEquiv_symm (v : HeightOneSpectrum R)
    {S : Set (HeightOneSpectrum R)} (hv : v ∉ S) (x : v.adicCompletionIntegers K) :
    ((v.adicCompletionIntegersSubalgebraEquiv K hv).symm x : v.adicCompletion K) = x :=
  (rfl)

/-- For a place `v ∉ S`, the ring of integers `𝒪_v` is an algebra over the `S`-integers. This is not
an instance, as it depends on the proof of `v ∉ S`. It is the only algebra structure compatible with
`K_v` (`isScalarTower_algebraIntegerAdicCompletionIntegers`). -/
noncomputable abbrev algebraIntegerAdicCompletionIntegers (v : HeightOneSpectrum R)
    {S : Set (HeightOneSpectrum R)} (hv : v ∉ S) :
    Algebra (S.integer K) (v.adicCompletionIntegers K) :=
  ((v.adicCompletionIntegersSubalgebraEquiv K hv).toRingHom.comp (algebraMap _ _)).toAlgebra

/-- The algebra structure of `𝒪_v` over the `S`-integers is compatible with that of `K_v`. -/
theorem isScalarTower_algebraIntegerAdicCompletionIntegers (v : HeightOneSpectrum R)
    {S : Set (HeightOneSpectrum R)} (hv : v ∉ S) :
    letI := v.algebraIntegerAdicCompletionIntegers K hv
    IsScalarTower (S.integer K) (v.adicCompletionIntegers K) (v.adicCompletion K) :=
  letI := v.algebraIntegerAdicCompletionIntegers K hv
  .of_algebraMap_eq fun x ↦ by simp [RingHom.algebraMap_toAlgebra]

end IsDedekindDomain.HeightOneSpectrum
