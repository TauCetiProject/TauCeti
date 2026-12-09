/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

/-!
# Projecting the integral vectors onto a set of places

Let `R` be a Dedekind domain with fraction field `K`, and let `Ôⁱ = piIntegralAdeles R K ι` be the
integral vectors of `𝔸_fⁱ`. For a set `T` of finite places, the projection `projectPlaces T` keeps
the components of a vector at the places of `T` and replaces the others by `0`, so it maps `Ôⁱ`
into itself.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.projectPlaces_mem_piIntegralAdeles`: projecting onto a set of
  places keeps the integral vectors integral.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*}

/-- Projecting onto a set of places keeps the integral vectors integral. -/
theorem projectPlaces_mem_piIntegralAdeles (T : Set (HeightOneSpectrum R))
    {x : ι → FiniteAdeleRing R K} (hx : x ∈ piIntegralAdeles R K ι) :
    projectPlaces T x ∈ piIntegralAdeles R K ι := by
  rw [mem_piIntegralAdeles] at hx ⊢
  intro i
  rw [projectPlaces_eq_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_mem (indicatorOne_mem_integralAdeles T) (hx i)

end IsDedekindDomain.FiniteAdeleRing
