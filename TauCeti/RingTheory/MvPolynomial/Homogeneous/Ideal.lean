/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Homogeneous ideals and the origin

A proper homogeneous ideal over a semifield contains no polynomial with nonzero
constant term. Over a field, its minimal primes are homogeneous by
`Ideal.IsHomogeneous.of_mem_minimalPrimes`, so every irreducible component of
the corresponding affine cone contains the origin.

Changing the coefficients of a homogeneous ideal along a ring homomorphism gives a homogeneous
ideal (`Ideal.IsHomogeneous.map_mvPolynomialMap`).
-/

public section

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Ideal.IsHomogeneous

variable {σ : Type*}

/-- A proper homogeneous ideal over a semifield vanishes at the origin. -/
theorem le_idealOfVars {k : Type*} [Semifield k] {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (hne : I ≠ ⊤) :
    I ≤ idealOfVars σ k := by
  rw [← ker_constantCoeff]
  intro p hp
  rw [RingHom.mem_ker]
  by_contra h
  have hc := homogeneousComponent_mem_of_mem hI hp 0
  rw [homogeneousComponent_zero, ← constantCoeff_eq] at hc
  exact hne (I.eq_top_of_isUnit_mem hc ((isUnit_iff_ne_zero.mpr h).map C))

/-- Changing the coefficients of a homogeneous ideal gives a homogeneous ideal. -/
theorem map_mvPolynomialMap {R S : Type*} [CommSemiring R] [CommSemiring S]
    {I : Ideal (MvPolynomial σ R)} (hI : I.IsHomogeneous (homogeneousSubmodule σ R))
    (f : R →+* S) : (I.map (MvPolynomial.map f)).IsHomogeneous (homogeneousSubmodule σ S) := by
  obtain ⟨T, rfl⟩ := (Ideal.IsHomogeneous.iff_exists _ _).1 hI
  rw [Ideal.map_span]
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := x.property
  exact ⟨d, (mem_homogeneousSubmodule d _).2 (((mem_homogeneousSubmodule d _).1 hd).map f)⟩

variable {k : Type*} [Field k] {I J : Ideal (MvPolynomial σ k)}

/-- Every irreducible component of a homogeneous cone contains the origin. -/
theorem le_idealOfVars_of_mem_minimalPrimes (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    (hJ : J ∈ I.minimalPrimes) : J ≤ idealOfVars σ k :=
  (hI.of_mem_minimalPrimes hJ).le_idealOfVars hJ.isPrime.ne_top

end Ideal.IsHomogeneous
