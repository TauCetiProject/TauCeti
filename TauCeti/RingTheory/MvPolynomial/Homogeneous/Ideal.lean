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

variable {k : Type*} [Field k] {I J : Ideal (MvPolynomial σ k)}

/-- Every irreducible component of a homogeneous cone contains the origin. -/
theorem le_idealOfVars_of_mem_minimalPrimes (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    (hJ : J ∈ I.minimalPrimes) : J ≤ idealOfVars σ k :=
  (hI.of_mem_minimalPrimes hJ).le_idealOfVars hJ.isPrime.ne_top

end Ideal.IsHomogeneous
