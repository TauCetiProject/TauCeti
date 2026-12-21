/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Prime kernels of algebra homomorphisms

An algebra homomorphism into a nontrivial semiring without zero divisors determines a point of the
prime spectrum of its commutative source algebra.
-/

public section

namespace AlgHom

variable {k A R : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]
  [Semiring R] [Algebra k R] [Nontrivial R] [NoZeroDivisors R]

/-- Associate to a homomorphism `φ : A →ₐ[k] R` from a commutative algebra into a nontrivial
semiring without zero divisors its prime kernel ideal in `PrimeSpectrum A`. -/
def kerPrimeSpectrum (φ : A →ₐ[k] R) : PrimeSpectrum A :=
  ⟨RingHom.ker (φ : A →+* R), RingHom.ker_isPrime (φ : A →+* R)⟩

/-- An element of `A` lies in `φ.kerPrimeSpectrum` if and only if `φ` vanishes on it. -/
@[simp]
theorem mem_kerPrimeSpectrum_asIdeal (φ : A →ₐ[k] R) (a : A) :
    a ∈ φ.kerPrimeSpectrum.asIdeal ↔ φ a = 0 := by
  simp only [AlgHom.kerPrimeSpectrum, RingHom.mem_ker, AlgHom.coe_toRingHom]

end AlgHom
