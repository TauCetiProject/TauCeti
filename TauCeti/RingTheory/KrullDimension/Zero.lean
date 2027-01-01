/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.Topology.InductiveDimension.Classes
import TauCeti.RingTheory.Ideal.MinimalPrime.Localization

/-!
# Units and injective homomorphisms out of zero-dimensional rings

In a commutative ring `R` of Krull dimension at most zero, such as an Artinian ring, every prime
ideal is maximal and hence minimal. An element of a minimal prime is a zero divisor, so a
non-zero-divisor of `R` lies in no maximal ideal: the units of `R` are exactly its
non-zero-divisors (`TauCeti.isUnit_iff_mem_nonZeroDivisors_of_krullDimLE_zero`). This generalizes
Mathlib's `IsArtinianRing.isUnit_iff_mem_nonZeroDivisors`.

Let `g : R →+* S` be an injective ring homomorphism. An injective homomorphism reflects
non-zero-divisors, so when `R` is zero-dimensional it reflects units
(`TauCeti.isUnit_map_iff_of_injective_of_krullDimLE_zero`). A minimal prime of the source of an
injective homomorphism is the preimage of a prime of the target (Stacks 00FK), so when `R` is
zero-dimensional the induced map of prime spectra is surjective
(`PrimeSpectrum.comap_surjective_of_injective_of_krullDimLE_zero`). For a reduced Artinian ring
`R`, the finite product of its residue fields, this says that each of these fields embeds into a
residue field of `S`. No hypothesis on `S` is needed in either statement.

The principal ideal of any element is comaximal with its annihilator modulo the nilradical
(`TauCeti.span_singleton_sup_nilradical_colon_eq_top`). Over a ring this gives
`1 = u * a + c` with `c * a` nilpotent, providing the coefficient `c` for stable-range-one
shortening. The comaximality proof uses `Ideal.exists_mul_pow_mem_of_mem_minimalPrimes`. The
comaximality also shows that the basic open sets of the spectrum are closed
(`PrimeSpectrum.isClopen_basicOpen_of_krullDimLE_zero`), so the spectrum is totally separated.

For an ideal `I` with `A ⧸ I` zero-dimensional, for instance Artinian, every prime containing `I`
is minimal over `I` (`Ideal.mem_minimalPrimes_of_krullDimLE_zero_quotient`).

The unit and spectrum results apply to the induced map of total rings of fractions along an
injective ring homomorphism, when the source total ring of fractions is Artinian.
-/

public section

open scoped nonZeroDivisors

variable {R S : Type*} [CommRing R] [CommRing S] [Ring.KrullDimLE 0 R]

namespace TauCeti

/-- In a ring of Krull dimension at most zero, an element is a unit exactly when it is a
non-zero-divisor. -/
theorem isUnit_iff_mem_nonZeroDivisors_of_krullDimLE_zero {x : R} : IsUnit x ↔ x ∈ R⁰ := by
  refine ⟨IsUnit.mem_nonZeroDivisors, fun hx ↦ by_contra fun hu ↦ ?_⟩
  obtain ⟨m, hm, hxm⟩ := exists_max_ideal_of_mem_nonunits hu
  have := hm.isPrime
  exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hxm
    (Ideal.mem_minimalPrimes_of_krullDimLE_zero m) hx

/-- An injective ring homomorphism out of a ring of Krull dimension at most zero reflects units. -/
theorem isUnit_map_iff_of_injective_of_krullDimLE_zero {g : R →+* S}
    (hg : Function.Injective g) {x : R} : IsUnit (g x) ↔ IsUnit x :=
  ⟨fun hx ↦ isUnit_iff_mem_nonZeroDivisors_of_krullDimLE_zero.2 <|
    mem_nonZeroDivisors_of_injective hg hx.mem_nonZeroDivisors, fun hx ↦ hx.map g⟩

end TauCeti

/-- An injective ring homomorphism out of a ring of Krull dimension at most zero induces a
surjective map of prime spectra: every prime ideal of the source is the preimage of a prime ideal
of the target. -/
theorem PrimeSpectrum.comap_surjective_of_injective_of_krullDimLE_zero {g : R →+* S}
    (hg : Function.Injective g) : Function.Surjective (PrimeSpectrum.comap g) := fun p ↦ by
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective hg p.asIdeal
    (Ideal.mem_minimalPrimes_of_krullDimLE_zero p.asIdeal)
  exact ⟨⟨q, hq⟩, PrimeSpectrum.ext hqp⟩

namespace TauCeti

/-- In a commutative semiring of Krull dimension at most zero, the principal ideal of an element
is comaximal with its annihilator modulo the nilradical. -/
theorem span_singleton_sup_nilradical_colon_eq_top {A : Type*} [CommSemiring A]
    [Ring.KrullDimLE 0 A] (a : A) :
    Ideal.span {a} ⊔ (nilradical A).colon (Ideal.span {a}) = ⊤ := by
  by_contra h
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ h
  have hPrime := hP.isPrime
  have haP : a ∈ P := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))
  have hMin : P ∈ (⊥ : Ideal A).minimalPrimes :=
    Ideal.mem_minimalPrimes_of_krullDimLE_zero P
  obtain ⟨s, hs, k, hsk⟩ := Ideal.exists_mul_pow_mem_of_mem_minimalPrimes hMin haP
  have hsa : s * a ∈ nilradical A := by
    rw [nilradical_eq_sInf, Ideal.mem_sInf]
    intro Q hQ
    have hz : s * a ^ k ∈ Q := (bot_le : (⊥ : Ideal A) ≤ Q) hsk
    rcases hQ.mem_or_mem hz with h | h
    · exact Q.mul_mem_right _ h
    · exact Q.mul_mem_left _ (hQ.mem_of_pow_mem k h)
  exact hs (hle (Ideal.mem_sup_right (Ideal.mem_colon_span_singleton.mpr hsa)))

end TauCeti

/-- If `A ⧸ I` has Krull dimension zero, for instance if it is Artinian, every prime containing
`I` is minimal over `I`. -/
theorem Ideal.mem_minimalPrimes_of_krullDimLE_zero_quotient {A : Type*} [CommRing A]
    {I p : Ideal A} [Ring.KrullDimLE 0 (A ⧸ I)] [p.IsPrime] (hIp : I ≤ p) :
    p ∈ I.minimalPrimes := by
  have : (p.map (Ideal.Quotient.mk I)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hIp
  rw [Ideal.minimalPrimes_eq_comap]
  exact ⟨p.map (Ideal.Quotient.mk I), Ideal.mem_minimalPrimes_of_krullDimLE_zero _,
    Ideal.comap_map_mk hIp⟩

namespace PrimeSpectrum

variable {A : Type*} [CommSemiring A] [Ring.KrullDimLE 0 A]

/-- In the spectrum of a commutative semiring of Krull dimension at most zero, basic open sets are
closed. -/
theorem isClopen_basicOpen_of_krullDimLE_zero (a : A) :
    IsClopen (basicOpen a : Set (PrimeSpectrum A)) := by
  -- write `1 = b + c` with `b` a multiple of `a` and `c * a` nilpotent: then `a` vanishes exactly
  -- where `c` does not
  obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp
    ((Ideal.eq_top_iff_one _).mp (TauCeti.span_singleton_sup_nilradical_colon_eq_top a))
  have hca : c * a ∈ nilradical A := Ideal.mem_colon_span_singleton.mp hc
  suffices h : (basicOpen a : Set (PrimeSpectrum A))ᶜ = basicOpen c from
    ⟨isOpen_compl_iff.mp (h ▸ isOpen_basicOpen), isOpen_basicOpen⟩
  ext p
  simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_basicOpen, not_not]
  refine ⟨fun hap hcp ↦ p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ?_), fun hcp ↦ ?_⟩
  · exact hbc ▸ add_mem ((Ideal.span_singleton_le_iff_mem _).mpr hap hb) hcp
  · exact (p.isPrime.mem_or_mem (nilradical_le_prime p.asIdeal hca)).resolve_left hcp

/-- The spectrum of a commutative semiring of Krull dimension at most zero is totally separated. -/
instance totallySeparatedSpace_of_krullDimLE_zero : TotallySeparatedSpace (PrimeSpectrum A) :=
  have : ZeroDimensionalSpace (PrimeSpectrum A) :=
    .of_isTopologicalBasis (by
      rintro _ ⟨a, rfl⟩
      exact isClopen_basicOpen_of_krullDimLE_zero a) isTopologicalBasis_basic_opens
  inferInstance

end PrimeSpectrum
