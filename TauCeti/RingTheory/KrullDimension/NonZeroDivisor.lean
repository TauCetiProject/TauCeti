/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-!
# Non-zero-divisors in rings of dimension at most one

In a Noetherian ring `R` of Krull dimension at most one, a non-zero-divisor `a` lies in only
finitely many prime ideals (`TauCeti.finite_zeroLocus_singleton_of_mem_nonZeroDivisors`): the
quotient `R ⧸ (a)` has dimension at most `dim R - 1 ≤ 0`
(`ringKrullDim_quotient_succ_le_of_nonZeroDivisor`), so it is Artinian and has finitely many
primes. Geometrically, on an affine Noetherian scheme of dimension at most one the basic open
subset defined by a non-zero-divisor has finite complement.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- **A non-zero-divisor of a ring of dimension at most one vanishes at finitely many primes.** In
a Noetherian ring of Krull dimension at most one, the primes containing a non-zero-divisor `a` are
finitely many: `R ⧸ (a)` has dimension zero, so it is Artinian. -/
theorem finite_zeroLocus_singleton_of_mem_nonZeroDivisors [IsNoetherianRing R]
    (hR : ringKrullDim R ≤ 1) {a : R} (ha : a ∈ nonZeroDivisors R) :
    (PrimeSpectrum.zeroLocus {a}).Finite := by
  have : Ring.KrullDimLE 0 (R ⧸ Ideal.span {a}) := Ring.krullDimLE_iff.mpr <|
    ENat.WithBot.add_le_add_one_right_iff.mp
      (by simpa using (ringKrullDim_quotient_succ_le_of_nonZeroDivisor ha).trans hR)
  have := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero (R := R ⧸ Ideal.span {a})
  -- The primes containing `a` are those coming from the Artinian ring `R ⧸ (a)`.
  have := Set.finite_range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {a})))
  rwa [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
    PrimeSpectrum.zeroLocus_span] at this

end TauCeti
