/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# Zero loci of elements in rings of dimension at most one

In a Noetherian ring `R` of Krull dimension at most one, an element `a` lying in no minimal prime,
for instance a non-zero-divisor, lies in only finitely many prime ideals
(`TauCeti.finite_zeroLocus_singleton_of_forall_notMem_minimalPrimes`): every prime containing `a`
is not minimal, hence maximal, hence minimal over `(a)`, and a Noetherian ring has finitely many
primes minimal over an ideal. Geometrically, on an affine Noetherian scheme of dimension at most
one the basic open subset defined by a non-zero-divisor has finite complement.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- **An element avoiding the minimal primes of a ring of dimension at most one vanishes at
finitely many primes.** In a Noetherian ring of Krull dimension at most one, the primes containing
an element `a` that lies in no minimal prime, for instance a non-zero-divisor, are finitely many:
they are maximal, so they are the primes minimal over `(a)`. -/
theorem finite_zeroLocus_singleton_of_forall_notMem_minimalPrimes [IsNoetherianRing R]
    (hR : ringKrullDim R ≤ 1) {a : R} (ha : ∀ p ∈ minimalPrimes R, a ∉ p) :
    (PrimeSpectrum.zeroLocus {a}).Finite := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by exact_mod_cast hR)
  -- A prime containing `a` is not minimal, so it is maximal.
  have hmax (q : Ideal R) (hq : q.IsPrime) (haq : a ∈ q) : q.IsMaximal :=
    (Ring.krullDimLE_one_iff.mp this q hq).resolve_left fun hmin ↦ ha q hmin haq
  refine ((Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {a})).preimage
    (fun _ _ _ _ ↦ PrimeSpectrum.ext)).subset fun p hp ↦ ?_
  have hap : a ∈ p.asIdeal := Set.singleton_subset_iff.mp hp
  exact ⟨⟨p.isPrime, (Ideal.span_singleton_le_iff_mem _).mpr hap⟩, fun q ⟨hq, hqa⟩ hqp ↦
    ((hmax q hq (hqa (Ideal.mem_span_singleton_self a))).eq_of_le p.isPrime.ne_top hqp).ge⟩

end TauCeti
