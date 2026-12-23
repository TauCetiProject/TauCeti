/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.NoetherianSpace.ClosedPoints

/-!
# Zero loci of elements in rings of dimension at most one

In a commutative semiring `R` of Krull dimension at most one whose prime spectrum is a Noetherian
space, for instance a Noetherian ring, an element `a` lying in no minimal prime, for instance a
non-zero-divisor, lies in only finitely many prime ideals
(`TauCeti.finite_zeroLocus_singleton_of_forall_notMem_minimalPrimes`): every prime containing `a`
is not minimal, hence maximal, so the zero locus of `a` is a closed set of closed points of the
Noetherian space `Spec R`, and such a set is finite. Geometrically, on an affine Noetherian scheme
of dimension at most one the basic open subset defined by a non-zero-divisor has finite complement.
-/

public section

namespace TauCeti

variable {R : Type*} [CommSemiring R]

/-- **An element avoiding the minimal primes of a ring of dimension at most one vanishes at
finitely many primes.** In a commutative semiring of Krull dimension at most one whose prime
spectrum is a Noetherian space, for instance a Noetherian ring, the primes containing
an element `a` that lies in no minimal prime, for instance a non-zero-divisor, are finitely many:
they are maximal, so they form a closed set of closed points of the Noetherian space `Spec R`. -/
theorem finite_zeroLocus_singleton_of_forall_notMem_minimalPrimes
    [TopologicalSpace.NoetherianSpace (PrimeSpectrum R)]
    (hR : ringKrullDim R ≤ 1) {a : R} (ha : ∀ p ∈ minimalPrimes R, a ∉ p) :
    (PrimeSpectrum.zeroLocus {a}).Finite := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by exact_mod_cast hR)
  -- A prime containing `a` is not minimal, so it is maximal.
  have hmax (q : Ideal R) (hq : q.IsPrime) (haq : a ∈ q) : q.IsMaximal :=
    (Ring.krullDimLE_one_iff.mp this q hq).resolve_left fun hmin ↦ ha q hmin haq
  exact (PrimeSpectrum.isClosed_zeroLocus {a}).finite_of_subset_closedPoints fun p hp ↦
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mpr
      (hmax _ p.isPrime (Set.singleton_subset_iff.mp hp))

end TauCeti
