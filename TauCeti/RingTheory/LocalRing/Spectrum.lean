/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.KrullDimension.Zero
public import TauCeti.RingTheory.Depth.Basic

/-!
# The closed point of a local spectrum

The complement of the closed point of the spectrum of a local ring is dense exactly when the
ring has positive Krull dimension. In particular it is dense for a Noetherian local ring of
positive depth. Neither reducedness nor irreducibility is needed.

This supplies the density hypothesis for restricting finite étale covers to the complement of
the closed point. The corresponding open inclusion is dominant by
`AlgebraicGeometry.Opens.isDominant_ι`.

A set generating an ideal with maximal radical vanishes exactly at the closed point.

A local ring of dimension at most one (`Ring.DimensionLEOne`) whose spectrum has a point other
than the closed point is a domain (`PrimeSpectrum.isDomain_of_ne_closedPoint`).

## References

* The Stacks Project, Section 58.20 (0BM7), finite étale covers of punctured spectra.
-/

public section

open IsLocalRing

namespace TauCeti.IsLocalRing

variable {R : Type*}

/-- The complement of the closed point of a local spectrum is dense exactly when the ring has
positive Krull dimension. This holds even for commutative semirings, without Noetherianity or
reducedness. -/
theorem dense_compl_singleton_closedPoint_iff [CommSemiring R] [IsLocalRing R] :
    Dense ({closedPoint R}ᶜ : Set (PrimeSpectrum R)) ↔ 0 < ringKrullDim R := by
  rw [dense_compl_singleton_iff_not_open, ← not_le]
  apply not_congr
  constructor
  · intro h
    apply (Ring.krullDimLE_iff (n := 0)).mp
    rw [Ring.krullDimLE_zero_iff]
    intro p hp
    have heq : (⟨p, hp⟩ : PrimeSpectrum R) = closedPoint R :=
      Set.mem_singleton_iff.mp ((specializes_closedPoint _).mem_open h rfl)
    have hp_eq : p = maximalIdeal R := congrArg PrimeSpectrum.asIdeal heq
    rw [hp_eq]
    exact maximalIdeal.isMaximal R
  · intro hdim
    have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr hdim
    have := Ring.KrullDimLE.subsingleton_primeSpectrum R
    exact isOpen_discrete _

/-- Positive depth makes the complement of the closed point dense, including for nonreduced
Noetherian local rings. -/
theorem dense_compl_singleton_closedPoint_of_one_le_depth [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R]
    (hdepth : 1 ≤ depth (ModuleCat.of R R)) :
    Dense ({closedPoint R}ᶜ : Set (PrimeSpectrum R)) := by
  apply dense_compl_singleton_closedPoint_iff.mpr
  have hle : (depth (ModuleCat.of R R) : WithBot ℕ∞) ≤ ringKrullDim R := by
    simpa only [Module.supportDim_self_eq_ringKrullDim] using
      (depth_le_supportDim (R := R) (M := R))
  have hdim : (1 : WithBot ℕ∞) ≤ ringKrullDim R :=
    le_trans (by exact_mod_cast hdepth) hle
  exact lt_of_lt_of_le (by norm_num) hdim

/-- A set whose generated ideal has maximal radical vanishes exactly at the closed point. -/
theorem zeroLocus_eq_singleton_closedPoint [CommSemiring R] [IsLocalRing R] {s : Set R}
    (hs : (Ideal.span s).radical = maximalIdeal R) :
    PrimeSpectrum.zeroLocus s = {closedPoint R} := by
  rw [← PrimeSpectrum.zeroLocus_span, ← PrimeSpectrum.zeroLocus_radical, hs]
  exact PrimeSpectrum.zeroLocus_eq_singleton (maximalIdeal R)

/-- A local ring of Krull dimension at most one whose spectrum has a point other than the closed
point is a domain: that point is a prime ideal that is not maximal, hence the zero ideal. -/
theorem _root_.PrimeSpectrum.isDomain_of_ne_closedPoint [CommRing R] [IsLocalRing R]
    [Ring.DimensionLEOne R] {p : PrimeSpectrum R} (hp : p ≠ closedPoint R) : IsDomain R := by
  have hbot : p.asIdeal = ⊥ := by
    by_contra hne
    exact hp (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (p.isPrime.isMaximal hne)))
  have : (⊥ : Ideal R).IsPrime := hbot ▸ p.isPrime
  exact IsDomain.of_bot_isPrime R

end TauCeti.IsLocalRing
