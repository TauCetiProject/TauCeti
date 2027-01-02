/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Order.Catenary
import TauCeti.RingTheory.Spectrum.Prime.Interval.Basic

/-!
# Valuations realizing immediate specializations

An adjacent pair of primes in an arbitrary ring can be tested by a valuation of rank
at most one. The interval ring of the pair is a one-dimensional local domain, so
`RingHom.exists_krullDimLE_one_injective_isLocalHom_comp` supplies a dominating valuation
domain of the required rank. This allows arc-covers to detect such pairs.
-/

public section

open PrimeSpectrum IsLocalRing

universe u

/-- An immediate specialization on a prime spectrum is the image of the generic and closed
points of a valuation domain of Krull dimension at most one. -/
theorem CovBy.exists_valuationRing_comap_eq {R : Type u} [CommRing R]
    {p q : PrimeSpectrum R} (h : p ⋖ q) :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V)
      (_ : Ring.KrullDimLE 1 V) (f : R →+* V),
      comap f ⊥ = p ∧ comap f (closedPoint V) = q := by
  have := p.isDomain_intervalRing q h.le
  have := isLocalRing_intervalRing h.le
  have : Ring.KrullDimLE 1 (IntervalRing p q) := by
    rw [Ring.krullDimLE_iff, ringKrullDim, Order.krullDim_eq_of_orderIso
      (p.intervalRingOrderIso q), h.krullDim_Icc, Nat.cast_one]
  obtain ⟨V, _, _, _, _, e, he, he'⟩ :=
    (RingHom.id (IntervalRing p q)).exists_krullDimLE_one_injective_isLocalHom_comp
      Function.injective_id
  rw [RingHom.comp_id] at he he'
  refine ⟨V, ‹_›, ‹_›, ‹_›, ‹_›, e.comp (algebraMap R (IntervalRing p q)), ?_, ?_⟩
  · apply PrimeSpectrum.ext
    rw [comap_comp_apply, comap_asIdeal, comap_asIdeal, asIdeal_bot,
      Ideal.comap_bot_of_injective e he]
    ext x
    rw [Ideal.mem_comap, Ideal.mem_bot, intervalRing_algebraMap_eq_zero_iff h.le]
  · rw [comap_comp_apply, comap_closedPoint]
    exact PrimeSpectrum.ext (p.under_maximalIdeal_intervalRing q)
