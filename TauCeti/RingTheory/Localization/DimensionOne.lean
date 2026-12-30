/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.KrullDimension.LocalRing

/-!
# Localizing a one-dimensional local domain

Inverting any multiplicative set of nonzero elements containing a nonunit gives the
fraction field. In particular, for a local extension of discrete valuation rings,
inverting the nonzero elements of the smaller ring already gives the fraction field
of the larger ring, even if a uniformizer becomes ramified.
-/

public section

open scoped nonZeroDivisors

/-- In a local domain of dimension at most one, localizing at a submonoid of nonzero
elements containing a nonunit is equivalent to taking the fraction field. -/
theorem Submonoid.isLocalization_iff_isFractionRing_of_ringKrullDim_le_one
    {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] (M : Submonoid R)
    (hdim : ringKrullDim R ≤ 1) (hM : M ≤ R⁰) (hu : ∃ x ∈ M, ¬ IsUnit x)
    (K : Type*) [CommSemiring K] [Algebra R K] : IsLocalization M K ↔ IsFractionRing R K := by
  obtain ⟨x, hx, hxu⟩ := hu
  refine IsLocalization.iff_of_le_of_exists_dvd _ _ hM fun y hy ↦ ?_
  by_cases hyu : IsUnit y
  · exact ⟨1, M.one_mem, hyu.dvd⟩
  have hrad := TauCeti.radical_span_singleton_eq_maximalIdeal_of_ringKrullDim_le_one hdim
    ((IsLocalRing.mem_maximalIdeal y).mpr hyu) (nonZeroDivisors.ne_zero hy)
  obtain ⟨n, hn⟩ := hrad.ge ((IsLocalRing.mem_maximalIdeal x).mpr hxu)
  exact ⟨x ^ n, M.pow_mem hx n, Ideal.mem_span_singleton.mp hn⟩
