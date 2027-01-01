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
# Localizing a one-dimensional local semiring

Inverting any multiplicative set of nonzerodivisors containing a nonunit gives the
total semiring of fractions. In particular, for a local extension of discrete valuation rings,
inverting the nonzero elements of the smaller ring already gives the fraction field
of the larger ring, even if a uniformizer becomes ramified.
-/

public section

open scoped nonZeroDivisors

/-- In a local semiring of dimension at most one, localizing at a submonoid of nonzerodivisors
containing a nonunit gives the total semiring of fractions. -/
theorem Submonoid.isLocalization_iff_isFractionRing_of_ringKrullDim_le_one
    {R : Type*} [CommSemiring R] [IsLocalRing R] (M : Submonoid R)
    (hdim : ringKrullDim R ≤ 1) (hM : M ≤ R⁰) (hu : ∃ x ∈ M, ¬ IsUnit x)
    (K : Type*) [CommSemiring K] [Algebra R K] : IsLocalization M K ↔ IsFractionRing R K := by
  obtain ⟨x, hx, hxu⟩ := hu
  refine IsLocalization.iff_of_le_of_exists_dvd _ _ hM fun y hy ↦ ?_
  obtain ⟨n, hn⟩ := TauCeti.IsLocalRing.exists_dvd_pow_of_ringKrullDim_le_one hdim hy
    ((IsLocalRing.mem_maximalIdeal x).mpr hxu)
  exact ⟨x ^ n, M.pow_mem hx n, hn⟩
