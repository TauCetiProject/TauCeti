/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime
import TauCeti.RingTheory.Invariant.Profinite.ValuationSubring

/-!
# Inertia groups and adic valuations

Let `R` be a Dedekind domain with fraction field `L`, and let a group `G` act compatibly on `R` and
`L` by ring automorphisms. An element of the inertia group of a height-one prime `v` of `R` acts
trivially on `R / v`, and hence on the `v`-integral elements of `L` modulo those of valuation less
than one (`ValuationSubring.IsCenteredAt.mem_inertia_iff`). This file deduces that an inertia
element cannot change the sign of an element whose valuation is attained by a fixed element, when
the residue characteristic is not two. This is how tame inertia acts on square roots.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.smul_eq_self_of_mem_inertia_of_valuation_eq`: if `2 ∉ v`,
  an inertia element that sends `x` to `x` or `-x` fixes `x`, provided it fixes an element with the
  same valuation as `x`.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R L G : Type*} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
  [IsFractionRing R L] [Group G] [MulSemiringAction G L] [MulSemiringAction G R]
  [SMulDistribClass G R L] {v : HeightOneSpectrum R} {σ : G}

/-- **Inertia fixes square roots of fixed valuation.** Let `v` be a prime with `2 ∉ v`, and let
`σ` be an element of its inertia group with `σ x = x` or `σ x = -x`. If `σ` fixes an element `c`
with the same `v`-adic valuation as `x`, then `σ` fixes `x`. -/
theorem smul_eq_self_of_mem_inertia_of_valuation_eq (h2 : (2 : R) ∉ v.asIdeal)
    (hσ : σ ∈ v.asIdeal.inertia G) {x c : L} (hx : σ • x = x ∨ σ • x = -x) (hc : σ • c = c)
    (hxc : v.valuation L x = v.valuation L c) : σ • x = x := by
  rcases eq_or_ne c 0 with rfl | hc0
  · obtain rfl : x = 0 := by simpa using hxc
    exact hc
  refine hx.resolve_right fun hneg ↦ ?_
  have hw : v.valuation L (x / c) = 1 := by
    rw [map_div₀, hxc, div_self ((Valuation.ne_zero_iff _).mpr hc0)]
  have hlt := (v.isCenteredAt_valuationSubring (K := L)).mem_inertia_iff.mp hσ (x / c)
    ((Valuation.mem_valuationSubring_iff _ _).mpr hw.le)
  have h2' : v.valuation L (2 : L) = 1 := by
    rw [← map_ofNat (algebraMap R L) 2]
    exact v.valuation_eq_one_iff_notMem.mpr h2
  rw [ValuationSubring.mem_nonunits_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one] at hlt
  -- The difference `σ (x / c) - x / c` is `-2 (x / c)`, which has valuation one.
  have hsub : σ • (x / c) - x / c = -(2 * (x / c)) := by
    rw [smul_div₀', hneg, hc]
    ring
  refine hlt.ne ?_
  rw [hsub, Valuation.map_neg, map_mul, h2', hw, mul_one]

end IsDedekindDomain.HeightOneSpectrum
