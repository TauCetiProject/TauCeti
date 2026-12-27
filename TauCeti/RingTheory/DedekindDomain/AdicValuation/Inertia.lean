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
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic

/-!
# Inertia groups and adic valuations

Let `R` be a Dedekind domain with fraction field `L`, and let a group `G` act compatibly on `R` and
`L` by ring automorphisms. The inertia group of a height-one prime `v` of `R` is contained in the
inertia group of the valuation subring of `v` in `L`
(`ValuationSubring.IsCenteredAt.mem_inertia_iff`), which fixes every unit whose `N`-th power it
fixes, if `N` is prime to `v` (`ValuationSubring.smul_eq_of_mem_inertiaGroup_of_smul_pow_eq`). This
file extends the last statement from units to all elements of `L` whose valuation is attained by a
fixed element. For `N = 2` this is how tame inertia acts on square roots.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.smul_eq_self_of_mem_inertia_of_smul_pow_eq`: if `N ∉ v`,
  an inertia element that fixes `x ^ N` fixes `x`, provided it fixes an element with the same
  valuation as `x`.
-/

public section

open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

variable {R L G : Type*} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
  [IsFractionRing R L] [Group G] [MulSemiringAction G L] [MulSemiringAction G R]
  [SMulDistribClass G R L] {v : HeightOneSpectrum R} {σ : G}

/-- **Inertia fixes Kummer roots of fixed valuation.** Let `v` be a prime with `N ∉ v`, and let
`σ` be an element of its inertia group that fixes `x ^ N`. If `σ` fixes an element `c` with the
same `v`-adic valuation as `x`, then `σ` fixes `x`. -/
theorem smul_eq_self_of_mem_inertia_of_smul_pow_eq {N : ℕ} (hN : (N : R) ∉ v.asIdeal)
    (hσ : σ ∈ v.asIdeal.inertia G) {x c : L} (hx : σ • x ^ N = x ^ N) (hc : σ • c = c)
    (hxc : v.valuation L x = v.valuation L c) : σ • x = x := by
  rcases eq_or_ne c 0 with rfl | hc0
  · obtain rfl : x = 0 := by simpa using hxc
    exact hc
  let A := (v.valuation L).valuationSubring
  have hA : A.IsCenteredAt v.asIdeal := v.isCenteredAt_valuationSubring
  have hσ1 : ∀ y ∈ A, σ • y - y ^ 1 ∈ A.nonunits := by
    simpa only [pow_one] using hA.mem_inertia_iff.mp hσ
  have hσA : σ ∈ A.inertiaGroup G :=
    (A.mem_inertiaGroup_iff G).mpr <| (A.isFrob_iff G).mpr
      ⟨(A.mem_decompositionGroup_iff G).mpr <| MulAction.mem_stabilizer_iff.mp <|
        hA.mem_stabilizer_of_forall_smul_sub_pow_mem_nonunits hσ1, hσ1⟩
  -- The quotient `x / c` is a unit at `v`, and `σ` fixes its `N`-th power.
  have hu : A.valuation (x / c) = 1 := by
    rw [← (Valuation.isEquiv_valuation_valuationSubring _).eq_one_iff_eq_one, map_div₀, hxc,
      div_self ((Valuation.ne_zero_iff _).mpr hc0)]
  have hfix := ValuationSubring.smul_eq_of_mem_inertiaGroup_of_smul_pow_eq G A hσA
    ((hA.valuation_natCast_eq_one_iff N).mpr hN) hu
    (by rw [div_pow, smul_div₀', hx, smul_pow', hc])
  rwa [smul_div₀', hc, div_left_inj₀ hc0] at hfix

end IsDedekindDomain.HeightOneSpectrum
