/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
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
* `IsDedekindDomain.HeightOneSpectrum.smul_eq_self_of_mem_inertia_of_dvd_log_valuation`: if `N ∉ v`,
  inertia in an extension `L / K` fixes the `N`-th roots of the elements of `K` whose order is
  divisible by `N` at the prime below `v`.
-/

public section

open WithZero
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

/-- **Inertia fixes roots of elements of divisible order.** Let `L / K` be an extension of fraction
fields of Dedekind domains, and `v` a prime with `N ∉ v` over a prime `u` of the base. If the order
of `b ∈ K` at `u` is divisible by `N`, then every element of the inertia group of `v` that acts
`K`-linearly fixes the `N`-th roots of `b` in `L`. -/
theorem smul_eq_self_of_mem_inertia_of_dvd_log_valuation {A K : Type*} [CommRing A]
    [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [Algebra A R] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] [IsScalarTower A R L] [SMulCommClass G K L]
    (u : HeightOneSpectrum A) [v.asIdeal.LiesOver u.asIdeal] {N : ℕ} (hN : (N : R) ∉ v.asIdeal)
    (hσ : σ ∈ v.asIdeal.inertia G) {x : L} {b : K} (hx : x ^ N = algebraMap K L b)
    (hb : (N : ℤ) ∣ log (u.valuation K b)) : σ • x = x := by
  have : FaithfulSMul A R := FaithfulSMul.of_field_isFractionRing A R K L
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  rcases eq_or_ne b 0 with rfl | hb0
  · obtain rfl : x = 0 := by simpa [hN0] using hx
    exact smul_zero σ
  obtain ⟨k, hk⟩ := hb
  obtain ⟨c, hc⟩ := u.valuation_surjective K (exp k)
  refine smul_eq_self_of_mem_inertia_of_smul_pow_eq hN hσ (by rw [hx, smul_algebraMap])
    (smul_algebraMap σ c) ?_
  -- The elements `c ^ N` and `b` of `K` have the same valuation at `u`, hence at `v`.
  have hcb : u.valuation K (c ^ N) = u.valuation K b := by
    rw [map_pow, hc, ← exp_nsmul, nsmul_eq_mul, ← hk, exp_log ((Valuation.ne_zero_iff _).mpr hb0)]
  refine (pow_left_inj₀ zero_le zero_le hN0).mp ?_
  calc v.valuation L x ^ N = v.valuation L (algebraMap K L b) := by rw [← map_pow, hx]
    _ = v.valuation L (algebraMap K L (c ^ N)) := by simp only [← valuation_liesOver L u v, hcb]
    _ = v.valuation L (algebraMap K L c) ^ N := by simp only [map_pow]

end IsDedekindDomain.HeightOneSpectrum
