/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FittingIdeal.ColengthDvd
public import TauCeti.Topology.Algebra.Valued.NormedValued

/-!
# The supremum of product colength bounds over a densely normed ultrametric field

For an element `a` of the ring of integers, the norms of admissible colength bounds for the
product submodule `(a) × 𝔪` have supremum `‖a‖`. For a square root of the residue prime
`ℓ` in an algebraic closure of a mixed-characteristic local field, the additive normalization
`ord(ℓ) = 1` gives the strict threshold `ord(z) > 1/2`.
-/

public section

open IsLocalRing Submodule
open scoped NormedField Valued

/-- In any presentation of the ring of integers of a densely normed ultrametric field, admissible
colength bounds for `(a) × 𝔪` have norms with supremum the norm of `a`. -/
theorem Valuation.Integers.isLUB_norm_colengthDvd_top_prod_span_maximalIdeal {K O : Type*}
    [DenselyNormedField K] [IsUltrametricDist K] [CommRing O]
    [IsLocalRing O] [Algebra O K] (hv : (NormedField.valuation (K := K)).Integers O) (a : O) :
    IsLUB ((fun z : O ↦ ‖algebraMap O K z‖) '' {z | (⊤ : Submodule O (O × O)).ColengthDvd
      (Submodule.prod (Ideal.span {a}) (maximalIdeal O)) z}) ‖algebraMap O K a‖ := by
  let := hv.hom_inj.isDomain
  let := ValuationRing.of_integers _ hv
  simp only [Ideal.colengthDvd_top_prod_iff_mem_mul, Ideal.mem_span_singleton_mul]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    simp only [map_mul, _root_.norm_mul]
    exact mul_le_of_le_one_right (_root_.norm_nonneg _) (hv.norm_algebraMap_lt_one_iff.mpr hc).le
  · intro b hb
    have hz : 0 ≤ b := by
      have := hb ⟨0, ⟨0, (maximalIdeal O).zero_mem, mul_zero a⟩, rfl⟩
      simpa using this
    by_contra! h
    have ha : 0 < ‖algebraMap O K a‖ := hz.trans_lt h
    obtain ⟨c, hc, hc'⟩ := NormedField.exists_lt_norm_lt K (div_nonneg hz ha.le)
      ((div_lt_one ha).2 h)
    obtain ⟨u, hu⟩ := hv.exists_of_le_one (r := c)
      (by simpa [← NNReal.coe_le_one] using hc'.le)
    have hum : u ∈ maximalIdeal O := hv.norm_algebraMap_lt_one_iff.mp (hu ▸ hc')
    have hle : ‖algebraMap O K (a * u)‖ ≤ b := hb ⟨a * u, ⟨u, hum, rfl⟩, rfl⟩
    exact ((div_lt_iff₀ ha).mp hc).not_ge
      (by simpa [map_mul, hu, _root_.norm_mul, mul_comm] using hle)

/-- In the integer subring of a densely normed ultrametric field the norms of the colength
bounds for `(a) × 𝓂[K]` have supremum `‖a‖`. -/
theorem Valued.integer.isLUB_norm_colengthDvd_top_prod_span_maximalIdeal {K : Type*}
    [DenselyNormedField K] [IsUltrametricDist K] (a : 𝒪[K]) :
    IsLUB ((fun z : 𝒪[K] ↦ ‖(z : K)‖) '' {z |
      (⊤ : Submodule 𝒪[K] (𝒪[K] × 𝒪[K])).ColengthDvd (Submodule.prod (Ideal.span {a}) 𝓂[K]) z})
      ‖(a : K)‖ :=
  Valuation.Integers.isLUB_norm_colengthDvd_top_prod_span_maximalIdeal
    (Valuation.integer.integers (NormedField.valuation (K := K))) a
