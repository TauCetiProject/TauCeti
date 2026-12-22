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
product submodule `(a) × 𝔪` have supremum `‖a‖`.
-/

public section

open IsLocalRing Submodule
open scoped NormedField Valued

/-- In any presentation of the ring of integers of a densely normed ultrametric field, admissible
colength bounds for `(a) × 𝔪` have norms with supremum the norm of `a`. -/
theorem Valuation.Integers.isLUB_norm_colengthDvd_top_prod_span_maximalIdeal {K O : Type*}
    [DenselyNormedField K] [IsUltrametricDist K] [CommRing O]
    [Algebra O K] (hv : (NormedField.valuation (K := K)).Integers O) (a : O) :
    let _ := hv.isDomain
    let _ := ValuationRing.of_integers _ hv
    IsLUB ((fun z : O ↦ ‖algebraMap O K z‖) '' {z | (⊤ : Submodule O (O × O)).ColengthDvd
      (Submodule.prod (Ideal.span {a}) (maximalIdeal O)) z}) ‖algebraMap O K a‖ := by
  intro _ _
  have hmem (x : O) : ‖algebraMap O K x‖ < 1 ↔ x ∈ maximalIdeal O := by
    simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using
      (hv.norm_algebraMap_lt_one_iff (x := x))
  have hunit : IsLUB ((fun x : O ↦ ‖algebraMap O K x‖) '' (maximalIdeal O : Set O)) 1 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ((hmem u).2 hu).le
    · intro b hb
      have hz : 0 ≤ b := by
        have h : ‖algebraMap O K 0‖ ≤ b := hb ⟨0, (maximalIdeal O).zero_mem, rfl⟩
        simpa using h
      by_contra! h
      obtain ⟨c, hbc, hc⟩ := NormedField.exists_lt_norm_lt K hz h
      obtain ⟨u, hu⟩ := hv.exists_of_le_one (r := c)
        (by simpa [← NNReal.coe_le_one] using hc.le)
      have hum : u ∈ maximalIdeal O := (hmem u).mp (hu ▸ hc)
      have hle : ‖algebraMap O K u‖ ≤ b := hb ⟨u, hum, rfl⟩
      exact hbc.not_ge (by simpa only [hu] using hle)
  have hset : {z | (⊤ : Submodule O (O × O)).ColengthDvd
      (Submodule.prod (Ideal.span {a}) (maximalIdeal O)) z} =
      (fun x : O ↦ a * x) '' (maximalIdeal O : Set O) := by
    ext z
    exact (Ideal.colengthDvd_top_prod_iff_mem_mul _ _ _).trans Ideal.mem_span_singleton_mul
  rw [hset]
  simpa only [Set.image_image, map_mul, _root_.norm_mul, mul_one] using
    (IsLUB.mul_left (_root_.norm_nonneg (algebraMap O K a)) hunit)

/-- In the integer subring of a densely normed ultrametric field the norms of the colength
bounds for `(a) × 𝓂[K]` have supremum `‖a‖`. -/
theorem Valued.integer.isLUB_norm_colengthDvd_top_prod_span_maximalIdeal {K : Type*}
    [DenselyNormedField K] [IsUltrametricDist K] (a : 𝒪[K]) :
    IsLUB ((fun z : 𝒪[K] ↦ ‖(z : K)‖) '' {z |
      (⊤ : Submodule 𝒪[K] (𝒪[K] × 𝒪[K])).ColengthDvd (Submodule.prod (Ideal.span {a}) 𝓂[K]) z})
      ‖(a : K)‖ :=
  Valuation.Integers.isLUB_norm_colengthDvd_top_prod_span_maximalIdeal
    (Valuation.integer.integers (NormedField.valuation (K := K))) a
