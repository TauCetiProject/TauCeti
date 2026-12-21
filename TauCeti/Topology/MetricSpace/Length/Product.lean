/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.Topology.MetricSpace.Length

/-!
# Geodesics in the `L^p` product

For `1 ≤ p ≤ ∞`, the `L^p` product `WithLp p (X × Y)` of two pseudometric spaces carries the
distance with `d ^ p = d_X ^ p + d_Y ^ p`, or `d = max d_X d_Y` if `p = ∞`. Pairs of geodesic
segments of the factors are geodesic segments of the product, so the product of two geodesic
spaces is a geodesic space.

## Main results

* `TauCeti.IsGeodesicSegment.withLp_prod`: a pair of geodesic segments is a geodesic segment of
  the `L^p` product.
* `TauCeti.instIsGeodesicSpaceWithLpProd`: the `L^p` product of two geodesic spaces is a geodesic
  space.
-/

public section

open WithLp
open scoped ENNReal

namespace TauCeti

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A pair of geodesic segments of the factors is a geodesic segment of the `L^p` product, for
`1 ≤ p ≤ ∞`. -/
theorem IsGeodesicSegment.withLp_prod {γ₁ : ℝ → X} {γ₂ : ℝ → Y} {x₁ y₁ : X} {x₂ y₂ : Y}
    (h₁ : IsGeodesicSegment γ₁ x₁ y₁) (h₂ : IsGeodesicSegment γ₂ x₂ y₂) :
    IsGeodesicSegment (fun t ↦ toLp p (γ₁ t, γ₂ t)) (toLp p (x₁, x₂)) (toLp p (y₁, y₂)) where
  source := by simp only [h₁.source, h₂.source]
  target := by simp only [h₁.target, h₂.target]
  dist_eq s hs t ht := by
    rcases eq_or_ne p ∞ with rfl | hp
    · simp only [prod_dist_eq_sup, toLp_fst, toLp_snd, h₁.dist_eq s hs t ht, h₂.dist_eq s hs t ht,
        mul_max_of_nonneg _ _ (abs_nonneg (s - t))]
    · have hp₀ : 0 < p.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
      simp only [prod_dist_eq_add hp₀, toLp_fst, toLp_snd, h₁.dist_eq s hs t ht,
        h₂.dist_eq s hs t ht]
      rw [Real.mul_rpow (abs_nonneg _) dist_nonneg, Real.mul_rpow (abs_nonneg _) dist_nonneg,
        ← mul_add, Real.mul_rpow (by positivity) (by positivity), one_div,
        Real.rpow_rpow_inv (abs_nonneg _) hp₀.ne']

/-- The `L^p` product of two geodesic spaces is a geodesic space, for `1 ≤ p ≤ ∞`. -/
instance instIsGeodesicSpaceWithLpProd [IsGeodesicSpace X] [IsGeodesicSpace Y] :
    IsGeodesicSpace (WithLp p (X × Y)) where
  exists_isGeodesicSegment x y := by
    obtain ⟨γ₁, h₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment x.fst y.fst
    obtain ⟨γ₂, h₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment x.snd y.snd
    exact ⟨_, h₁.withLp_prod h₂⟩

end TauCeti
