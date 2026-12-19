/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.Topology.MetricSpace.Length
import TauCeti.Analysis.Normed.Lp.ProdLp.Dist

/-!
# Geodesics in the `L²` product

The `L²` product `WithLp 2 (X × Y)` of two pseudometric spaces carries the distance with
`d² = d_X² + d_Y²`. Pairs of geodesic segments of the factors are geodesic segments of the
product, so the product of two geodesic spaces is a geodesic space.

## Main results

* `TauCeti.IsGeodesicSegment.withLp_prod`: a pair of geodesic segments is a geodesic segment of
  the `L²` product.
* `TauCeti.instIsGeodesicSpaceWithLpProd`: the `L²` product of two geodesic spaces is a geodesic
  space.
-/

public section

open WithLp

namespace TauCeti

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A pair of geodesic segments of the factors is a geodesic segment of the `L²` product. -/
theorem IsGeodesicSegment.withLp_prod {γ₁ : ℝ → X} {γ₂ : ℝ → Y} {x₁ y₁ : X} {x₂ y₂ : Y}
    (h₁ : IsGeodesicSegment γ₁ x₁ y₁) (h₂ : IsGeodesicSegment γ₂ x₂ y₂) :
    IsGeodesicSegment (fun t ↦ toLp 2 (γ₁ t, γ₂ t)) (toLp 2 (x₁, x₂)) (toLp 2 (y₁, y₂)) where
  source := by simp only [h₁.source, h₂.source]
  target := by simp only [h₁.target, h₂.target]
  dist_eq s hs t ht := by
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
    simp only [mul_pow, WithLp.prod_dist_sq_eq_of_L2, toLp_fst, toLp_snd, h₁.dist_eq s hs t ht,
      h₂.dist_eq s hs t ht]
    ring

/-- The `L²` product of two geodesic spaces is a geodesic space. -/
instance instIsGeodesicSpaceWithLpProd [IsGeodesicSpace X] [IsGeodesicSpace Y] :
    IsGeodesicSpace (WithLp 2 (X × Y)) where
  exists_isGeodesicSegment x y := by
    obtain ⟨γ₁, h₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment x.fst y.fst
    obtain ⟨γ₂, h₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment x.snd y.snd
    exact ⟨_, h₁.withLp_prod h₂⟩

end TauCeti
