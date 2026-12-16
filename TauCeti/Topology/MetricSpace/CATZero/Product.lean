/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.Topology.MetricSpace.CATZero
import TauCeti.Analysis.Normed.Lp.ProdLp.Dist

/-!
# The `L²` product of CAT(0) spaces

The `L²` product `WithLp 2 (X × Y)` of two pseudometric spaces carries the distance with
`d² = d_X² + d_Y²`. Pairs of geodesic segments of the factors are geodesic segments of the
product, every midpoint of the product is a midpoint in each coordinate, and the CN inequality of
the product is the sum of those of the factors.

## Main results

* `TauCeti.IsGeodesicSegment.withLp_prod`: a pair of geodesic segments is a geodesic segment of
  the `L²` product.
* `TauCeti.isCATZeroSpace_withLp_prod`: the `L²` product of two CAT(0) spaces is CAT(0).

## References

* K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, in *Heat Kernels
  and Analysis on Manifolds, Graphs, and Metric Spaces*, Contemp. Math. 338 (2003), 357--390;
  page numbers are those of the author's preprint on his web page. Lemma 3.9, p. 11.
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

/-- The `L²` product of two CAT(0) spaces is CAT(0). -/
instance isCATZeroSpace_withLp_prod [IsCATZeroSpace X] [IsCATZeroSpace Y] :
    IsCATZeroSpace (WithLp 2 (X × Y)) where
  toIsGeodesicSpace := inferInstance
  dist_sq_le_of_dist_eq_half {x y m} hx hy z := by
    obtain ⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩⟩ := WithLp.prod_dist_eq_half_of_dist_eq_half hx hy
    have c₁ := IsCATZeroSpace.dist_sq_le_of_dist_eq_half hx₁ hy₁ z.fst
    have c₂ := IsCATZeroSpace.dist_sq_le_of_dist_eq_half hx₂ hy₂ z.snd
    simp only [WithLp.prod_dist_sq_eq_of_L2]
    linarith

/-- The plane `ℝ × ℝ` with the `L²` product distance is CAT(0). -/
example : IsCATZeroSpace (WithLp 2 (ℝ × ℝ)) :=
  isCATZeroSpace_withLp_prod

end TauCeti
