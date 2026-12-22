/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.CATZero
public import TauCeti.Topology.MetricSpace.Length.Product
import TauCeti.Analysis.Normed.Lp.ProdLp.Dist

/-!
# The `L²` product of CAT(0) spaces

The `L²` product `WithLp 2 (X × Y)` of two pseudometric spaces carries the distance with
`d² = d_X² + d_Y²`. The product of two geodesic spaces is a geodesic space, every midpoint of the
product is a midpoint in each coordinate, and the CN inequality of the product is the sum of those
of the factors.

## Main results

* `TauCeti.isCATZeroSpace_withLp_prod`: the `L²` product of two CAT(0) spaces is CAT(0).

## References

* K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, in *Heat Kernels
  and Analysis on Manifolds, Graphs, and Metric Spaces*, Contemp. Math. 338 (2003), 357--390;
  page numbers are those of the author's preprint on his web page. Lemma 3.9, p. 11.
-/

public section

namespace TauCeti

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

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
