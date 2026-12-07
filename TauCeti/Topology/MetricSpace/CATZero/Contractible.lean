/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.MetricSpace.CATZero.Geodesic

/-!
# Contractibility of CAT(0) spaces

A nonempty CAT(0) space is contractible: moving every point along a geodesic segment to a base
point is a homotopy from the identity to a constant map, and Busemann convexity
`TauCeti.IsGeodesicSegment.dist_le_of_isCATZeroSpace` makes it continuous.

## Main statements

* `TauCeti.IsCATZeroSpace.contractibleSpace`: a nonempty CAT(0) space is contractible (an
  instance).

## References

* K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, in *Heat
  Kernels and Analysis on Manifolds, Graphs, and Metric Spaces*, Contemp. Math. 338 (2003),
  357--390; consequence (iii) of Cor 2.5, p. 8 (page numbers of the author's preprint on his web
  page).
-/

public section

namespace TauCeti

open Set

variable {X : Type*} [PseudoMetricSpace X] [IsCATZeroSpace X]

/-- **A nonempty CAT(0) space is contractible** (Sturm, consequence (iii) of Cor 2.5). Moving
each point `y` to a base point `x₀` along a geodesic segment is a homotopy from the identity to a
constant map: Busemann convexity makes it continuous, although the segments are chosen
independently. -/
instance (priority := 100) IsCATZeroSpace.contractibleSpace [Nonempty X] :
    ContractibleSpace X := by
  inhabit X
  set x₀ : X := default
  choose γ hγ using IsGeodesicSpace.exists_isGeodesicSegment (X := X) x₀
  set H : unitInterval × X → X := fun p ↦ γ p.2 p.1
  -- `H` is continuous in `t` and, by Busemann convexity, `1`-Lipschitz in `y`.
  have hc : Continuous H := continuous_prod_of_continuous_lipschitzWith' H 1
    (fun t ↦ LipschitzWith.of_dist_le_mul fun y y₀ ↦ by
      have h := (hγ y).dist_le_of_isCATZeroSpace (hγ y₀) t.property
      rw [dist_self, mul_zero, zero_add] at h
      simpa only [H, NNReal.coe_one, one_mul] using
        h.trans (mul_le_of_le_one_left dist_nonneg t.property.2))
    (fun y ↦ (hγ y).continuousOn.comp_continuous continuous_subtypeVal Subtype.prop)
  let F : ContinuousMap.Homotopy (ContinuousMap.const X x₀) (ContinuousMap.id X) :=
    { toFun := H
      continuous_toFun := hc
      map_zero_left := fun y ↦ by
        simpa only [H, Icc.coe_zero, ContinuousMap.const_apply] using (hγ y).source
      map_one_left := fun y ↦ by
        simpa only [H, Icc.coe_one, ContinuousMap.id_apply] using (hγ y).target }
  exact (contractible_iff_id_nullhomotopic X).2 ⟨x₀, ⟨F.symm⟩⟩

end TauCeti
