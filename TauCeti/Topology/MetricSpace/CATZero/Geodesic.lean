/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.MetricSpace.CATZero

/-!
# Geodesic segments in CAT(0) spaces

This file derives Busemann convexity from the CAT(0) comparison inequality
`TauCeti.IsGeodesicSegment.dist_sq_le`: for two geodesic segments and `t ∈ [0, 1]`, the distance
between their points at time `t` is at most the convex combination `(1 - t) d(x, x') + t d(y, y')`
of the distances between their endpoints. Consequently two geodesic segments with the same
endpoints are at distance `0` at each time `t ∈ [0, 1]`, so in a CAT(0) metric space they agree
on `[0, 1]`. Moving every point of a nonempty CAT(0) space along a geodesic segment to a base
point contracts the space.

## Main statements

* `TauCeti.IsGeodesicSegment.dist_le_of_isCATZeroSpace`: Busemann convexity, for `t ∈ [0, 1]`.
* `TauCeti.IsGeodesicSegment.dist_eq_zero_of_isCATZeroSpace`: two geodesic segments with the same
  endpoints are at distance `0` at each time `t ∈ [0, 1]`.
* `TauCeti.IsGeodesicSegment.eqOn_of_isCATZeroSpace`: two geodesic segments with the same
  endpoints in a CAT(0) metric space agree on `[0, 1]`.
* `TauCeti.IsCATZeroSpace.contractibleSpace`: a nonempty CAT(0) space is contractible (an
  instance).

## References

* K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, in *Heat
  Kernels and Analysis on Manifolds, Graphs, and Metric Spaces*, Contemp. Math. 338 (2003),
  357--390; Cor 2.5 and (2.6), p. 7, and consequence (iii) of Cor 2.5, p. 8 (page numbers of the
  author's preprint on his web page).
-/

public section

namespace TauCeti

open Set

variable {X : Type*} [PseudoMetricSpace X] [IsCATZeroSpace X]

/-- Busemann convexity for two geodesic segments `γ` from `x` to `y` and `σ` from `x` to `y'`
with a common start: `dist (γ t) (σ t) ≤ t * dist y y'` for `t ∈ [0, 1]`. -/
private theorem IsGeodesicSegment.dist_le_mul_of_isCATZeroSpace {γ σ : ℝ → X} {x y y' : X}
    (hγ : IsGeodesicSegment γ x y) (hσ : IsGeodesicSegment σ x y') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist (γ t) (σ t) ≤ t * dist y y' := by
  -- The comparison inequality at `γ t` along `σ` and at `y'` along `γ` combine to
  -- `d(γ t, σ t)² ≤ t² d(y, y')²`.
  have h1 := hσ.dist_sq_le (γ t) ht
  have h2 := hγ.dist_sq_le y' ht
  rw [dist_comm (γ t) x, hγ.dist_source_apply ht, dist_comm (γ t) y'] at h1
  rw [dist_comm y' x, dist_comm y' y] at h2
  have hsq : dist (γ t) (σ t) ^ 2 ≤ (t * dist y y') ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 ht.1
    nlinarith
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg ht.1 dist_nonneg) two_ne_zero).1 hsq

/-- **Busemann convexity of a CAT(0) space.** For geodesic segments `γ` from `x` to `y` and `σ`
from `x'` to `y'` and `t ∈ [0, 1]`, `d(γ t, σ t) ≤ (1 - t) d(x, x') + t d(y, y')`
(Sturm, Cor 2.5, (2.6), p. 7). -/
theorem IsGeodesicSegment.dist_le_of_isCATZeroSpace {γ σ : ℝ → X} {x y x' y' : X}
    (hγ : IsGeodesicSegment γ x y) (hσ : IsGeodesicSegment σ x' y') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist (γ t) (σ t) ≤ (1 - t) * dist x x' + t * dist y y' := by
  -- Compare both segments with a geodesic segment `ρ` from `x` to `y'`.
  obtain ⟨ρ, hρ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y'
  have h1 := hγ.dist_le_mul_of_isCATZeroSpace hρ ht
  have h2 := hρ.reverse.dist_le_mul_of_isCATZeroSpace hσ.reverse (Icc.one_sub_mem ht)
  simp only [sub_sub_cancel] at h2
  linarith [dist_triangle (γ t) (ρ t) (σ t)]

/-- Two geodesic segments with the same endpoints in a CAT(0) space are at distance `0` at each
time `t ∈ [0, 1]`. -/
theorem IsGeodesicSegment.dist_eq_zero_of_isCATZeroSpace {γ γ' : ℝ → X} {x y : X}
    (h : IsGeodesicSegment γ x y) (h' : IsGeodesicSegment γ' x y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist (γ t) (γ' t) = 0 :=
  le_antisymm (by simpa using h.dist_le_of_isCATZeroSpace h' ht) dist_nonneg

/-- **Uniqueness of geodesic segments in a CAT(0) space.** Two geodesic segments with the same
endpoints in a CAT(0) metric space agree on `[0, 1]`. -/
theorem IsGeodesicSegment.eqOn_of_isCATZeroSpace {X : Type*} [MetricSpace X] [IsCATZeroSpace X]
    {γ γ' : ℝ → X} {x y : X} (h : IsGeodesicSegment γ x y) (h' : IsGeodesicSegment γ' x y) :
    EqOn γ γ' (Icc 0 1) := fun _ ht ↦
  dist_eq_zero.1 (h.dist_eq_zero_of_isCATZeroSpace h' ht)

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
