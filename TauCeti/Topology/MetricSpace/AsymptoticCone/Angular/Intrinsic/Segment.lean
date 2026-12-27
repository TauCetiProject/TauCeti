/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.Angular.Intrinsic.Basic
public import TauCeti.Topology.MetricSpace.AsymptoticCone.Angular.Segment

/-!
# Angular length of a normalized cone segment

The normalized segment between non-antipodal unit directions has chordal length equal to the
angle between them. The cone distance formula identifies its angular increments with the
increments of an arctangent coordinate in the plane of the comparison chord.

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace TauCeti

variable {X : Type*} [MetricSpace X] {p : X} {hc : RayComparison p}

/-- The radially normalized cone geodesic segment between non-antipodal unit directions has
chordal length equal to its endpoint angle. -/
theorem IsGeodesicSegment.eVariationOn_asymptoticConeUnitPath
    {x y : AsymptoticConeUnitSlice p hc} {γ : ℝ → AsymptoticCone p hc}
    (hγ : IsGeodesicSegment γ x.val y.val) (hxy : dist x y < 2) :
    eVariationOn (hγ.asymptoticConeUnitPath hxy) univ =
      ENNReal.ofReal (asymptoticConeUnitAngle x y) := by
  let θ := hγ.asymptoticConeUnitPath hxy
  refine le_antisymm ?_ ((ofReal_asymptoticConeUnitAngle_le_intrinsicEDist x y).trans
    θ.intrinsicEDist_le_eVariationOn)
  let φ := asymptoticConeUnitPathArctan (dist x y)
  have hmono : Monotone φ := monotone_asymptoticConeUnitPathArctan dist_nonneg
  have hangle (s t : I) (hst : s ≤ t) :=
    hγ.asymptoticConeUnitAngle_asymptoticConeUnitPath hxy hst
  have hends := hangle 0 1 (show (0 : I) ≤ 1 by norm_num)
  rw [θ.source, θ.target] at hends
  have hvar : eVariationOn φ (univ : Set I) =
      ENNReal.ofReal (asymptoticConeUnitAngle x y) := by
    have h := (hmono.monotoneOn (univ : Set I)).eVariationOn_eq
      (mem_univ (0 : I)) (mem_univ (1 : I))
    rw [← unitInterval.univ_eq_Icc, inter_univ] at h
    exact h.trans (congrArg ENNReal.ofReal hends.symm)
  apply iSup_le
  rintro ⟨n, ⟨u, hu, _⟩⟩
  calc
    ∑ i ∈ Finset.range n, edist (θ (u (i + 1))) (θ (u i))
      ≤ ∑ i ∈ Finset.range n, edist (φ (u (i + 1))) (φ (u i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [edist_comm (θ _), edist_dist, edist_dist, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (hmono (hu (Nat.le_succ i)))),
          ← hangle _ _ (hu (Nat.le_succ i))]
        exact ENNReal.ofReal_le_ofReal (dist_le_asymptoticConeUnitAngle _ _)
    _ ≤ eVariationOn φ univ := eVariationOn.sum_le hu (fun _ ↦ mem_univ _)
    _ = _ := hvar

/-- On non-antipodal unit directions joined by a cone segment, the intrinsic chord distance
is exactly the angular distance. -/
theorem IsGeodesicSegment.intrinsicEDist_eq_ofReal_asymptoticConeUnitAngle
    {x y : AsymptoticConeUnitSlice p hc} {γ : ℝ → AsymptoticCone p hc}
    (hγ : IsGeodesicSegment γ x.val y.val) (hxy : dist x y < 2) :
    intrinsicEDist x y = ENNReal.ofReal (asymptoticConeUnitAngle x y) :=
  le_antisymm ((hγ.asymptoticConeUnitPath hxy).intrinsicEDist_le_eVariationOn.trans_eq
    (hγ.eVariationOn_asymptoticConeUnitPath hxy))
    (ofReal_asymptoticConeUnitAngle_le_intrinsicEDist x y)

/-- In a geodesic cone the intrinsic chord distance between non-antipodal unit directions is
their angle. -/
theorem intrinsicEDist_eq_ofReal_asymptoticConeUnitAngle_of_dist_lt_two
    [IsGeodesicSpace (AsymptoticCone p hc)] {x y : AsymptoticConeUnitSlice p hc}
    (hxy : dist x y < 2) : intrinsicEDist x y = ENNReal.ofReal (asymptoticConeUnitAngle x y) := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x.val y.val
  exact hγ.intrinsicEDist_eq_ofReal_asymptoticConeUnitAngle hxy

end TauCeti
