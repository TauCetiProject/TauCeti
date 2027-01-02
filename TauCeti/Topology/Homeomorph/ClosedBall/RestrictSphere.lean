/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Topology.Homeomorph.Congr
public import TauCeti.Topology.Homeomorph.SetCongr

import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone

/-!
# Restriction of closed unit ball homeomorphisms to the unit sphere

Invariance of the frontier shows that every self-homeomorphism of a closed unit ball in a
finite-dimensional real normed space preserves the unit sphere. Restriction to the sphere is a
homomorphism, and radial coning extends every sphere homeomorphism to the ball.

## Main declarations

* `Homeomorph.coe_apply_mem_unitSphere_iff` states that ball homeomorphisms preserve membership
  in the unit sphere.
* `Homeomorph.closedBallRestrictSphere` restricts homeomorphisms to the unit sphere.
* `Homeomorph.inclusion_closedBallRestrictSphere_apply` gives the value after inclusion into
  the closed unit ball.
* `Homeomorph.closedBallRestrictSphere_surjective` shows that every unit sphere homeomorphism
  extends to the closed unit ball.

## References

* The PaperLib contributors prove radial extension over the disc and its boundary formula in
  `PolygonDisk.lean`.
  [PaperLib source](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/SurfaceMappingClass/PolygonDisk.lean)
  [PaperLib Apache License 2.0](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/LICENSE)
* The public LowDimensionalTopology adaptation includes this result.
  [Adaptation source](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Topology/SurfaceMappingClass/PolygonDisk.lean#L467-L497)
  [Adaptation Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/LICENSE)
-/

public section

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace Homeomorph

/-- A self-homeomorphism of the closed unit ball preserves membership in the unit sphere. -/
theorem coe_apply_mem_unitSphere_iff (f : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
    (x : closedBall (0 : E) 1) : (f x : E) ∈ sphere 0 1 ↔ (x : E) ∈ sphere 0 1 := by
  simpa only [frontier_closedBall (0 : E) one_ne_zero] using
    f.coe_apply_mem_frontier_iff (E := E) (F := E) rfl x

/-- Restriction of self-homeomorphisms of the closed unit ball to the unit sphere. -/
def closedBallRestrictSphere :
    (closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1) →* (sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :=
  (homeoCongr (Set.preimageVal sphere_subset_closedBall)).toMonoidHom.comp
    { toFun := fun f ↦ f.subtype fun x ↦ (f.coe_apply_mem_unitSphere_iff x).symm
      map_one' := Homeomorph.ext fun _ ↦ rfl
      map_mul' _ _ := Homeomorph.ext fun _ ↦ rfl }

/-- After inclusion into the closed unit ball, the restricted homeomorphism agrees with the
original homeomorphism. -/
@[simp]
theorem inclusion_closedBallRestrictSphere_apply
    (f : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1) (u : sphere (0 : E) 1) :
    inclusion sphere_subset_closedBall (closedBallRestrictSphere f u) =
      f (inclusion sphere_subset_closedBall u) := by
  simp [closedBallRestrictSphere]

/-- Every unit sphere homeomorphism extends to the closed unit ball by radial coning. -/
theorem closedBallRestrictSphere_surjective :
    Function.Surjective (closedBallRestrictSphere (E := E)) := by
  intro σ
  let f : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1 :=
    σ.sphereCone.sets (by
      simpa only [σ.image_sphereCone_closedBall] using
        (σ.sphereCone.preimage_image (closedBall 0 1)).symm)
  refine ⟨f, Homeomorph.ext fun u ↦ inclusion_injective sphere_subset_closedBall ?_⟩
  rw [inclusion_closedBallRestrictSphere_apply]
  exact Subtype.ext (σ.sphereCone_apply_coe u)

end Homeomorph
