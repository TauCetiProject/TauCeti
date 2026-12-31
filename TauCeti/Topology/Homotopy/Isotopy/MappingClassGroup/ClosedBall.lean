/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Topology.Homeomorph.SetCongr
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient

import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
import TauCeti.Topology.Homotopy.Isotopy.Restrict

/-!
# Restriction from the closed unit ball to the unit sphere

Invariance of the frontier gives a homomorphism from the self-homeomorphisms of the closed unit
ball in a finite-dimensional real normed space to those of the unit sphere. The same invariance
applies to every time slice of an ambient isotopy, so restriction descends to ambient mapping
classes. Radial coning extends every sphere homeomorphism to the ball, giving surjectivity.

## Main declarations

* `Homeomorph.closedBallRestrictSphere` restricts homeomorphisms to the unit sphere.
  `Homeomorph.inclusion_closedBallRestrictSphere_apply` gives the value after inclusion into
  the closed unit ball.
* `TauCeti.AmbientMappingClassGroup.closedBallRestrictSphere` restricts ambient mapping classes.
  `TauCeti.AmbientMappingClassGroup.closedBallRestrictSphere_mk` computes the map
  on representatives,
  and `TauCeti.AmbientMappingClassGroup.closedBallRestrictSphere_surjective` proves surjectivity.

## References

* The PaperLib contributors prove radial extension over the disc and its boundary formula in
  [PolygonDisk.lean](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/SurfaceMappingClass/PolygonDisk.lean).
  See also the [public LowDimensionalTopology adaptation](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Topology/SurfaceMappingClass/PolygonDisk.lean#L467-L497).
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

namespace TauCeti.AmbientMappingClassGroup

variable (E)

/-- The homomorphism on ambient mapping classes induced by restriction from the closed unit ball
to the unit sphere. -/
noncomputable def closedBallRestrictSphere :
    AmbientMappingClassGroup (closedBall (0 : E) 1) →*
      AmbientMappingClassGroup (sphere (0 : E) 1) :=
  QuotientGroup.map _ _ Homeomorph.closedBallRestrictSphere <| by
    intro f hf
    obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.mp hf
    rw [Subgroup.mem_comap, Homeomorph.closedBallRestrictSphere,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    apply homeoCongr_mem_ambientIsotopicToIdSubgroup
    have hs (t) (x : closedBall (0 : E) 1) :
        (Φ.toContinuousMap (t, x) : E) ∈ sphere 0 1 ↔ (x : E) ∈ sphere 0 1 := by
      rw [← AmbientIsotopy.homeomorph_apply]
      exact (Φ.homeomorph t).coe_apply_mem_unitSphere_iff x
    refine mem_ambientIsotopicToIdSubgroup.mpr
      ⟨Φ.restrict _ hs, Homeomorph.ext fun x ↦ Subtype.ext ?_⟩
    simp [AmbientIsotopy.finalHomeomorph_apply]

/-- The class of a homeomorphism maps to the class of its restriction to the unit sphere. -/
@[simp]
theorem closedBallRestrictSphere_mk (f : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1) :
    closedBallRestrictSphere E (QuotientGroup.mk f) =
      QuotientGroup.mk (Homeomorph.closedBallRestrictSphere f) := by
  rw [closedBallRestrictSphere, QuotientGroup.map_mk]

/-- Every ambient mapping class of the unit sphere is the restriction of one of the closed unit
ball. -/
theorem closedBallRestrictSphere_surjective :
    Function.Surjective (closedBallRestrictSphere E) :=
  QuotientGroup.map_surjective_of_surjective _ _ _
    (QuotientGroup.mk_surjective.comp Homeomorph.closedBallRestrictSphere_surjective) _

end TauCeti.AmbientMappingClassGroup
