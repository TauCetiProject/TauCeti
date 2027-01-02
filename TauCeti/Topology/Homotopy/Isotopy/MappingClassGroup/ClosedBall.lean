/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homeomorph.ClosedBall.RestrictSphere
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient

import TauCeti.Topology.Homotopy.Isotopy.Restrict

/-!
# Restriction of ambient mapping classes from the closed unit ball to the unit sphere

Every time slice of an ambient isotopy preserves the unit sphere. Restricting the isotopy to
that sphere lets `Homeomorph.closedBallRestrictSphere` descend to ambient mapping classes.
Every sphere homeomorphism extends to the ball by radial coning, so the induced map is surjective.

## Main declarations

* `TauCeti.AmbientMappingClassGroup.closedBallRestrictSphere` restricts ambient mapping classes.
* `TauCeti.AmbientMappingClassGroup.closedBallRestrictSphere_mk` evaluates on representatives.
* `TauCeti.AmbientMappingClassGroup.closedBallRestrictSphere_surjective` shows that every ambient
  mapping class of the sphere is the restriction of one of the ball.
-/

public section

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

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
    have hs (t) (x : closedBall (0 : E) 1) :
        (Φ.toContinuousMap (t, x) : E) ∈ sphere 0 1 ↔ (x : E) ∈ sphere 0 1 := by
      rw [← AmbientIsotopy.homeomorph_apply]
      exact (Φ.homeomorph t).coe_apply_mem_unitSphere_iff x
    let e := Homeomorph.Set.preimageVal
      (sphere_subset_closedBall : sphere (0 : E) 1 ⊆ closedBall 0 1)
    have hfinal : Homeomorph.homeoCongr e (Φ.restrict _ hs).finalHomeomorph =
        Homeomorph.closedBallRestrictSphere Φ.finalHomeomorph := by
      refine Homeomorph.ext fun u ↦ inclusion_injective sphere_subset_closedBall ?_
      rw [Homeomorph.inclusion_closedBallRestrictSphere_apply]
      exact Subtype.ext (by simp [e, Set.inclusion])
    rw [Subgroup.mem_comap, ← hfinal]
    exact homeoCongr_mem_ambientIsotopicToIdSubgroup e
      (mem_ambientIsotopicToIdSubgroup.mpr ⟨Φ.restrict _ hs, rfl⟩)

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
