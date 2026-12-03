/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Isometries descend to separation quotients

An isometry `f : X → Y` between pseudo-emetric spaces is uniformly continuous, so it induces a map
`SeparationQuotient.map f` of separation quotients. Since the extended distance on a separation
quotient is the distance of any representatives, this induced map is again an isometry.

## Main results

* `Isometry.separationQuotient_map`: the map of separation quotients induced by an isometry is an
  isometry.
-/

public section

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- The map of separation quotients induced by an isometry is an isometry. -/
theorem Isometry.separationQuotient_map {f : X → Y} (hf : Isometry f) :
    Isometry (SeparationQuotient.map f) := by
  intro x y
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
  simp only [SeparationQuotient.map_mk hf.uniformContinuous, SeparationQuotient.edist_mk,
    hf.edist_eq]
