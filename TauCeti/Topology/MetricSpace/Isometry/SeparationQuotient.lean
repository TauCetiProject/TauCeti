/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.UniformSpace.Separation

/-!
# Isometries descend to separation quotients

An isometry `f : X → Y` of pseudo-extended metric spaces identifies exactly the points at extended
distance zero, so the induced map `SeparationQuotient.map f` of the separation quotients is again an
isometry (`Isometry.separationQuotientMap`).
-/

public section

namespace Isometry

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- An isometry of pseudo-extended metric spaces induces an isometry of their separation
quotients. -/
theorem separationQuotientMap {f : X → Y} (hf : Isometry f) :
    Isometry (SeparationQuotient.map f) :=
  SeparationQuotient.surjective_mk.forall₂.2 fun x y ↦ by
    simp only [SeparationQuotient.map_mk hf.uniformContinuous, SeparationQuotient.edist_mk,
      hf.edist_eq]

end Isometry
