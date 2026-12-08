/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Isometries and Lipschitz maps descend to separation quotients

A map `f : X → Y` of pseudo-extended metric spaces that is uniformly continuous induces the map
`SeparationQuotient.map f` of the separation quotients, which sends the class of `x` to the class
of `f x`. Since the extended distance of two classes is that of any representatives
(`SeparationQuotient.edist_mk`), the induced map inherits metric bounds from `f`:

* an isometry induces an isometry (`Isometry.separationQuotient_map`), in particular an injective
  map of the quotients;
* a map that is Lipschitz with constant `K` induces a map that is Lipschitz with constant `K`
  (`LipschitzWith.separationQuotient_map`).
-/

public section

open SeparationQuotient

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {f : X → Y}

/-- An isometry of pseudo-extended metric spaces induces an isometry of their separation
quotients. -/
theorem Isometry.separationQuotient_map (hf : Isometry f) : Isometry (SeparationQuotient.map f) :=
  surjective_mk.forall₂.2 fun x y ↦ by
    simp only [map_mk hf.uniformContinuous, edist_mk, hf.edist_eq]

/-- A map of pseudo-extended metric spaces that is Lipschitz with constant `K` induces a map of
their separation quotients that is Lipschitz with constant `K`. -/
theorem LipschitzWith.separationQuotient_map {K : NNReal} (hf : LipschitzWith K f) :
    LipschitzWith K (SeparationQuotient.map f) :=
  surjective_mk.forall₂.2 fun x y ↦ by
    simpa only [map_mk hf.uniformContinuous, edist_mk] using hf x y
