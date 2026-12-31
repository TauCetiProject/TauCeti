/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TateGauge.NormDatum

/-!
# Tate norm data on open quotients

For an open quotient ring map `f : A →+* B`, `TateNormDatum.map` sends a norm datum on
`A` to one on `B` with the image ring of definition, the mapped pseudouniformizer
and the same radius. The projection laws are `TateNormDatum.map_ringOfDefinition`,
`TateNormDatum.map_pseudoUniformizer`, `TateNormDatum.coe_map_pseudoUniformizer` and
`TateNormDatum.map_radius`. The laws `TateNormDatum.map_id` and `TateNormDatum.map_comp`
cover the identity and composition of open quotient ring maps.

For topological rings, `TateNormDatum.tateNorm_map_apply_le` bounds the resulting gauge
on `f x` by the original gauge on `x`. The closed unit ball of the image datum is the
image of the original ring of definition (`TateNormDatum.tateNorm_map_le_one_iff`).

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*,
  Astérisque 371 (2015), §2.6, Definition 2.6.1 and Lemma 2.6.2.
* `TauCeti.Huber.PairOfDefinition.map` and `TauCeti.Huber.tateNorm_map_le`.
* AI assistance: OpenAI Codex (gpt-6.2-sol, medium).
-/

public section

open Topology

namespace TauCeti.Huber.TateNormDatum

variable {A B : Type*} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
  (d : TateNormDatum A) (f : A →+* B) (hf : IsOpenQuotientMap f)

/-- The image of a Tate norm datum along a continuous open surjective ring map. -/
def map : TateNormDatum B where
  ringOfDefinition := d.ringOfDefinition.map f
  isOpen_ringOfDefinition := by
    rw [Subring.coe_map]
    exact hf.isOpenMap _ d.isOpen_ringOfDefinition
  isBounded_ringOfDefinition := by
    rw [Subring.coe_map]
    exact d.isBounded_ringOfDefinition.image_of_isOpenMap hf.continuous.continuousAt hf.isOpenMap
  pseudoUniformizer := Units.map (f : A →* B) d.pseudoUniformizer
  isTopologicallyNilpotent_pseudoUniformizer := by
    rw [Units.coe_map, MonoidHom.coe_ofClass]
    exact IsTopologicallyNilpotent.map hf.continuous d.isTopologicallyNilpotent_pseudoUniformizer
  pseudoUniformizer_mem := by
    rw [Units.coe_map, MonoidHom.coe_ofClass]
    exact Subring.mem_map.mpr ⟨_, d.pseudoUniformizer_mem, rfl⟩
  radius := d.radius
  radius_pos := d.radius_pos
  radius_lt_one := d.radius_lt_one

/-- The ring of definition is the image subring. -/
@[simp]
theorem map_ringOfDefinition :
    (d.map f hf).ringOfDefinition = d.ringOfDefinition.map f := (rfl)

/-- The pseudouniformizer is the image unit. -/
@[simp]
theorem map_pseudoUniformizer :
    (d.map f hf).pseudoUniformizer = Units.map (f : A →* B) d.pseudoUniformizer := (rfl)

/-- The underlying element of the image unit is the image of the original element. -/
theorem coe_map_pseudoUniformizer :
    ((d.map f hf).pseudoUniformizer : B) = f d.pseudoUniformizer := by
  rw [map_pseudoUniformizer, Units.coe_map, MonoidHom.coe_ofClass]

/-- The open quotient map preserves the radius. -/
@[simp]
theorem map_radius : (d.map f hf).radius = d.radius := (rfl)

/-- The identity ring map preserves the datum. -/
@[simp]
theorem map_id (h : IsOpenQuotientMap (RingHom.id A)) : d.map (RingHom.id A) h = d := by
  apply TateNormDatum.ext
  · rw [map_ringOfDefinition, Subring.map_id]
  · rw [map_pseudoUniformizer, RingHom.toMonoidHom_id, Units.map_id, MonoidHom.id_apply]
  · exact map_radius d _ h

/-- Successive open quotient maps give the datum of their composite. -/
theorem map_comp {C : Type*} [CommRing C] [TopologicalSpace C]
    (g : B →+* C) (hg : IsOpenQuotientMap g) :
    (d.map f hf).map g hg = d.map (g.comp f) (hg.comp hf) := by
  apply TateNormDatum.ext
  · rw [map_ringOfDefinition, map_ringOfDefinition, Subring.map_map, map_ringOfDefinition]
  · apply Units.ext
    rw [coe_map_pseudoUniformizer, coe_map_pseudoUniformizer, coe_map_pseudoUniformizer,
      RingHom.comp_apply]
  · rw [map_radius, map_radius, map_radius]

/-- An open quotient ring map does not increase the gauge for the image datum. -/
theorem tateNorm_map_apply_le [IsTopologicalRing A] [IsTopologicalRing B] (x : A) :
    tateNorm (d.map f hf) (f x) ≤ tateNorm d x := by
  refine tateNorm_map_le d (d.map f hf) f ?_ (d.coe_map_pseudoUniformizer f hf).symm
    (d.map_radius f hf) x
  intro y hy
  rw [map_ringOfDefinition]
  exact Subring.mem_map.mpr ⟨y, hy, rfl⟩

/-- The closed unit ball of the image datum is the image of the original ring of definition. -/
theorem tateNorm_map_le_one_iff [IsTopologicalRing B] {y : B} :
    tateNorm (d.map f hf) y ≤ 1 ↔ y ∈ d.ringOfDefinition.map f := by
  simpa using tateNorm_le_zpow_iff (d.map f hf) (x := y) (n := 0)

end TauCeti.Huber.TateNormDatum
