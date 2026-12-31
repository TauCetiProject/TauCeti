/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TateGauge.NormDatum

/-!
# Tate norm data along continuous open maps

For a continuous open ring map `f : A →+* B`, `TateNormDatum.map` sends a norm datum on
`A` to one on `B` with the image ring of definition, the mapped pseudouniformizer
and the same radius. The projection laws are `TateNormDatum.map_ringOfDefinition`,
`TateNormDatum.map_pseudoUniformizer` and `TateNormDatum.map_radius`.
The laws `TateNormDatum.map_id` and `TateNormDatum.map_comp` cover identity and composition.

For topological rings, `TateNormDatum.tateNorm_map_apply_le` bounds the resulting gauge
on `f x` by the original gauge on `x`. By `TateNormDatum.tateNorm_map_lt_iff`, each open
ball about zero for the image datum is the image of the corresponding ball on `A`.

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
  (d : TateNormDatum A) (f : A →+* B) (hc : Continuous f) (ho : IsOpenMap f)

/-- The image of a Tate norm datum along a continuous open ring map. -/
def map : TateNormDatum B where
  ringOfDefinition := d.ringOfDefinition.map f
  isOpen_ringOfDefinition := by
    rw [Subring.coe_map]
    exact ho _ d.isOpen_ringOfDefinition
  isBounded_ringOfDefinition := by
    rw [Subring.coe_map]
    exact d.isBounded_ringOfDefinition.image_of_isOpenMap hc.continuousAt ho
  pseudoUniformizer := Units.map (f : A →* B) d.pseudoUniformizer
  isTopologicallyNilpotent_pseudoUniformizer := by
    rw [Units.coe_map, MonoidHom.coe_ofClass]
    exact IsTopologicallyNilpotent.map hc d.isTopologicallyNilpotent_pseudoUniformizer
  pseudoUniformizer_mem := by
    rw [Units.coe_map, MonoidHom.coe_ofClass]
    exact Subring.mem_map.mpr ⟨_, d.pseudoUniformizer_mem, rfl⟩
  radius := d.radius
  radius_pos := d.radius_pos
  radius_lt_one := d.radius_lt_one

/-- The ring of definition is the image subring. -/
@[simp]
theorem map_ringOfDefinition :
    (d.map f hc ho).ringOfDefinition = d.ringOfDefinition.map f := (rfl)

/-- The pseudouniformizer is the image unit. -/
@[simp]
theorem map_pseudoUniformizer :
    (d.map f hc ho).pseudoUniformizer = Units.map (f : A →* B) d.pseudoUniformizer := (rfl)

/-- The continuous open map preserves the radius. -/
@[simp]
theorem map_radius : (d.map f hc ho).radius = d.radius := (rfl)

/-- The identity ring map preserves the datum. -/
@[simp]
theorem map_id : d.map (RingHom.id A) continuous_id IsOpenMap.id = d := by
  apply TateNormDatum.ext
  · rw [map_ringOfDefinition, Subring.map_id]
  · rw [map_pseudoUniformizer, RingHom.toMonoidHom_id, Units.map_id, MonoidHom.id_apply]
  · exact map_radius d _ continuous_id IsOpenMap.id

/-- Successive continuous open maps give the datum of their composite. -/
theorem map_comp {C : Type*} [CommRing C] [TopologicalSpace C]
    (g : B →+* C) (hc' : Continuous g) (ho' : IsOpenMap g) :
    (d.map f hc ho).map g hc' ho' = d.map (g.comp f) (hc'.comp hc) (ho'.comp ho) := by
  apply TateNormDatum.ext
  · rw [map_ringOfDefinition, map_ringOfDefinition, Subring.map_map, map_ringOfDefinition]
  · apply Units.ext
    simp
  · rw [map_radius, map_radius, map_radius]

/-- A continuous open ring map does not increase the gauge for the image datum. -/
theorem tateNorm_map_apply_le [IsTopologicalRing A] [IsTopologicalRing B] (x : A) :
    tateNorm (d.map f hc ho) (f x) ≤ tateNorm d x := by
  refine tateNorm_map_le d (d.map f hc ho) f ?_ (by simp)
    (d.map_radius f hc ho) x
  intro y hy
  rw [map_ringOfDefinition]
  exact Subring.mem_map.mpr ⟨y, hy, rfl⟩

/-- A point has gauge strictly less than `r` for the image datum exactly when it has a
lift of gauge strictly less than `r` for the original datum. -/
theorem tateNorm_map_lt_iff [IsTopologicalRing A] [IsTopologicalRing B] {y : B} {r : ℝ} :
    tateNorm (d.map f hc ho) y < r ↔ ∃ x, f x = y ∧ tateNorm d x < r := by
  constructor
  · intro hy
    obtain ⟨n, hn, hr⟩ := (tateNorm_lt_iff (d.map f hc ho)).mp hy
    rw [map_ringOfDefinition] at hn
    rw [map_radius] at hr
    obtain ⟨a, ha, he⟩ := Subring.mem_map.mp hn
    have hmap (m : ℤ) :
        f ((d.pseudoUniformizer ^ m : Aˣ) : A) =
          (((d.map f hc ho).pseudoUniformizer ^ m : Bˣ) : B) := by
      rw [map_pseudoUniformizer, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]
    refine ⟨((d.pseudoUniformizer ^ n : Aˣ) : A) * a, ?_, ?_⟩
    · rw [map_mul, hmap, he, zpow_neg, Units.mul_inv_cancel_left]
    · apply (tateNorm_lt_iff d).mpr
      refine ⟨n, ?_, hr⟩
      rw [zpow_neg, Units.inv_mul_cancel_left]
      exact ha
  · rintro ⟨x, rfl, hx⟩
    exact (d.tateNorm_map_apply_le f hc ho x).trans_lt hx

end TauCeti.Huber.TateNormDatum
