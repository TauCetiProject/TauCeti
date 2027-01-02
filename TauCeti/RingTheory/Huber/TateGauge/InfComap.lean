/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TateGauge.NormDatum
import TauCeti.Algebra.Group.Units.Basic

/-!
# Combining Tate norm data along a ring map

Let `f : S →+* A` be continuous and carry the pseudouniformizer of a datum `d` into the ring of
definition of a datum `e`. The datum `TateNormDatum.infComap` intersects the ring of definition
of `d` with the preimage of that of `e`.

* `TateNormDatum.tateNorm_infComap` identifies its gauge with the maximum of the two gauges
  on `S` when `f` preserves the pseudouniformizer and the two radii are equal. By
  `tateNorm_hasBasis_nhds_zero` this maximum defines the original topology.
* `TateNormDatum.tateNorm_infComap_map_le` bounds the gauge along a transition over `A`
  preserving the source data.

The maximum formula uses strict bounds, so it also applies when a gauge vanishes.

## References

For the stage norm, see Kiran S. Kedlaya and Ruochuan Liu, *Relative p-adic Hodge theory:
foundations*, §2.6, Definition 2.6.1 and Lemma 2.6.2.

AI assistance: OpenAI Codex (gpt-6.2-sol, medium and gpt-6.3-astra, medium).
-/

public section

namespace TauCeti.Huber.TateNormDatum

variable {S : Type u} {A : Type v} [CommRing S] [CommRing A]
    [TopologicalSpace S] [TopologicalSpace A]
    (d : TateNormDatum S) (e : TateNormDatum A) (f : S →+* A)

/-- Intersect the source ring of definition with the preimage of the target ring of definition
along a continuous ring map sending the source pseudouniformizer into the target ring of
definition. -/
def infComap (hf : Continuous f)
    (hmem : f d.pseudoUniformizer ∈ e.ringOfDefinition) : TateNormDatum S where
  ringOfDefinition := d.ringOfDefinition ⊓ e.ringOfDefinition.comap f
  isOpen_ringOfDefinition :=
    d.isOpen_ringOfDefinition.inter (e.isOpen_ringOfDefinition.preimage hf)
  isBounded_ringOfDefinition := d.isBounded_ringOfDefinition.subset fun _ hx ↦ hx.1
  pseudoUniformizer := d.pseudoUniformizer
  isTopologicallyNilpotent_pseudoUniformizer := d.isTopologicallyNilpotent_pseudoUniformizer
  pseudoUniformizer_mem := ⟨d.pseudoUniformizer_mem, Subring.mem_comap.mpr hmem⟩
  radius := d.radius
  radius_pos := d.radius_pos
  radius_lt_one := d.radius_lt_one

variable (hf : Continuous f) (hmem : f d.pseudoUniformizer ∈ e.ringOfDefinition)

/-- Membership in the combined ring of definition imposes both conditions. -/
@[simp]
theorem infComap_ringOfDefinition :
    (d.infComap e f hf hmem).ringOfDefinition =
      d.ringOfDefinition ⊓ e.ringOfDefinition.comap f := by
  rw [infComap]

/-- The combined datum keeps the source pseudouniformizer. -/
@[simp]
theorem infComap_pseudoUniformizer :
    (d.infComap e f hf hmem).pseudoUniformizer = d.pseudoUniformizer := by
  rw [infComap]

/-- The combined datum keeps the source radius. -/
@[simp]
theorem infComap_radius : (d.infComap e f hf hmem).radius = d.radius := by
  rw [infComap]

variable [IsTopologicalRing S]

/-- If `f` preserves the pseudouniformizer and the radii are equal, the combined gauge is the
maximum of the source and pullback gauges. -/
theorem tateNorm_infComap [IsTopologicalRing A]
    (hϖ : f d.pseudoUniformizer = e.pseudoUniformizer) (hr : e.radius = d.radius) (x : S) :
    tateNorm (d.infComap e f hf (hϖ ▸ e.pseudoUniformizer_mem)) x =
      max (tateNorm d x) (tateNorm e (f x)) := by
  have hmem : f d.pseudoUniformizer ∈ e.ringOfDefinition := hϖ ▸ e.pseudoUniformizer_mem
  refine le_antisymm (le_of_forall_gt fun r h ↦ ?_) (max_le ?_ ?_)
  · obtain ⟨m, hm, hmr⟩ := (tateNorm_lt_iff d).mp (lt_of_le_of_lt (le_max_left _ _) h)
    obtain ⟨n, hn, hnr⟩ := (tateNorm_lt_iff e).mp (lt_of_le_of_lt (le_max_right _ _) h)
    refine (tateNorm_lt_iff (d.infComap e f hf hmem)).mpr ⟨min m n, ?_, ?_⟩
    · rw [infComap_ringOfDefinition, infComap_pseudoUniformizer]
      refine ⟨zpow_neg_mul_mem_of_le d.pseudoUniformizer_mem (min_le_left m n) hm, ?_⟩
      apply Subring.mem_comap.mpr
      rw [map_mul, Units.map_val_zpow hϖ]
      exact zpow_neg_mul_mem_of_le e.pseudoUniformizer_mem (min_le_right m n) hn
    · rw [infComap_radius, min_def]
      split
      · exact hmr
      · rw [← hr]
        exact hnr
  · refine tateNorm_map_le (d.infComap e f hf hmem) d (RingHom.id S) (fun y hy ↦ ?_)
      (by simp only [infComap_pseudoUniformizer, RingHom.id_apply])
      (by simp only [infComap_radius]) x
    rw [infComap_ringOfDefinition] at hy
    exact hy.1
  · refine tateNorm_map_le (d.infComap e f hf hmem) e f (fun y hy ↦ ?_)
      (by simp only [infComap_pseudoUniformizer, hϖ]) (by simp only [infComap_radius, hr]) x
    rw [infComap_ringOfDefinition] at hy
    exact hy.2

/-- A transition over the same ambient ring that preserves the source ring of definition,
pseudouniformizer and radius does not increase the combined gauge. -/
theorem tateNorm_infComap_map_le {T : Type w} [CommRing T] [TopologicalSpace T]
    [IsTopologicalRing T] (d' : TateNormDatum T) (g : T →+* A) (hg : Continuous g)
    (φ : S →+* T) (hcomp : g.comp φ = f)
    (hD : ∀ x ∈ d.ringOfDefinition, φ x ∈ d'.ringOfDefinition)
    (hφ : φ d.pseudoUniformizer = d'.pseudoUniformizer) (hρ : d'.radius = d.radius)
    (x : S) :
    tateNorm (d'.infComap e g hg (by rw [← hφ, ← RingHom.comp_apply, hcomp]; exact hmem)) (φ x) ≤
      tateNorm (d.infComap e f hf hmem) x := by
  refine tateNorm_map_le (d.infComap e f hf hmem) (d'.infComap e g hg _) φ (fun y hy ↦ ?_)
    (by simp only [infComap_pseudoUniformizer, hφ]) (by simp only [infComap_radius, hρ]) x
  rw [infComap_ringOfDefinition] at hy ⊢
  refine ⟨hD y hy.1, ?_⟩
  apply Subring.mem_comap.mpr
  rw [← RingHom.comp_apply, hcomp]
  exact hy.2

end TauCeti.Huber.TateNormDatum
