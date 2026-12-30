/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TateGauge.NormDatum

/-!
# Combining Tate norm data along a ring map

Let `f : S →+* A` be continuous and carry the pseudouniformizer of a datum `d` to that of
a datum `e` with the same radius. The datum `TateNormDatum.infComap` intersects the ring of
definition of `d` with the preimage of that of `e`.

* `TateNormDatum.tateNorm_infComap` identifies its gauge with the maximum of the two gauges
  on `S`. By `tateNorm_hasBasis_nhds_zero` this maximum defines the original topology.
* `TateNormDatum.tateNorm_infComap_le_one_iff` describes its closed unit ball.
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
along a continuous ring map preserving the pseudouniformizer. -/
def infComap (hf : Continuous f)
    (hϖ : f d.pseudoUniformizer = e.pseudoUniformizer) : TateNormDatum S where
  ringOfDefinition := d.ringOfDefinition ⊓ e.ringOfDefinition.comap f
  isOpen_ringOfDefinition :=
    d.isOpen_ringOfDefinition.inter (e.isOpen_ringOfDefinition.preimage hf)
  isBounded_ringOfDefinition := d.isBounded_ringOfDefinition.subset fun _ hx ↦ hx.1
  pseudoUniformizer := d.pseudoUniformizer
  isTopologicallyNilpotent_pseudoUniformizer := d.isTopologicallyNilpotent_pseudoUniformizer
  pseudoUniformizer_mem := ⟨d.pseudoUniformizer_mem, by
    apply Subring.mem_comap.mpr
    rw [hϖ]
    exact e.pseudoUniformizer_mem⟩
  radius := d.radius
  radius_pos := d.radius_pos
  radius_lt_one := d.radius_lt_one

variable (hf : Continuous f) (hϖ : f d.pseudoUniformizer = e.pseudoUniformizer)

/-- Membership in the combined ring of definition imposes both conditions. -/
@[simp]
theorem infComap_ringOfDefinition :
    (d.infComap e f hf hϖ).ringOfDefinition =
      d.ringOfDefinition ⊓ e.ringOfDefinition.comap f := by
  rw [infComap]

/-- The combined datum keeps the source pseudouniformizer. -/
@[simp]
theorem infComap_pseudoUniformizer :
    (d.infComap e f hf hϖ).pseudoUniformizer = d.pseudoUniformizer := by
  rw [infComap]

/-- The combined datum keeps the source radius. -/
@[simp]
theorem infComap_radius : (d.infComap e f hf hϖ).radius = d.radius := by
  rw [infComap]

variable [IsTopologicalRing S]

/-- With equal radii, the combined gauge is the maximum of the source and pullback gauges. -/
theorem tateNorm_infComap [IsTopologicalRing A] (hr : e.radius = d.radius) (x : S) :
    tateNorm (d.infComap e f hf hϖ) x = max (tateNorm d x) (tateNorm e (f x)) := by
  refine le_antisymm (le_of_forall_gt fun r h ↦ ?_) (max_le ?_ ?_)
  · obtain ⟨m, hm, hmr⟩ := (tateNorm_lt_iff d).mp (lt_of_le_of_lt (le_max_left _ _) h)
    obtain ⟨n, hn, hnr⟩ := (tateNorm_lt_iff e).mp (lt_of_le_of_lt (le_max_right _ _) h)
    have hu : Units.map (f : S →* A) d.pseudoUniformizer = e.pseudoUniformizer :=
      Units.ext hϖ
    refine (tateNorm_lt_iff (d.infComap e f hf hϖ)).mpr ⟨min m n, ⟨?_, ?_⟩, ?_⟩
    · exact zpow_neg_mul_mem_of_le d.pseudoUniformizer_mem (min_le_left m n) hm
    · have hmap (k : ℤ) :
          f ((d.pseudoUniformizer ^ k : Sˣ) : S) = ((e.pseudoUniformizer ^ k : Aˣ) : A) := by
        rw [← hu, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]
      apply Subring.mem_comap.mpr
      rw [map_mul, infComap_pseudoUniformizer, hmap]
      exact zpow_neg_mul_mem_of_le e.pseudoUniformizer_mem (min_le_right m n) hn
    · rw [infComap_radius, min_def]
      split
      · exact hmr
      · rw [← hr]
        exact hnr
  · exact tateNorm_map_le (d.infComap e f hf hϖ) d (RingHom.id S)
      (fun _ hx ↦ hx.1) rfl rfl x
  · exact tateNorm_map_le (d.infComap e f hf hϖ) e f (fun _ hx ↦ hx.2) hϖ hr x

/-- The closed unit ball consists of the elements in the source ring of definition whose
images lie in the target ring of definition. -/
theorem tateNorm_infComap_le_one_iff {x : S} :
    tateNorm (d.infComap e f hf hϖ) x ≤ 1 ↔
      x ∈ d.ringOfDefinition ∧ f x ∈ e.ringOfDefinition := by
  simpa only [zpow_zero, neg_zero, Units.val_one, one_mul, infComap_ringOfDefinition,
    Subring.mem_inf, Subring.mem_comap] using
    (tateNorm_le_zpow_iff (d.infComap e f hf hϖ) (x := x) (n := 0))

/-- A transition over the same ambient ring that preserves the source ring of definition,
pseudouniformizer and radius does not increase the combined gauge. -/
theorem tateNorm_infComap_map_le {T : Type w} [CommRing T] [TopologicalSpace T]
    [IsTopologicalRing T] (d' : TateNormDatum T) (g : T →+* A) (hg : Continuous g)
    (hgϖ : g d'.pseudoUniformizer = e.pseudoUniformizer)
    (φ : S →+* T) (hcomp : g.comp φ = f)
    (hD : ∀ x ∈ d.ringOfDefinition, φ x ∈ d'.ringOfDefinition)
    (hφ : φ d.pseudoUniformizer = d'.pseudoUniformizer) (hρ : d'.radius = d.radius)
    (x : S) :
    tateNorm (d'.infComap e g hg hgϖ) (φ x) ≤ tateNorm (d.infComap e f hf hϖ) x := by
  refine tateNorm_map_le (d.infComap e f hf hϖ) (d'.infComap e g hg hgϖ) φ ?_ hφ hρ x
  intro y hy
  refine ⟨hD y hy.1, ?_⟩
  apply Subring.mem_comap.mpr
  rw [← RingHom.comp_apply, hcomp]
  exact hy.2

end TauCeti.Huber.TateNormDatum
