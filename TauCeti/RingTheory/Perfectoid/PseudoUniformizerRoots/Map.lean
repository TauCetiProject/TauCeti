/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Gauge

/-!
# Strict inclusions and spectral gauges

For uniform Tate rings with compatible systems of roots, a homomorphism matching the
pseudouniformisers induces the topology on its source exactly when it preserves the normalized
spectral gauges. In particular this detects strict inclusions when the source is Hausdorff.
The criterion applies on both sides of tilting.

See K. S. Kedlaya, *Sheaves, stacks, and shtukas*, Arizona Winter School 2017, §2.8.
-/

public section

open TauCeti.Huber Topology

namespace TauCeti.Perfectoid.PseudoUniformizerRoots

variable {p : ℕ} {A B : Type*}
  [CommRing A] [TopologicalSpace A] [CommRing B] [TopologicalSpace B]

section Transport

variable [NonarchimedeanRing A] [NonarchimedeanRing B] (ϖ : PseudoUniformizerRoots p A)

/-- The images of the roots under a continuous homomorphism form a compatible
system in the target, including the divisibility condition in its power-bounded subring. -/
def map (f : A →+* B) (hf : Continuous f) : PseudoUniformizerRoots p B := by
  let g := f.restrict (powerBoundedSubring A) (powerBoundedSubring B) fun _ ha ↦
    mem_powerBoundedSubring.mpr ((mem_powerBoundedSubring.mp ha).map_of_isPseudoUniformizer
      ϖ.isPseudoUniformizer_root_zero hf.continuousAt)
  refine ofPowerBounded (Perfection.mapMonoidHom p g.toMonoidHom ϖ.rootsPB) ?_ ?_
  · simpa only [Perfection.coeffMonoidHom_mapMonoidHom, coeffMonoidHom_rootsPB,
      RingHom.coe_toMonoidHom, g, RingHom.coe_restrict_apply, coe_rootPB] using
      ϖ.isPseudoUniformizer_root_zero.map hf
  · simpa only [Perfection.coeffMonoidHom_mapMonoidHom, coeffMonoidHom_rootsPB,
      RingHom.coe_toMonoidHom, map_pow, map_natCast] using map_dvd g (ϖ.rootPB_pow_dvd 0)

/-- The roots of the transported system are the images of the original roots. -/
@[simp]
theorem root_map (f : A →+* B) (hf : Continuous f) (n : ℕ) :
    (ϖ.map f hf).root n = f (ϖ.root n) := by
  simp [map, Perfection.coeffMonoidHom_mapMonoidHom]

/-- Transport along the identity preserves a compatible system. -/
@[simp]
theorem map_id : ϖ.map (RingHom.id A) continuous_id = ϖ := by
  ext n
  simp

/-- Successive transports agree with transport along the composite. -/
@[simp]
theorem map_map {C : Type*} [CommRing C] [TopologicalSpace C] [NonarchimedeanRing C]
    (f : A →+* B) (hf : Continuous f) (g : B →+* C) (hg : Continuous g) :
    (ϖ.map f hf).map g hg = ϖ.map (g.comp f) (hg.comp hf) := by
  ext n
  simp

end Transport

variable [IsTopologicalRing A] [IsHuberRing A] [IsUniform A]
  [IsTopologicalRing B] [IsHuberRing B] [IsUniform B]
  (ϖ : PseudoUniformizerRoots p A) (ψ : PseudoUniformizerRoots p B)

/-- A continuous homomorphism matching the pseudouniformisers is contractive for the
two spectral gauges. The higher roots need not match. -/
theorem gauge_map_le (f : A →+* B) (hf : Continuous f) (h : f (ϖ.root 0) = ψ.root 0) (x : A) :
    ψ.gauge (f x) ≤ ϖ.gauge x := by
  rw [gauge_eq_spectralSeminorm, gauge_eq_spectralSeminorm]
  refine spectralSeminorm_map_le _ _ f ?_ (by simpa using h) (by simp) x
  simp only [normDatum_ringOfDefinition, mem_powerBoundedSubring]
  exact fun _ ha ↦ ha.map_of_isPseudoUniformizer ϖ.isPseudoUniformizer_root_zero hf.continuousAt

/-- **The spectral gauge criterion for inducing the topology.** Only the zeroth roots
need to match. The isometric direction also supplies continuity. -/
theorem isInducing_iff_gauge_eq (f : A →+* B)
    (h₀ : f (ϖ.root 0) = ψ.root 0) :
    IsInducing f ↔ ∀ x, ψ.gauge (f x) = ϖ.gauge x := by
  constructor
  · intro hf x
    rw [gauge_eq_spectralSeminorm, gauge_eq_spectralSeminorm]
    exact spectralSeminorm_map_eq_of_isInducing _ _ f hf (by simpa using h₀) (by simp) x
  · intro he
    rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
    apply ϖ.gauge_hasBasis_nhds_zero.eq_of_same_basis
    simpa only [Set.preimage_ofPred_eq, he] using ψ.gauge_hasBasis_nhds_zero.comap f

end TauCeti.Perfectoid.PseudoUniformizerRoots
