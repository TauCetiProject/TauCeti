/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Normalizer
public import TauCeti.Topology.MetricSpace.IsometricSMul
public import TauCeti.Topology.MetricSpace.Orbit.Quotient
import TauCeti.GroupTheory.GroupAction.Orbit.Normalizer

/-!
# Isometries induced by the normalizer quotient

If the normalizer of a subgroup `H ≤ G` acts by isometries on a pseudometric space `X`,
the native action of `N(H) / H` on the orbit space `X / H` is isometric. No freeness,
discreteness or closedness of the orbits is required. The isometric-action property is
provided as a theorem, to be installed locally with the corresponding native action.

The distance argument adapts the fiber-image proof of
`distance_eq_of_halfPlane_isometry_lift` in the Apache-2.0 public formalization
[shuxuezhuyi/lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/GeodesicRigidity/Chapter07/SurfaceDescent.lean).
Here the fibers are subgroup orbits, and conjugation by a normalizer element identifies them.
-/

public section

noncomputable section

namespace Subgroup

/-- A subgroup acts by isometries if its normalizer does. -/
theorem isIsometricSMul_of_normalizer {G X : Type*} [Group G] [PseudoEMetricSpace X]
    [SMul G X] (H : Subgroup G) [IsIsometricSMul (normalizer (H : Set G)) X] :
    IsIsometricSMul H X :=
  ⟨fun g ↦ isometry_smul X (⟨g, H.le_normalizer g.property⟩ : normalizer (H : Set G))⟩

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]

/-- The native normalizer-quotient action on an orbit space is isometric whenever the
normalizer acts by isometries on the original space. -/
theorem isIsometricSMul_normalizerQuotient_orbitRelQuotient (H : Subgroup G)
    [IsIsometricSMul (normalizer (H : Set G)) X] :
    let := H.isIsometricSMul_of_normalizer (X := X)
    let := TauCeti.MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
    IsIsometricSMul H.normalizerQuotient (MulAction.orbitRel.Quotient H X) := by
  let := H.isIsometricSMul_of_normalizer (X := X)
  let := TauCeti.MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
  refine ⟨fun q ↦ ?_⟩
  obtain ⟨n, rfl⟩ := H.normalizerQuotientMk_surjective q
  refine Isometry.of_dist_eq fun x y ↦ ?_
  induction x, y using Quotient.inductionOn₂ with | h x y => ?_
  rw [H.normalizerQuotientMk_apply,
    TauCeti.MulAction.normalizerQuotientOrbitRelQuotient_smul_mk,
    TauCeti.MulAction.normalizerQuotientOrbitRelQuotient_smul_mk,
    MulAction.orbitRel.Quotient.dist_mk_mk_eq_infDist,
    MulAction.orbitRel.Quotient.dist_mk_mk_eq_infDist]
  rw [← H.image_smul_orbit_of_mem_normalizer n.property y]
  exact Metric.infDist_image (isometry_smul X n)

/-- The normalizer quotient acts on the pseudometric orbit space through its isometry group. -/
def normalizerQuotientOrbitRelQuotientIsometryHom (H : Subgroup G)
    [IsIsometricSMul (normalizer (H : Set G)) X] :
    let := H.isIsometricSMul_of_normalizer (X := X)
    H.normalizerQuotient →*
      (MulAction.orbitRel.Quotient H X ≃ᵢ MulAction.orbitRel.Quotient H X) := by
  let := H.isIsometricSMul_of_normalizer (X := X)
  let := TauCeti.MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
  let := H.isIsometricSMul_normalizerQuotient_orbitRelQuotient (X := X)
  exact IsometryEquiv.constSMulHom H.normalizerQuotient (MulAction.orbitRel.Quotient H X)

/-- A normalizer representative induces the isometry that translates orbit representatives. -/
@[simp]
theorem normalizerQuotientOrbitRelQuotientIsometryHom_mk_apply (H : Subgroup G)
    [IsIsometricSMul (normalizer (H : Set G)) X]
    (n : normalizer (H : Set G)) (x : X) :
    let := H.isIsometricSMul_of_normalizer (X := X)
    H.normalizerQuotientOrbitRelQuotientIsometryHom (X := X) (n : H.normalizerQuotient)
        (Quotient.mk'' x) = Quotient.mk'' ((n : G) • x) := by
  simpa only [normalizerQuotientOrbitRelQuotientIsometryHom,
    IsometryEquiv.constSMulHom_apply, IsometryEquiv.constSMul_apply] using
    TauCeti.MulAction.normalizerQuotientOrbitRelQuotient_smul_mk H n x

end Subgroup
