/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair.Category
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Invariant
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair.Basic

/-!
# Tilting an invariant Huber pair

For a finite group acting on a complete Hausdorff uniform Tate ring, `Pair.tiltInvariantPairIso`
identifies the tilt of the invariant pair with the invariant pair of the tilt, whenever both
tilts are Tate. In particular this applies to perfectoid Tate rings and their fixed rings.
The comparison intertwines the two inclusions, so passing to a quotient chart and tilting give
the same structural map. It works for arbitrary rings of integral elements: the two plus rings
are both detected by sharp in the original ring.

## References

* P. Scholze, *Étale cohomology of diamonds*, Lemma 3.11.
-/

public section

open CategoryTheory TauCeti.Perfectoid

namespace TauCeti.Huber.Pair

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [UniformSpace A]
  [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
  [IsUniform A] [Fact (IsTopologicallyNilpotent (p : A))]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G A] [ContinuousConstSMul G A]
  [IsTateRing (uniformTilt p A)] [IsTateRing (uniformTilt p (FixedPoints.subring A G))]

/-- The fixed-point comparison identifies the two integral structures. -/
theorem fixedPointsEquiv_mem_invariantPair_tilt_plus_iff {P : Pair A}
    {x : uniformTilt p (FixedPoints.subring A G)} :
    uniformTilt.fixedPointsEquiv p A G x ∈ (invariantPair G (P.tilt (p := p))).plus ↔
      x ∈ ((invariantPair G P).tilt (p := p)).plus := by
  simp only [mem_invariantPair_plus, tilt_plus, uniformTilt.mem_plusSubring_iff_coeff_zero,
    uniformTilt.coe_fixedPointsEquiv_apply, uniformTilt.coeff_map, Subring.subtype_apply]

variable (p G)

/-- **Tilting commutes with finite group invariants**, as an isomorphism of Huber pairs.
There is no restriction on the group order. -/
noncomputable def tiltInvariantPairIso (P : Pair A) :
    HuberPairCat.of ((invariantPair G P).tilt (p := p)) ≅
      HuberPairCat.of (invariantPair G (P.tilt (p := p))) := by
  let e := uniformTilt.fixedPointsEquiv p A G
  have hc := e.toEquiv.isHomeomorph_iff.mp uniformTilt.isHomeomorph_fixedPointsEquiv
  exact
    { hom := HuberPairCat.ofHom
        { toRingHom := e.toRingHom
          continuous_toRingHom := hc.1
          map_mem_plus := fun _ hx ↦ fixedPointsEquiv_mem_invariantPair_tilt_plus_iff.mpr hx }
      inv := HuberPairCat.ofHom
        { toRingHom := e.symm.toRingHom
          continuous_toRingHom := hc.2
          map_mem_plus := fun x hx ↦ fixedPointsEquiv_mem_invariantPair_tilt_plus_iff.mp
            (by simpa only [e, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] using hx) }
      hom_inv_id := by ext x; simp
      inv_hom_id := by ext x; simp }

/-- The comparison acts by the fixed-point equivalence on the underlying rings. -/
@[simp]
theorem tiltInvariantPairIso_hom_toRingHom (P : Pair A) :
    (P.tiltInvariantPairIso p G).hom.hom.toRingHom =
      (uniformTilt.fixedPointsEquiv p A G).toRingHom := (rfl)

/-- The inverse comparison sends an invariant sequence to its sequence of fixed elements. -/
@[simp]
theorem tiltInvariantPairIso_inv_toRingHom (P : Pair A) :
    (P.tiltInvariantPairIso p G).inv.hom.toRingHom =
      (uniformTilt.fixedPointsEquiv p A G).symm.toRingHom := (rfl)

/-- Following the comparison by the inclusion of invariants is the tilted inclusion. -/
@[reassoc (attr := simp)]
theorem tiltInvariantPairIso_hom_inclusion (P : Pair A) :
    (P.tiltInvariantPairIso p G).hom ≫ HuberPairCat.ofHom (invariantPair.inclusion G P.tilt) =
      HuberPairCat.ofHom ((invariantPair.inclusion G P).tilt (p := p)) := by
  apply HuberPairCat.hom_ext
  refine RingHom.ext fun x ↦ ?_
  simp [Algebra.algebraMap_ofSubring]

end TauCeti.Huber.Pair
