/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.PartialHomeomorph.Basic
public import TauCeti.Topology.Order.RegionBetween

/-!
# Homeomorphisms of bands

Affine interpolation lifts a homeomorphism of bases to a homeomorphism of closed bands
when their collapse loci match. No compactness or strict endpoint separation is required.
In particular, the construction applies to bands over closed simplices whose widths vanish
on some faces. Bases can themselves be subspaces, so continuity is only required on the
actual base.

The underlying map is `TauCeti.regionBetweenMap`. Its continuity at collapsed fibres and
its inverse, identity and composition laws are supplied by the closed-band calculus.
Here we bundle the result as `Homeomorph.closedRegionBetween` and prove its functorial laws.

The same interpolation trivializes an open band: if `φ < φ'` on `s`, with both continuous on `s`,
the relative height `(t - φ x) / (φ' x - φ x)` identifies `regionBetween φ φ' s` with the prism
`s ×ˢ Ioo 0 1` (`TauCeti.regionBetweenHomeomorph`). It is the band partial homeomorphism
`PartialHomeomorph.regionBetween` over the identity of `s`, restricted to its source and target,
so no openness of `s` is needed. This is how the
open regions bounded by two graphs, such as the complementary regions of curves drawn as graphs
on a surface, are recognized as discs or annuli.

## References

* S. Łojasiewicz, *Triangulation of semi-analytic sets*, Ann. Scuola Norm. Sup. Pisa (3)
  **18** (1964), 449–474, §2, Lemmas 12 and 14.
-/

public section

open Set

namespace Homeomorph

open TauCeti

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A homeomorphism of bases lifts by affine interpolation to their closed bands if the
continuous endpoints are ordered and the collapse loci match. The inverse is interpolation
over the inverse base homeomorphism with the endpoint pairs exchanged. -/
noncomputable def closedRegionBetween (e : X ≃ₜ Y) (a b : X → ℝ) (c d : Y → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (hab : ∀ x, a x ≤ b x) (hcd : ∀ y, c y ≤ d y)
    (hcollapse : ∀ x, a x = b x ↔ c (e x) = d (e x)) :
    TauCeti.closedRegionBetween a b univ ≃ₜ TauCeti.closedRegionBetween c d univ where
  toFun p := ⟨regionBetweenMap e a b c d p,
    mapsTo_regionBetweenMap_closedRegionBetween (mapsTo_univ _ _)
      (fun y _ ↦ hcd y) p.property⟩
  invFun p := ⟨regionBetweenMap e.symm c d a b p,
    mapsTo_regionBetweenMap_closedRegionBetween (mapsTo_univ _ _)
      (fun x _ ↦ hab x) p.property⟩
  left_inv p := Subtype.ext <| regionBetweenMap_regionBetweenMap (e.symm_apply_apply _)
    (hcollapse _).mpr (mem_closedRegionBetween.mp p.property).2
  right_inv p := Subtype.ext <| regionBetweenMap_regionBetweenMap (e.apply_symm_apply _) (by
    simpa using (hcollapse (e.symm p.val.1)).mp) (mem_closedRegionBetween.mp p.property).2
  continuous_toFun := (continuousOn_regionBetweenMap e.continuous.continuousOn
    ha.continuousOn hb.continuousOn hc.continuousOn hd.continuousOn (mapsTo_univ _ _)
      (fun x _ ↦ (hcollapse x).mp)).domRestrict.codRestrict _
  continuous_invFun := (continuousOn_regionBetweenMap e.symm.continuous.continuousOn
    hc.continuousOn hd.continuousOn ha.continuousOn hb.continuousOn (mapsTo_univ _ _)
      (fun y _ ↦ by simpa using (hcollapse (e.symm y)).mpr)).domRestrict.codRestrict _

variable (e : X ≃ₜ Y) (a b : X → ℝ) (c d : Y → ℝ)
  (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
  (hab : ∀ x, a x ≤ b x) (hcd : ∀ y, c y ≤ d y)
  (hcollapse : ∀ x, a x = b x ↔ c (e x) = d (e x))

/-- The closed-band homeomorphism has the prescribed interpolation map. -/
@[simp]
theorem coe_closedRegionBetween_apply (p : TauCeti.closedRegionBetween a b univ) :
    (e.closedRegionBetween a b c d ha hb hc hd hab hcd hcollapse p : Y × ℝ) =
      regionBetweenMap e a b c d p := (rfl)

/-- Its inverse interpolates over the inverse base map. -/
@[simp]
theorem coe_closedRegionBetween_symm_apply (p : TauCeti.closedRegionBetween c d univ) :
    ((e.closedRegionBetween a b c d ha hb hc hd hab hcd hcollapse).symm p : X × ℝ) =
      regionBetweenMap e.symm c d a b p := (rfl)

/-- Exchanging the bases and endpoints gives the inverse closed-band homeomorphism. -/
theorem closedRegionBetween_symm :
    (e.closedRegionBetween a b c d ha hb hc hd hab hcd hcollapse).symm =
      e.symm.closedRegionBetween c d a b hc hd ha hb hcd hab
        (fun y ↦ by simpa using (hcollapse (e.symm y)).symm) := by
  apply Homeomorph.ext
  intro p
  apply Subtype.ext
  rw [coe_closedRegionBetween_apply, coe_closedRegionBetween_symm_apply]

/-- Identity base and endpoint data give the identity on the closed band. -/
@[simp]
theorem closedRegionBetween_refl :
    (Homeomorph.refl X).closedRegionBetween a b a b ha hb ha hb hab hab (fun _ ↦ by simp) =
      Homeomorph.refl (TauCeti.closedRegionBetween a b univ) := by
  apply Homeomorph.ext
  intro p
  apply Subtype.ext
  simpa only [coe_closedRegionBetween_apply, Homeomorph.toContinuousMap_refl, Homeomorph.refl_apply,
    id_eq] using
    regionBetweenMap_id (mem_closedRegionBetween.mp p.property).2

/-- Closed-band transfer commutes with composition of the base homeomorphisms. -/
theorem closedRegionBetween_trans (f : Y ≃ₜ Z) (u v : Z → ℝ)
    (hu : Continuous u) (hv : Continuous v) (huv : ∀ z, u z ≤ v z)
    (hcollapse' : ∀ y, c y = d y ↔ u (f y) = v (f y)) :
    (e.closedRegionBetween a b c d ha hb hc hd hab hcd hcollapse).trans
        (f.closedRegionBetween c d u v hc hd hu hv hcd huv hcollapse') =
      (e.trans f).closedRegionBetween a b u v ha hb hu hv hab huv
        (fun x ↦ (hcollapse x).trans (hcollapse' (e x))) := by
  apply Homeomorph.ext
  intro p
  apply Subtype.ext
  simp only [Homeomorph.trans_apply, coe_closedRegionBetween_apply]
  exact regionBetweenMap_comp e f a b c d u v p (hcollapse' _).mp

end Homeomorph

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {s : Set X} {φ φ' : X → ℝ}

/-- **An open band is a prism.** If `φ < φ'` on `s` and both are continuous on `s`, the open band
`regionBetween φ φ' s` is homeomorphic to `s ×ˢ Ioo 0 1` by the relative height
`(t - φ x) / (φ' x - φ x)` in each fibre. The inverse interpolates affinely,
`t ↦ φ x + t (φ' x - φ x)` (`TauCeti.coe_regionBetweenHomeomorph_apply`,
`TauCeti.coe_regionBetweenHomeomorph_symm_apply`). -/
noncomputable def regionBetweenHomeomorph (hφ : ContinuousOn φ s) (hφ' : ContinuousOn φ' s)
    (h : ∀ x ∈ s, φ x < φ' x) : regionBetween φ φ' s ≃ₜ s ×ˢ Ioo (0 : ℝ) 1 :=
  let e := ((Homeomorph.refl X).toPartialHomeomorphOfImageEq s s (image_id s)).regionBetween φ φ'
    (Function.const X 0) (Function.const X 1) hφ hφ' continuousOn_const continuousOn_const h
    fun _ _ ↦ zero_lt_one
  (Homeomorph.setCongr (PartialHomeomorph.regionBetween_source ..).symm).trans <|
    e.toHomeomorphSourceTarget.trans <| Homeomorph.setCongr <|
      (PartialHomeomorph.regionBetween_target ..).trans (regionBetween_const s 0 1)

/- The two lemmas below identify `regionBetweenHomeomorph` and its inverse with the band
interpolation maps of `PartialHomeomorph.coe_regionBetween` and
`PartialHomeomorph.coe_regionBetween_symm`. The remaining wrappers in its definition act by their
underlying maps by definition, as Mathlib records with `rfl` lemmas: `Homeomorph.setCongr` moves
no point, `PartialHomeomorph.toHomeomorphSourceTarget` restricts the partial homeomorphism, and
`Homeomorph.toPartialHomeomorphOfImageEq` of `Homeomorph.refl` is `id`. A rewrite chain through
those lemmas is not available, since the definition passes `ContinuousOn φ s` where continuity on
the source of the partial homeomorphism is expected, which also holds only by unfolding. -/

private theorem coe_regionBetweenHomeomorph_apply_eq (hφ : ContinuousOn φ s)
    (hφ' : ContinuousOn φ' s) (h : ∀ x ∈ s, φ x < φ' x) (p : regionBetween φ φ' s) :
    (regionBetweenHomeomorph hφ hφ' h p : X × ℝ) =
      regionBetweenMap id φ φ' (Function.const X 0) (Function.const X 1) p :=
  congrFun (PartialHomeomorph.coe_regionBetween ..) _

private theorem coe_regionBetweenHomeomorph_symm_apply_eq (hφ : ContinuousOn φ s)
    (hφ' : ContinuousOn φ' s) (h : ∀ x ∈ s, φ x < φ' x) (q : s ×ˢ Ioo (0 : ℝ) 1) :
    ((regionBetweenHomeomorph hφ hφ' h).symm q : X × ℝ) =
      regionBetweenMap id (Function.const X 0) (Function.const X 1) φ φ' q :=
  congrFun (PartialHomeomorph.coe_regionBetween_symm ..) _

/-- The band homeomorphism keeps the base point and records the relative height in the fibre. -/
@[simp]
theorem coe_regionBetweenHomeomorph_apply (hφ : ContinuousOn φ s) (hφ' : ContinuousOn φ' s)
    (h : ∀ x ∈ s, φ x < φ' x) (p : regionBetween φ φ' s) :
    (regionBetweenHomeomorph hφ hφ' h p : X × ℝ) =
      ((p : X × ℝ).1,
        ((p : X × ℝ).2 - φ (p : X × ℝ).1) / (φ' (p : X × ℝ).1 - φ (p : X × ℝ).1)) := by
  rw [coe_regionBetweenHomeomorph_apply_eq]
  ext <;> simp

/-- The inverse of the band homeomorphism interpolates affinely between the endpoints. -/
@[simp]
theorem coe_regionBetweenHomeomorph_symm_apply (hφ : ContinuousOn φ s)
    (hφ' : ContinuousOn φ' s) (h : ∀ x ∈ s, φ x < φ' x) (q : s ×ˢ Ioo (0 : ℝ) 1) :
    ((regionBetweenHomeomorph hφ hφ' h).symm q : X × ℝ) =
      ((q : X × ℝ).1,
        φ (q : X × ℝ).1 + (q : X × ℝ).2 * (φ' (q : X × ℝ).1 - φ (q : X × ℝ).1)) := by
  rw [coe_regionBetweenHomeomorph_symm_apply_eq]
  ext <;> simp

end TauCeti
