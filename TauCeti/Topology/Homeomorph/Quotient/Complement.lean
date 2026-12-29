/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Defs

import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Restricting a quotient to a complement

`Topology.IsQuotientMap.exists_homeomorph_compl_image_of_singleton_fibers` identifies the
complement of a subset with the complement of its image when that image is closed and the fibers
through exterior points are singletons. The subset is a union of fibers, so the quotient restricts
by `Topology.IsQuotientMap.restrictPreimage_isOpen` to an injective quotient map. The result also
gives the pointwise formula for the resulting homeomorphism.
-/

public section

open Set

namespace Topology.IsQuotientMap

universe u v

/-- A quotient map with singleton fibers through the complement of `S` restricts to a
homeomorphism onto the complement of its image, provided the image of `S` is closed. -/
theorem exists_homeomorph_compl_image_of_singleton_fibers {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {q : X → Y} (hq : IsQuotientMap q) {S : Set X}
    (hclosed : IsClosed (q '' S)) (hFiber : ∀ x ∈ Sᶜ, ∀ y, q y = q x → y = x) :
    ∃ e : ↥(Sᶜ) ≃ₜ ↥((q '' S)ᶜ), ∀ x, (e x).val = q x.val := by
  have hS : q ⁻¹' (q '' S) = S := by
    refine subset_antisymm ?_ (subset_preimage_image q S)
    rintro x ⟨y, hy, heq⟩
    by_contra hx
    exact hx (hFiber x hx y heq ▸ hy)
  have hV : q ⁻¹' (q '' S)ᶜ = Sᶜ := by rw [preimage_compl, hS]
  let r := ((q '' S)ᶜ).restrictPreimage q
  have hr : Function.Injective r := (mapsTo_preimage q ((q '' S)ᶜ)).restrict_inj.mpr <| by
    intro x _ y hy hxy
    exact hFiber y (hV ▸ hy) x hxy
  have hHomeo : IsHomeomorph r := isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨hq.restrictPreimage_isOpen hclosed.isOpen_compl, hr⟩
  refine ⟨(Homeomorph.setCongr hV.symm).trans (hHomeo.homeomorph r), ?_⟩
  intro x
  simp only [Homeomorph.trans_apply, IsHomeomorph.homeomorph_apply, r, Set.restrictPreimage_coe,
    Homeomorph.setCongr_apply]

end Topology.IsQuotientMap
