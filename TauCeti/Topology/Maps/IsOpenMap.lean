/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.OrderClosed
import TauCeti.Data.Set.Prod
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Open maps: iterates, homeomorphisms onto images and fiber maxima

Every iterate `f^[n]` of an open map `f` is an open map (`IsOpenMap.iterate`), the open-map
counterpart of Mathlib's `Continuous.iterate`.

An open map that is continuous and injective on an open set `s` is an open embedding on `s`
(`IsOpenMap.isOpenEmbedding_domRestrict`), so it identifies `s` with its image
(`IsOpenMap.homeomorphImage`). This is the form in which a covering
map, such as the quotient map from `ℝⁿ` to a torus, identifies an open set of the cover on which it
is injective with its image downstairs. It is the open-map counterpart of Mathlib's
`Topology.IsEmbedding.homeomorphImage`, which needs `f` to be an embedding everywhere.

For a continuous open map and a continuous height into a preorder with closed order relation,
the points at least as high as every point in their fiber form a closed set
(`IsOpenMap.isClosed_setOf_isMaxOn_fiber`).

The disjoint union of the members of an open cover maps to the space by an open quotient map
(`isOpenQuotientMap_sigma_val_of_isOpen`).
-/

public section

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every iterate `f^[n]` of an open map `f` is an open map. -/
theorem IsOpenMap.iterate {f : X → X} (h : IsOpenMap f) (n : ℕ) : IsOpenMap f^[n] :=
  Nat.recOn n IsOpenMap.id fun _ ihn ↦ h.comp ihn

/-- The map from the disjoint union of the members of an open cover to the space is an open quotient
map. -/
theorem isOpenQuotientMap_sigma_val_of_isOpen {ι : Type*} {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    IsOpenQuotientMap fun x : Σ i, U i ↦ (x.2 : X) where
  surjective x := let ⟨i, hi⟩ := hcover x; ⟨⟨i, x, hi⟩, rfl⟩
  continuous := continuous_sigma fun _ ↦ continuous_subtypeVal
  isOpenMap := isOpenMap_sigma.2 fun i ↦ (hU i).isOpenMap_subtypeVal

namespace IsOpenMap

variable {f : X → Y} {s : Set X}

/-- The restriction of an open map `f` to an open set `s` on which it is continuous and injective
is an open embedding. -/
theorem isOpenEmbedding_domRestrict (hf : IsOpenMap f) (hc : ContinuousOn f s) (hs : IsOpen s)
    (hinj : InjOn f s) : IsOpenEmbedding (s.domRestrict f) :=
  .of_continuous_injective_isOpenMap hc.domRestrict hinj.injective (hf.domRestrict hs)

/-- An open map `f` that is continuous and injective on an open set `s` restricts to a
homeomorphism from `s` onto its image `f '' s`. -/
noncomputable def homeomorphImage (hf : IsOpenMap f) (hc : ContinuousOn f s) (hs : IsOpen s)
    (hinj : InjOn f s) : s ≃ₜ f '' s :=
  (hf.isOpenEmbedding_domRestrict hc hs hinj).isEmbedding.toHomeomorph.trans <|
    .setCongr (range_domRestrict f s)

/-- The homeomorphism `s ≃ₜ f '' s` is `f`. -/
@[simp]
theorem coe_homeomorphImage_apply (hf : IsOpenMap f) (hc : ContinuousOn f s) (hs : IsOpen s)
    (hinj : InjOn f s) (x : s) : (hf.homeomorphImage hc hs hinj x : Y) = f x := by
  rw [homeomorphImage, Homeomorph.trans_apply, Homeomorph.setCongr_apply]
  simp

/-- The inverse of the homeomorphism `s ≃ₜ f '' s` is a right inverse of `f` on `f '' s`. -/
theorem apply_coe_homeomorphImage_symm_apply (hf : IsOpenMap f) (hc : ContinuousOn f s)
    (hs : IsOpen s) (hinj : InjOn f s) (y : f '' s) :
    f ((hf.homeomorphImage hc hs hinj).symm y : X) = y := by
  rw [← coe_homeomorphImage_apply hf hc hs hinj, Homeomorph.apply_symm_apply]

/-- For a continuous open map and a continuous height into a preorder with closed order
relation, the points at least as high as every point in their fiber form a closed set. -/
theorem isClosed_setOf_isMaxOn_fiber {H : Type*} [Preorder H] [TopologicalSpace H]
    [OrderClosedTopology H] {h : X → H} (hf : IsOpenMap f) (hc : Continuous f)
    (hh : Continuous h) : IsClosed {x | IsMaxOn h (f ⁻¹' {f x}) x} := by
  let F : Set (X × X) := {p | h p.1 ≤ h p.2}
  have hF : IsClosed F := isClosed_le (hh.comp continuous_fst) (hh.comp continuous_snd)
  let W := (fun z ↦ (f z, z)) ⁻¹' kernImage (Prod.map f id) F
  have hW : IsClosed W :=
    (isOpenMap_iff_kernImage.mp (hf.prodMap IsOpenMap.id) hF).preimage
      (hc.prodMk continuous_id)
  have hEq : W = {x | IsMaxOn h (f ⁻¹' {f x}) x} := by
    ext x
    simp only [W, mem_preimage, mk_mem_kernImage_prodMap_id, F, mem_ofPred_eq,
      isMaxOn_iff, mem_singleton_iff]
  exact hEq ▸ hW

end IsOpenMap
