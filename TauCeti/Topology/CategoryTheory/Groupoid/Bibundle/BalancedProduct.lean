/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.SeparatedMap
public import Mathlib.Topology.Separation.Hausdorff
public import TauCeti.CategoryTheory.Groupoid.Bibundle.BalancedProduct
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Topology.CategoryTheory.Groupoid.Bibundle.Principal
import TauCeti.Topology.Constructions.Basic
import TauCeti.Topology.Maps.OpenQuotient

/-!
# The topology of the balanced product of groupoid actions

Let a groupoid `C` act on `p : X → C` and on `q : Y → C`, where the action on `X` is principal over
`a : X → B` (`TauCeti.GroupoidAction.IsPrincipal p a`). Let the total arrows of `C` and the spaces
`X`, `Y` and `B` carry topologies for which `a`, the division map `(x, x') ↦ x⁻¹ x'` and the action
on `Y` are continuous. This file studies the quotient topology of the balanced product
`X ×_C Y / C` (`TauCeti.GroupoidAction.BalancedProduct p q`). Neither the anchors nor the action on
`X` need to be continuous.

* If `a` is an open map, then the projection from the fibre product to the balanced product is an
  open quotient map, and the balanced product is second countable when `X` and `Y` are.
* If `σ : S → X` is continuous and `a ∘ σ` is an open embedding, for instance if `σ` is a continuous
  section of `a` over an open subset of `B`, then the slice map `(s, y) ↦ [σ s, y]`
  (`TauCeti.GroupoidAction.sliceMap`) is an open embedding.
* If `B` is Hausdorff and `q` is a separated map (`IsSeparatedMap`), for instance if `Y` is
  Hausdorff, then the orbit relation of the diagonal action is closed. If moreover `a` is an open
  map, then the balanced product is Hausdorff.

## Main results

* `TauCeti.GroupoidAction.IsPrincipal.isOpenQuotientMap_balancedProductMk`: the projection to the
  balanced product is an open quotient map.
* `TauCeti.GroupoidAction.IsPrincipal.isOpenEmbedding_sliceMap`: the slice maps are open embeddings.
* `TauCeti.GroupoidAction.IsPrincipal.isClosed_setOf_balancedProductMk_eq`,
  `TauCeti.GroupoidAction.IsPrincipal.t2Space_balancedProduct`: the Hausdorff case.

## References

* C. Blohmann, *Stacky Lie groups*, Int. Math. Res. Not. IMRN 2008, Section 2 (composition of
  bibundles).
-/

public section

open CategoryTheory Function Topology

namespace TauCeti

namespace GroupoidAction

namespace IsPrincipal

variable {C X B Y : Type*} [Category C] [TopologicalSpace (Quiver.Total C)]
  [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
  {p : X → C} {q : Y → C} [GroupoidAction C p] [GroupoidAction C q] {a : X → B}
  (hP : IsPrincipal p a) (ha : Continuous a)
  (hdiv : Continuous fun z : {z : X × X // a z.1 = a z.2} ↦ hP.div z.property)
  (hact : Continuous fun w : {w : Quiver.Total C × Y // w.1.left = q w.2} ↦
    act w.val.1 w.val.2 w.property)

variable [IsGroupoid C]

include hP ha hdiv hact

/-- **The projection to the balanced product is an open quotient map** when `a` is open. -/
theorem isOpenQuotientMap_balancedProductMk (haO : IsOpenMap a) :
    IsOpenQuotientMap (BalancedProduct.mk p q) := by
  -- The point `((x, y), x')` with `a x = a x'` is sent to the point `(x', g · y)` of the orbit of
  -- `(x, y)`, where `g` is the arrow carrying `x` to `x'`.
  let Φ (w : {w : {z : X × Y // p z.1 = q z.2} × X // a w.1.val.1 = a w.2}) :
      {z : X × Y // p z.1 = q z.2} := hP.sliceCoord id w.val.1 w.val.2 w.property
  have hΦ (w) : (Φ w).val = (w.val.2, act (hP.div w.property) w.val.1.val.2
      ((hP.div_left w.property).trans w.val.1.property)) := hP.coe_sliceCoord id _ _ _
  have hΦc : Continuous Φ := IsEmbedding.subtypeVal.continuous_iff.2 <|
    (Continuous.prodMk (by fun_prop) (hP.continuous_act_div hdiv hact (by fun_prop) (by fun_prop)
      (by fun_prop) (fun w ↦ w.property) fun w ↦ w.val.1.property)).congr fun w ↦ (hΦ w).symm
  -- The projection `((x, y), x') ↦ (x, y)` is open, as a pullback of the open map `a`.
  have hfst : IsOpenMap
      fun w : {w : {z : X × Y // p z.1 = q z.2} × X // a w.1.val.1 = a w.2} ↦ w.val.1 := by
    refine (IsOpenMap.id.prodMap haO).of_comp_eq_comp (j := fun z ↦ (z, a z.val.1))
      IsEmbedding.subtypeVal.isInducing (by fun_prop) (fun z z' h ↦ congrArg Prod.fst h)
      (funext fun w ↦ Prod.ext rfl w.property.symm) ?_
    rintro ⟨z, x⟩ ⟨z', h⟩
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    exact ⟨⟨(z', x), h⟩, rfl⟩
  -- The graph of the orbit relation is the image of `w ↦ (w.1, Φ w)`.
  let Ψ (w : {w : {z : X × Y // p z.1 = q z.2} × X // a w.1.val.1 = a w.2}) :
      {z : {z : X × Y // p z.1 = q z.2} × {z : X × Y // p z.1 = q z.2} //
        orbitSetoid (fiberProductAnchor p q) z.1 z.2} :=
    ⟨(w.val.1, Φ w), Quotient.exact (hP.mk_sliceInclusion_sliceCoord id _ _ w.property).symm⟩
  refine (Setoid.isOpenQuotientMap_quotientMk_iff _).2 <|
    .of_comp (f := Ψ) ((Continuous.prodMk (by fun_prop) hΦc).subtype_mk _) ?_ hfst
  rintro ⟨⟨z, z'⟩, h⟩
  obtain ⟨h₁, h₂⟩ := (BalancedProduct.mk_eq_mk_iff_of_isPrincipal hP).1 (Quotient.sound h)
  exact ⟨⟨(z, z'.val.1), h₁⟩, Subtype.ext <| Prod.ext rfl <| Subtype.ext <|
    (hΦ _).trans (Prod.ext rfl h₂)⟩

/-- **The slice maps are open embeddings.** If `σ : S → X` is continuous and `a ∘ σ` is an open
embedding, then `(s, y) ↦ [σ s, y]` identifies the slice of `σ` with an open subset of the balanced
product. -/
theorem isOpenEmbedding_sliceMap {S : Type*} [TopologicalSpace S] {σ : S → X} (hσ : Continuous σ)
    (haσ : IsOpenEmbedding (a ∘ σ)) : IsOpenEmbedding (sliceMap p q σ) := by
  have hc : Continuous (sliceInclusion p q σ) :=
    hσ.mapPullback (f₁ := fun s ↦ p (σ s)) (g₁ := q) (mapY := id) continuous_id
  refine .of_continuous_injective_isOpenMap ((continuous_quotient_mk'.comp hc).congr fun w ↦
      (sliceMap_apply p q σ w).symm) (hP.sliceMap_injective haσ.injective) fun O hO ↦ ?_
  -- The preimage in the fibre product of the image of `O` is the set of points `(x, y)` with `a x`
  -- in the range of `a ∘ σ` and with coordinates in `O`.
  let V : Set {z : X × Y // p z.1 = q z.2} := {z | a z.val.1 ∈ Set.range (a ∘ σ)}
  have hV : IsOpen V := haσ.isOpen_range.preimage (by fun_prop)
  let s (z : V) : S := haσ.isEmbedding.toHomeomorph.symm ⟨a z.val.val.1, z.property⟩
  have hs (z : V) : a z.val.val.1 = a (σ (s z)) :=
    (congrArg Subtype.val (haσ.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, z.property⟩)).symm
  have hsc : Continuous s :=
    haσ.isEmbedding.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  have hr : Continuous fun z : V ↦ hP.sliceCoord σ z.val (s z) (hs z) :=
    IsEmbedding.subtypeVal.continuous_iff.2 <|
      (hsc.prodMk (hP.continuous_act_div hdiv hact (by fun_prop) (hσ.comp hsc) (by fun_prop) hs
        fun z ↦ z.val.property)).congr fun z ↦ (hP.coe_sliceCoord σ z.val (s z) (hs z)).symm
  have hpre : BalancedProduct.mk p q ⁻¹' (sliceMap p q σ '' O) =
      Subtype.val '' ((fun z : V ↦ hP.sliceCoord σ z.val (s z) (hs z)) ⁻¹' O) := by
    ext z
    constructor
    · rintro ⟨w, hw, hwz⟩
      let z' : V := ⟨z, w.val.1, ((hP.sliceMap_eq_mk_iff σ).1 hwz).1.symm⟩
      have he : hP.sliceCoord σ z (s z') (hs z') = w :=
        hP.sliceMap_injective haσ.injective <| (sliceMap_apply p q σ _).trans <|
          (hP.mk_sliceInclusion_sliceCoord σ z (s z') (hs z')).trans hwz.symm
      exact ⟨z', Set.mem_preimage.2 (he.symm ▸ hw), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hz, (sliceMap_apply _ _ _ _).trans (hP.mk_sliceInclusion_sliceCoord σ _ _ (hs z))⟩
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  exact hpre ▸ hV.isOpenMap_subtypeVal _ (hO.preimage hr)

/-- The balanced product is second countable when both factors are and `a` is open. -/
theorem secondCountableTopology_balancedProduct (haO : IsOpenMap a) [SecondCountableTopology X]
    [SecondCountableTopology Y] : SecondCountableTopology (BalancedProduct p q) :=
  have : SecondCountableTopology {z : X × Y // p z.1 = q z.2} :=
    IsEmbedding.subtypeVal.secondCountableTopology
  (hP.isOpenQuotientMap_balancedProductMk ha hdiv hact haO).secondCountableTopology

variable [T2Space B] (hq : IsSeparatedMap q)

include hq

/-- **The orbit relation of the diagonal action is closed** when `B` is Hausdorff and `q` is
separated, that is, distinct points in the same fibre of `q` have disjoint neighbourhoods. No
separation of `X`, of `Y` or of the space of arrows is needed. -/
theorem isClosed_setOf_balancedProductMk_eq :
    IsClosed {z : {z : X × Y // p z.1 = q z.2} × {z : X × Y // p z.1 = q z.2} |
      BalancedProduct.mk p q z.1 = BalancedProduct.mk p q z.2} := by
  let S := {z : {z : X × Y // p z.1 = q z.2} × {z : X × Y // p z.1 = q z.2} |
    a z.1.val.1 = a z.2.val.1}
  have hS : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  -- On the closed set `S` of pairs with `a x = a x'`, the relation is `(x⁻¹ x') · y = y'`.
  have h : Continuous fun z : S ↦ act (hP.div z.property) z.val.1.val.2
      ((hP.div_left z.property).trans z.val.1.property) :=
    hP.continuous_act_div hdiv hact (by fun_prop) (by fun_prop) (by fun_prop)
      (fun z ↦ z.property) fun z ↦ z.val.1.property
  -- Both sides lie in the fibre of `q` over `p x'`.
  have hqe : (q ∘ fun z : S ↦ act (hP.div z.property) z.val.1.val.2
      ((hP.div_left z.property).trans z.val.1.property)) = q ∘ fun z : S ↦ z.val.2.val.2 :=
    funext fun z ↦ (p_act _ _ _).trans ((hP.div_right z.property).trans z.val.2.property)
  convert hS.isClosedMap_subtypeVal _ (hq.isClosed_eqLocus h (by fun_prop) hqe) using 1
  ext z
  simp only [Set.mem_ofPred_eq, BalancedProduct.mk_eq_mk_iff_of_isPrincipal hP]
  exact ⟨fun ⟨h, h₂⟩ ↦ ⟨⟨z, h⟩, h₂, rfl⟩, fun ⟨w, h, hw⟩ ↦ hw ▸ ⟨w.property, h⟩⟩

/-- **The balanced product is Hausdorff** when `B` is Hausdorff, `q` is separated and `a` is open,
even if the space of arrows is not Hausdorff. -/
theorem t2Space_balancedProduct (haO : IsOpenMap a) : T2Space (BalancedProduct p q) :=
  (t2Space_iff_of_isOpenQuotientMap
    (hP.isOpenQuotientMap_balancedProductMk ha hdiv hact haO)).2
      (hP.isClosed_setOf_balancedProductMk_eq ha hdiv hact hq)

end IsPrincipal

end GroupoidAction

end TauCeti
