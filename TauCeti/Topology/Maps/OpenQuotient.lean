/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.Maps.OpenQuotient
public import TauCeti.Data.Setoid.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Quotient
import TauCeti.Data.Set.Image

/-!
# Open quotient maps

An open quotient map `π : X → Y` commutes with taking frontiers of saturated sets: if `A` is the
full preimage of its image, the frontier of `π '' A` is the image of the frontier of `A`. This is
what lets a decomposition of `X` into pieces meeting along their frontiers descend to a quotient.
Likewise, preimages under an open quotient map commute with `coborder`, so local closedness
descends along open quotient maps (`IsOpenQuotientMap.isLocallyClosed_preimage_iff`), and so does
continuity on a set (`IsOpenQuotientMap.continuousOn_comp_iff`).

The disjoint union of the members of an open cover maps to the space by an open quotient map
(`TauCeti.isOpenQuotientMap_sigma_val_of_isOpen`).

Every homeomorphism is an open quotient map (`IsHomeomorph.isOpenQuotientMap`), and discrete
topologies descend along coinducing, quotient, and open quotient maps
(`Topology.IsCoinducing.discreteTopology`, `Topology.IsQuotientMap.discreteTopology`,
`IsOpenQuotientMap.discreteTopology`). Quotient maps restrict over open subsets of their codomain,
stated for a commutative square (`Topology.IsQuotientMap.of_isOpenMap_of_injective`).

For a `Setoid X`, coordinate swap gives an involutive homeomorphism `Setoid.swapHomeomorph` of its
graph `{q : X × X // r q.1 q.2}`, making openness and the generalizing property symmetric between
the two projections (`Setoid.isOpenMap_snd_iff_fst`, `Setoid.generalizingMap_snd_iff_fst`). When a
projection is generalizing, saturations of subsets stable under generalization, such as open
subsets, are again stable under generalization
(`StableUnderGeneralization.preimage_image_quotientMk`). A projection is open exactly when
`Quotient.mk r` is an open (quotient) map (`Setoid.isOpenMap_quotientMk_iff`,
`Setoid.isOpenQuotientMap_quotientMk_iff`). In that case, restricting `r` to any open subset
`W ⊆ X` preserves openness of the first projection (`IsOpen.isOpenMap_fst_comap`), and the
quotient of `W` by the restricted equivalence relation is homeomorphic to its image
`Quotient.mk r '' W` (`IsOpen.quotientComapHomeomorphImage`), without requiring `W` to be
saturated. The orbit relation of a group acting by homeomorphisms has open projections
(`TauCeti.MulAction.isOpenMap_fst_orbitRel`).
-/

public section

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}

/-- The frontier of the image of a saturated set under an open quotient map is the image of its
frontier. -/
theorem IsOpenQuotientMap.frontier_image_of_preimage_image_eq (hπ : IsOpenQuotientMap π)
    {A : Set X} (hA : π ⁻¹' (π '' A) = A) : frontier (π '' A) = π '' frontier A := by
  rw [← image_preimage_eq (frontier (π '' A)) hπ.surjective,
    hπ.isOpenMap.preimage_frontier_eq_frontier_preimage hπ.continuous, hA]

/-- Under an open quotient map, a set has locally closed preimage if and only if it is locally
closed. -/
theorem IsOpenQuotientMap.isLocallyClosed_preimage_iff (hπ : IsOpenQuotientMap π) {s : Set Y} :
    IsLocallyClosed (π ⁻¹' s) ↔ IsLocallyClosed s := by
  rw [isLocallyClosed_iff_isOpen_coborder, isLocallyClosed_iff_isOpen_coborder,
    coborder_preimage hπ.isOpenMap hπ.continuous, ← hπ.isQuotientMap.isOpen_preimage]

/-- A function on the codomain of an open quotient map is continuous on a set exactly when its
composite with the map is continuous on the preimage of the set. -/
theorem IsOpenQuotientMap.continuousOn_comp_iff (hπ : IsOpenQuotientMap π) {Z : Type*}
    [TopologicalSpace Z] {g : Y → Z} {s : Set Y} :
    ContinuousOn (g ∘ π) (π ⁻¹' s) ↔ ContinuousOn g s := by
  refine ⟨fun h y hy ↦ ?_, fun h ↦ h.comp hπ.continuous.continuousOn (mapsTo_preimage π s)⟩
  obtain ⟨x, rfl⟩ := hπ.surjective y
  have hx : Filter.Tendsto g (Filter.map π (𝓝[π ⁻¹' s] x)) (𝓝 (g (π x))) := h x hy
  rwa [nhdsWithin, Filter.map_inf_principal_preimage, hπ.map_nhds_eq] at hx

/-- A homeomorphism is an open quotient map. -/
theorem IsHomeomorph.isOpenQuotientMap (hπ : IsHomeomorph π) : IsOpenQuotientMap π :=
  ⟨hπ.surjective, hπ.continuous, hπ.isOpenMap⟩

namespace TauCeti

/-- The map from the disjoint union of the members of an open cover to the space is an open quotient
map. -/
theorem isOpenQuotientMap_sigma_val_of_isOpen {ι : Type*} {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    IsOpenQuotientMap fun x : Σ i, U i ↦ (x.2 : X) where
  surjective x := let ⟨i, hi⟩ := hcover x; ⟨⟨i, x, hi⟩, rfl⟩
  continuous := continuous_sigma fun _ ↦ continuous_subtypeVal
  isOpenMap := isOpenMap_sigma.2 fun i ↦ (hU i).isOpenMap_subtypeVal

end TauCeti

/-- A coinducing map out of a discrete space has discrete codomain. -/
theorem Topology.IsCoinducing.discreteTopology [DiscreteTopology X]
    (hπ : Topology.IsCoinducing π) : DiscreteTopology Y := by
  rw [discreteTopology_iff_forall_isOpen]
  exact fun s ↦ hπ.isOpen_preimage.mp (isOpen_discrete _)

/-- A quotient map out of a discrete space has discrete codomain. -/
theorem Topology.IsQuotientMap.discreteTopology [DiscreteTopology X]
    (hπ : Topology.IsQuotientMap π) : DiscreteTopology Y :=
  hπ.isCoinducing.discreteTopology

/-- An open quotient map out of a discrete space has discrete codomain. -/
theorem IsOpenQuotientMap.discreteTopology [DiscreteTopology X]
    (hπ : IsOpenQuotientMap π) : DiscreteTopology Y :=
  hπ.isQuotientMap.discreteTopology

/-- **A quotient map restricts to a quotient map over an open subset of its codomain.** In a
commutative square `j ∘ p' = p ∘ i` with `p` a quotient map, `p'` continuous, `i` open and `j`
continuous and injective, if the range of `i` contains the preimage under `p` of the range of `j`,
then `p'` is a quotient map. For subspaces this is `Topology.IsQuotientMap.restrictPreimage_isOpen`.
-/
theorem Topology.IsQuotientMap.of_isOpenMap_of_injective {X' Y' : Type*} [TopologicalSpace X']
    [TopologicalSpace Y'] {p' : X' → Y'} {i : X' → X} {j : Y' → Y} (hπ : IsQuotientMap π)
    (hp' : Continuous p') (hi : IsOpenMap i) (hj : Continuous j) (hj' : Function.Injective j)
    (hsq : ∀ x, j (p' x) = π (i x)) (hrange : π ⁻¹' range j ⊆ range i) : IsQuotientMap p' := by
  refine ⟨isCoinducing_iff.2 fun W ↦ ⟨fun hW ↦ ?_, fun hW ↦ hW.preimage hp'⟩, fun y ↦ ?_⟩
  · have := hπ.isOpen_preimage.1
      ((hj'.preimage_image_eq_image_preimage hsq hrange W).symm ▸ hi _ hW)
    simpa only [preimage_image_eq _ hj'] using this.preimage hj
  · obtain ⟨x, hx⟩ := hπ.surjective (j y)
    obtain ⟨x, rfl⟩ := hrange ⟨y, hx.symm⟩
    exact ⟨x, hj' ((hsq x).trans hx)⟩

namespace Setoid

/-- Swapping coordinates is an involutive homeomorphism on `{q : X × X // r q.1 q.2}`. -/
def swapHomeomorph (r : Setoid X) :
    {q : X × X // r q.1 q.2} ≃ₜ {q : X × X // r q.1 q.2} :=
  (Homeomorph.prodComm X X).subtype fun _ ↦ ⟨r.symm, r.symm⟩

@[simp]
theorem coe_swapHomeomorph (r : Setoid X) (q : {q : X × X // r q.1 q.2}) :
    (r.swapHomeomorph q : X × X) = q.val.swap :=
  (rfl)

@[simp]
theorem swapHomeomorph_symm (r : Setoid X) : r.swapHomeomorph.symm = r.swapHomeomorph :=
  (rfl)

/-- The first coordinate after `Setoid.swapHomeomorph` is the second coordinate. -/
theorem fst_swapHomeomorph (r : Setoid X) (q : {q : X × X // r q.1 q.2}) :
    (r.swapHomeomorph q).val.1 = q.val.2 :=
  (rfl)

/-- The second coordinate after `Setoid.swapHomeomorph` is the first coordinate. -/
theorem snd_swapHomeomorph (r : Setoid X) (q : {q : X × X // r q.1 q.2}) :
    (r.swapHomeomorph q).val.2 = q.val.1 :=
  (rfl)

/-- On the graph of an equivalence relation, the second projection is an open map if and only if
the first projection is. -/
theorem isOpenMap_snd_iff_fst (r : Setoid X) :
    IsOpenMap (fun q : {q : X × X // r q.1 q.2} ↦ q.val.2) ↔
      IsOpenMap (fun q : {q : X × X // r q.1 q.2} ↦ q.val.1) := by
  have heq : (fun q : {q : X × X // r q.1 q.2} ↦ q.val.2) =
      (fun q : {q : X × X // r q.1 q.2} ↦ q.val.1) ∘ r.swapHomeomorph :=
    funext fun q ↦ (r.fst_swapHomeomorph q).symm
  rw [heq]
  exact r.swapHomeomorph.comp_isOpenMap_iff'

/-- On the graph of an equivalence relation, the second projection is generalizing if and only if
the first projection is. -/
theorem generalizingMap_snd_iff_fst (r : Setoid X) :
    GeneralizingMap (fun q : {q : X × X // r q.1 q.2} ↦ q.val.2) ↔
      GeneralizingMap (fun q : {q : X × X // r q.1 q.2} ↦ q.val.1) := by
  have heq : (fun q : {q : X × X // r q.1 q.2} ↦ q.val.2) =
      (fun q : {q : X × X // r q.1 q.2} ↦ q.val.1) ∘ r.swapHomeomorph :=
    funext fun q ↦ (r.fst_swapHomeomorph q).symm
  rw [heq]
  exact ⟨fun h ↦ by simpa [Function.comp_def] using
      r.swapHomeomorph.isOpenEmbedding.generalizingMap.comp h,
    fun h ↦ r.swapHomeomorph.isOpenEmbedding.generalizingMap.comp h⟩

/-- `Quotient.mk r` is an open map if and only if the first projection from
`{q : X × X // r q.1 q.2}` is an open map. -/
theorem isOpenMap_quotientMk_iff (r : Setoid X) :
    IsOpenMap (Quotient.mk r) ↔ IsOpenMap fun q : {q : X × X // r q.1 q.2} ↦ q.val.1 := by
  refine ⟨fun hq O hO ↦ ?_, fun hs U hU ↦ isQuotientMap_quot_mk.isOpen_preimage.mp <|
    (r.preimage_image_quotientMk U).symm ▸ (r.isOpenMap_snd_iff_fst.mpr hs) _
      (hU.preimage (continuous_fst.comp continuous_subtypeVal))⟩
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.mp hO
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨⟨⟨x, y⟩, hxy⟩, hxyO, rfl⟩
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hO' x y hxyO
  refine Filter.mem_of_superset ((hU.inter ((hq V hV).preimage continuous_quot_mk)).mem_nhds
    ⟨hxU, y, hyV, Quotient.sound (r.symm hxy)⟩) ?_
  rintro z ⟨hzU, v, hvV, hvz⟩
  exact ⟨⟨(z, v), r.symm (Quotient.exact hvz)⟩, hUV ⟨hzU, hvV⟩, rfl⟩

/-- `Quotient.mk r` is an open quotient map if and only if the first projection from
`{q : X × X // r q.1 q.2}` is an open map. -/
theorem isOpenQuotientMap_quotientMk_iff (r : Setoid X) :
    IsOpenQuotientMap (Quotient.mk r) ↔
      IsOpenMap fun q : {q : X × X // r q.1 q.2} ↦ q.val.1 :=
  ⟨fun h ↦ r.isOpenMap_quotientMk_iff.mp h.isOpenMap,
    fun hs ↦ ⟨Quotient.mk_surjective, continuous_quot_mk, r.isOpenMap_quotientMk_iff.mpr hs⟩⟩

end Setoid

/-- If a group acts on a space by homeomorphisms, the first projection from the graph of the orbit
relation is open. -/
@[to_additive TauCeti.AddAction.isOpenMap_fst_orbitRel /-- If an additive group acts on a space by
homeomorphisms, the first projection from the graph of the orbit relation is open. -/]
theorem TauCeti.MulAction.isOpenMap_fst_orbitRel (G X : Type*) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    IsOpenMap fun q : {q : X × X // MulAction.orbitRel G X q.1 q.2} ↦ q.val.1 :=
  (MulAction.orbitRel G X).isOpenMap_quotientMk_iff.mp
    MulAction.isOpenQuotientMap_quotientMk.isOpenMap

/-- When the first projection from `{q : X × X // r q.1 q.2}` is generalizing, the saturation of
every subset `W ⊆ X` that is stable under generalization (for instance, every open subset) is again
stable under generalization. -/
theorem StableUnderGeneralization.preimage_image_quotientMk {r : Setoid X} {W : Set X}
    (hW : StableUnderGeneralization W)
    (hs_gen : GeneralizingMap fun q : {q : X × X // r q.1 q.2} ↦ q.val.1) :
    StableUnderGeneralization (Quotient.mk r ⁻¹' (Quotient.mk r '' W)) := by
  rw [r.preimage_image_quotientMk]
  exact (hW.preimage (continuous_fst.comp continuous_subtypeVal)).image
    (r.generalizingMap_snd_iff_fst.mpr hs_gen)

/-- Restricting an equivalence relation with open first projection to an open subset `W ⊆ X`
yields an equivalence relation on `W` whose first projection is again an open map. -/
theorem IsOpen.isOpenMap_fst_comap {r : Setoid X} {W : Set X} (hWo : IsOpen W)
    (hs_open : IsOpenMap fun q : {q : X × X // r q.1 q.2} ↦ q.val.1) :
    IsOpenMap (fun q : {q : W × W // (r.comap (Subtype.val : W → X)) q.1 q.2} ↦ q.val.1) := by
  refine (r.comap Subtype.val).isOpenMap_quotientMk_iff.mp fun U hU ↦ ?_
  have heq : Quotient.mk (r.comap Subtype.val) ⁻¹' (Quotient.mk (r.comap Subtype.val) '' U) =
      Subtype.val ⁻¹' (Quotient.mk r ⁻¹' (Quotient.mk r '' (Subtype.val '' U))) := by
    ext w
    simp [Quotient.eq, Setoid.comap_rel]
  have hopen : IsOpen
      (Quotient.mk (r.comap Subtype.val) ⁻¹' (Quotient.mk (r.comap Subtype.val) '' U)) := by
    rw [heq]
    exact (r.isOpenMap_quotientMk_iff.mpr hs_open _ (hWo.isOpenMap_subtypeVal U hU)).preimage
      (continuous_quot_mk.comp continuous_subtypeVal)
  exact isQuotientMap_quot_mk.isOpen_preimage.mp hopen

/-- When `Quotient.mk r` is an open map and `W ⊆ X` is open, the quotient of `W` by the induced
equivalence relation `r.comap Subtype.val` is homeomorphic to its image `Quotient.mk r '' W`,
even when `W` is not saturated for `r`. -/
noncomputable def IsOpen.quotientComapHomeomorphImage {r : Setoid X} {W : Set X} (hW : IsOpen W)
    (hq : IsOpenMap (Quotient.mk r)) :
    Quotient (r.comap (Subtype.val : W → X)) ≃ₜ Quotient.mk r '' W := by
  let g : C(W, Quotient.mk r '' W) :=
    ⟨fun w ↦ ⟨Quotient.mk r w.val, w.val, w.property, rfl⟩,
      (continuous_quot_mk.comp continuous_subtypeVal).subtype_mk _⟩
  have hg : IsOpenQuotientMap g :=
    ⟨fun ⟨_, x, hxW, hx⟩ ↦ ⟨⟨x, hxW⟩, Subtype.ext hx⟩,
      g.continuous, (hq.comp hW.isOpenMap_subtypeVal).subtype_mk _⟩
  exact (Homeomorph.Quotient.congrRight fun w₁ w₂ ↦ by
    rw [Setoid.comap_rel, Setoid.ker_def, Subtype.ext_iff]
    exact (@Quotient.eq _ r w₁.val w₂.val).symm).trans hg.isQuotientMap.homeomorph

@[simp]
theorem IsOpen.coe_quotientComapHomeomorphImage_mk {r : Setoid X} {W : Set X} (hW : IsOpen W)
    (hq : IsOpenMap (Quotient.mk r)) (w : W) :
    ((hW.quotientComapHomeomorphImage hq
      (Quotient.mk (r.comap (Subtype.val : W → X)) w)) : Quotient r) = Quotient.mk r w.val := by
  simp only [IsOpen.quotientComapHomeomorphImage, Homeomorph.trans_apply,
    IsQuotientMap.homeomorph_apply]
  exact congrArg Subtype.val (Setoid.kerLift_mk _ w)
