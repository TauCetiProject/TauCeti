/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Data.Set.Prod
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.SeparatedMap
import TauCeti.Data.Set.Image

/-!
# Quotients by setoids, fibre products, and subtypes of topological spaces

This file adds to Mathlib's quotient-topology API for `Quotient.mk s`, where `s : Setoid X`, to
the topology of the fibre product `Function.Pullback f g`, a subspace of the product, and to the
subtype-topology API for continuous maps on and into subtypes.

## Main results

* `Setoid.image_quotient_mk_compl`: if `s` identifies only points of `t`, the quotient map sends
  the complement of `t` onto the complement of the image of `t`.
* `Setoid.isOpen_image_quotient_mk`: the image of an open set closed under `s` is open.
* `Setoid.isOpenEmbedding_domRestrict_quotient_mk_of_isOpen`: the quotient map restricted to an
  open set whose points are related only to themselves is an open embedding.
* `Setoid.isClosedMap_quotient_mk_of_isClosed`: on a compact space, the quotient map by a relation
  that is closed in `X × X` is a closed map.
* `Function.Pullback.continuous_fst`, `Function.Pullback.continuous_snd`: the projections of the
  fibre product are continuous.
* `Function.Pullback.fstPreimageHomeomorph`: the fibre of the projection `X ×_Y Z → X` over `x`
  is homeomorphic to the fibre of `g` over `f x`.
* `Topology.IsInducing.isOpenMap_rangeFactorization_snd_comp`: open maps are stable under
  pullback; the projection of a fibre product to one factor is open onto its range when the map
  from the other factor is.
* `Function.Pullback.isEmbedding_fst`, `Function.Pullback.isEmbedding_snd`: embeddings are stable
  under pullback; the projection of a fibre product to one factor is an embedding when the map
  from the other factor is.
* `ContinuousMap.pullbackFst`, `ContinuousMap.pullbackSnd`, `ContinuousMap.mapPullback`,
  `ContinuousMap.mapPullbackSnd`, `Homeomorph.pullbackComm`: bundled projections, functoriality,
  and symmetry of the fibre product.
* `Homeomorph.pullbackId`: the fibre product of a continuous map `φ : X → Y` with the identity of
  `Y` is `X`.
* `Homeomorph.pullbackProdFst`: the fibre product of `f : Y → B` with the projection `B × F → B`
  is `Y × F`.
* `Homeomorph.pullbackComp`: the fibre product along a composite `f ∘ g` is the fibre product of
  `g` with the projection of the fibre product along `f`.
* `ContinuousMap.mapPullbackFst`: the map `X₁ ×_Y Z → X₂ ×_Y Z`, `(x, z) ↦ (g x, z)`, induced
  by a map `g` of first factors over `Y`, the first-factor counterpart of
  `ContinuousMap.mapPullbackSnd`.
* `ContinuousMap.range_mapPullbackFst`, `ContinuousMap.isOpenEmbedding_mapPullbackFst`: its image
  is the part over the image of `g`, and it is an open embedding when `g` is one, as for the
  pullback over an open part of the parameters into the pullback over all of them.
* `ContinuousAt.tendsto_comap_val`, `Continuous.tendsto_comap_val`: a continuous function on a
  subtype tends to `f x` along `Filter.comap Subtype.val (𝓝 x.val)`.
* `Topology.IsOpenEmbedding.codRestrict`: an open embedding stays one with its codomain restricted.
* `Topology.IsQuotientMap.of_comp_eq_comp`: quotient maps are stable under pullback along a
  continuous injection when the pulled-back inclusion is a closed map, as for the restriction of a
  quotient map to the preimage of a closed set.
* `Topology.IsQuotientMap.of_comp_eq_comp_of_isOpenMap`: the same when the pulled-back inclusion is
  an open map, as for the restriction of a quotient map to the preimage of an open set.
* `Topology.IsQuotientMap.continuousOn_isOpen_iff_sumElim`: when two maps are jointly a quotient
  map, continuity on an open set is tested on its preimages under the two maps.
* `IsOpenMap.of_comp_eq_comp`: open maps are stable under pullback along a continuous injection
  when the pulled-back inclusion is inducing, as for the restriction of an open map to the
  preimage of any set.
* `TauCeti.induced_eq_induced_of_tendsto_iff`: two induced topologies agree when
  convergence of filters to points agrees.
-/

public section

open Set Topology

namespace Setoid

variable {X : Type*} (s : Setoid X)

/-- If an equivalence relation identifies only points of a set `t`, then the quotient map sends the
complement of `t` onto the complement of the image of `t`. -/
theorem image_quotient_mk_compl {t : Set X} (hst : ∀ ⦃x y⦄, s x y → x ≠ y → x ∈ t) :
    Quotient.mk s '' tᶜ = (Quotient.mk s '' t)ᶜ := by
  refine Subset.antisymm ?_ (subset_image_compl Quotient.mk_surjective)
  -- a point `x ∉ t` is related to no `y ∈ t`, since `x ≠ y` and `hst` would put `x` in `t`
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  exact hx (hst (Quotient.exact hyx.symm) fun hxy => hx (hxy ▸ hy))

variable [TopologicalSpace X]

/-- The image in `Quotient s` of an open set closed under the relation `s` is open. -/
theorem isOpen_image_quotient_mk {U : Set X} (hU : IsOpen U)
    (hsat : ∀ ⦃x y⦄, x ∈ U → s x y → y ∈ U) : IsOpen (Quotient.mk s '' U) := by
  have hsatU : Quotient.mk s ⁻¹' (Quotient.mk s '' U) = U := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro y ⟨x, hx, hxy⟩
    exact hsat hx (Quotient.exact hxy)
  have hq : IsQuotientMap (Quotient.mk s) := isQuotientMap_quotient_mk'
  rwa [← hq.isOpen_preimage, hsatU]

/-- If every point of an open set `U` is related by `s` only to itself, then the quotient map
restricted to `U` is an open embedding. -/
theorem isOpenEmbedding_domRestrict_quotient_mk_of_isOpen {U : Set X} (hU : IsOpen U)
    (hfix : ∀ ⦃x y⦄, x ∈ U → s x y → x = y) :
    IsOpenEmbedding (U.domRestrict (Quotient.mk s)) := by
  refine .of_continuous_injective_isOpenMap
    (continuous_quotient_mk'.comp continuous_subtypeVal) (fun x y hxy => ?_) fun W hW => ?_
  · exact Subtype.ext (hfix x.property (Quotient.exact hxy))
  · rw [domRestrict_eq, image_comp]
    refine isOpen_image_quotient_mk s (hU.isOpenMap_subtypeVal W hW) ?_
    rintro _ y ⟨x, hx, rfl⟩ hxy
    exact hfix x.property hxy ▸ mem_image_of_mem _ hx

/-- On a compact space, the quotient map by an equivalence relation that is closed in `X × X` is a
closed map. -/
theorem isClosedMap_quotient_mk_of_isClosed [CompactSpace X]
    (hs : IsClosed {p : X × X | s p.1 p.2}) : IsClosedMap (Quotient.mk s) := by
  intro C hC
  -- The saturation of `C` is the projection to the second factor of the closed set of pairs
  -- `(x, y)` with `x ∈ C` and `s x y`; the projection is closed because `X` is compact.
  have hsat : Quotient.mk s ⁻¹' (Quotient.mk s '' C) =
      Prod.snd '' (Prod.fst ⁻¹' C ∩ {p : X × X | s p.1 p.2}) := by
    ext y
    simp only [mem_preimage, mem_image, mem_inter_iff, mem_ofPred_eq, Prod.exists,
      exists_eq_right]
    exact exists_congr fun x => and_congr_right fun _ => Quotient.eq
  have hq : IsQuotientMap (Quotient.mk s) := isQuotientMap_quotient_mk'
  rw [← hq.isClosed_preimage, hsat]
  exact isClosedMap_snd_of_compactSpace _ ((hC.preimage continuous_fst).inter hs)

end Setoid

section Pullback

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {f : X → Y} {g : Z → Y}

/-- The projection `X ×_Y Z → X` is continuous. -/
@[fun_prop]
theorem Function.Pullback.continuous_fst : Continuous (Pullback.fst : f.Pullback g → X) :=
  _root_.continuous_fst.comp continuous_subtypeVal

/-- The projection `X ×_Y Z → Z` is continuous. -/
@[fun_prop]
theorem Function.Pullback.continuous_snd : Continuous (Pullback.snd : f.Pullback g → Z) :=
  _root_.continuous_snd.comp continuous_subtypeVal

/-- The fibre over `x` of the projection `X ×_Y Z → X` is homeomorphic to the fibre of `g` over
`f x`: this is `Function.Pullback.fstPreimageEquiv` with its continuity. -/
def Function.Pullback.fstPreimageHomeomorph (x : X) :
    (Pullback.fst : f.Pullback g → X) ⁻¹' {x} ≃ₜ g ⁻¹' {f x} where
  toEquiv := Pullback.fstPreimageEquiv x
  continuous_toFun := by
    have h : Subtype.val ∘ Pullback.fstPreimageEquiv x =
        fun y : (Pullback.fst : f.Pullback g → X) ⁻¹' {x} ↦ y.val.snd :=
      funext (Pullback.fstPreimageEquiv_apply_coe x)
    exact continuous_induced_rng.2 (h ▸ by fun_prop)
  continuous_invFun := by
    have h : Subtype.val ∘ Subtype.val ∘ (Pullback.fstPreimageEquiv x).symm =
        fun z : g ⁻¹' {f x} ↦ (x, z.val) :=
      funext fun z ↦ Prod.ext (Pullback.fst_fstPreimageEquiv_symm_apply x z)
        (Pullback.snd_fstPreimageEquiv_symm_apply x z)
    exact continuous_induced_rng.2 (continuous_induced_rng.2 (h ▸ by fun_prop))

@[simp]
theorem Function.Pullback.fstPreimageHomeomorph_apply_coe (x : X)
    (y : (Pullback.fst : f.Pullback g → X) ⁻¹' {x}) :
    (Pullback.fstPreimageHomeomorph x y : Z) = y.val.snd :=
  Pullback.fstPreimageEquiv_apply_coe x y

@[simp]
theorem Function.Pullback.fst_fstPreimageHomeomorph_symm_apply (x : X) (z : g ⁻¹' {f x}) :
    ((Pullback.fstPreimageHomeomorph x).symm z : f.Pullback g).fst = x :=
  Pullback.fst_fstPreimageEquiv_symm_apply x z

@[simp]
theorem Function.Pullback.snd_fstPreimageHomeomorph_symm_apply (x : X) (z : g ⁻¹' {f x}) :
    ((Pullback.fstPreimageHomeomorph x).symm z : f.Pullback g).snd = z :=
  Pullback.snd_fstPreimageEquiv_symm_apply x z

/-- **Open maps are stable under pullback.** Let `f : X → Y` be open onto its range and
`g : Z → Y` continuous, and let `ι : P → X × Z` induce the topology of `P` and have image the
fibre product `{p | f p.1 = g p.2}`, as the inclusion of `Function.Pullback f g` does. Then the
projection `P → Z` is open onto its range.

Near each of its points, an open subset of `P` contains the part of `P` over a box `U ×ˢ V`. The
projection of that part is the part of the range lying in `V ∩ g ⁻¹' O`, where `O` is an open set
cutting `f '' U` out of the range of `f`. -/
theorem Topology.IsInducing.isOpenMap_rangeFactorization_snd_comp [TopologicalSpace Y]
    {P : Type*} [TopologicalSpace P] {ι : P → X × Z} (hι : IsInducing ι)
    (hrange : range ι = {p | f p.1 = g p.2}) (hf : IsOpenMap (rangeFactorization f))
    (hg : Continuous g) : IsOpenMap (rangeFactorization (Prod.snd ∘ ι)) := by
  have hfg (q : P) : f (ι q).1 = g (ι q).2 := hrange.subset (mem_range_self q)
  intro W hW
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨T, hT, rfl⟩ := hι.isOpen_iff.1 hW
  obtain ⟨U, V, hU, hV, hwU, hwV, hUV⟩ := isOpen_prod_iff.1 hT _ _ hw
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 (hf U hU)
  have hfU : f '' U = O ∩ range f := by
    simpa only [image_image, subtypeVal_rangeFactorization, image_preimage_eq_inter_range,
      Subtype.range_coe] using (congrArg (Subtype.val '' ·) hOU).symm
  refine Filter.mem_of_superset ((hV.inter (hO.preimage hg)).preimage continuous_subtypeVal
    |>.mem_nhds ⟨hwV, ?_⟩) ?_
  · simpa [hfg w] using (hfU.subset (mem_image_of_mem f hwU)).1
  · rintro ⟨_, q, rfl⟩ ⟨hqV, hqO⟩
    obtain ⟨x, hxU, hx⟩ : g (ι q).2 ∈ f '' U := hfU ▸ ⟨hqO, (ι q).1, hfg q⟩
    obtain ⟨q', hq'⟩ : (x, (ι q).2) ∈ range ι := hrange ▸ hx
    exact ⟨q', show ι q' ∈ T from hq' ▸ hUV ⟨hxU, hqV⟩, Subtype.ext (by simp [hq'])⟩

/-- **Embeddings are stable under pullback.** If `g : Z → Y` is an embedding and `f : X → Y` is
continuous, then the projection `X ×_Y Z → X` is an embedding: the second coordinate of a point of
the fibre product is recovered continuously from the first through the embedding `g`. -/
theorem Function.Pullback.isEmbedding_fst [TopologicalSpace Y] (hf : Continuous f)
    (hg : IsEmbedding g) : IsEmbedding (Pullback.fst : f.Pullback g → X) := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 continuous_fst) ?_⟩, fun p q hpq ↦ ?_⟩
  · -- For the topology induced by the first projection, the second projection is continuous,
    -- since `g` composed with it is `f` composed with the first projection.
    let t : TopologicalSpace (f.Pullback g) := .induced Pullback.fst ‹_›
    have hsnd : Continuous (Pullback.snd : f.Pullback g → Z) := by
      rw [hg.isInducing.continuous_iff]
      exact (hf.comp continuous_induced_dom).congr fun p ↦ p.property
    exact continuous_iff_le_induced.1 (continuous_induced_dom.prodMk hsnd)
  · exact Subtype.ext (Prod.ext hpq
      (hg.injective (p.property.symm.trans ((congrArg f hpq).trans q.property))))

variable (f g)

/-- The projection `X ×_Y Z → X`, bundled as a continuous map. -/
def ContinuousMap.pullbackFst : C(f.Pullback g, X) :=
  ⟨Function.Pullback.fst, Function.Pullback.continuous_fst⟩

/-- The projection `X ×_Y Z → Z`, bundled as a continuous map. -/
def ContinuousMap.pullbackSnd : C(f.Pullback g, Z) :=
  ⟨Function.Pullback.snd, Function.Pullback.continuous_snd⟩

@[simp] theorem ContinuousMap.coe_pullbackFst : ⇑(pullbackFst f g) = Function.Pullback.fst := (rfl)

@[simp] theorem ContinuousMap.coe_pullbackSnd : ⇑(pullbackSnd f g) = Function.Pullback.snd := (rfl)

/-- Swapping the two factors of a fibre product is a homeomorphism `X ×_Y Z ≃ₜ Z ×_Y X`. -/
def Homeomorph.pullbackComm : f.Pullback g ≃ₜ g.Pullback f where
  toFun x := ⟨x.val.swap, x.property.symm⟩
  invFun y := ⟨y.val.swap, y.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_swap.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_swap.comp continuous_subtypeVal).subtype_mk _

@[simp] theorem Homeomorph.coe_pullbackComm_apply (x : f.Pullback g) :
    (Homeomorph.pullbackComm f g x).val = x.val.swap := (rfl)

@[simp] theorem Homeomorph.pullbackComm_symm :
    (Homeomorph.pullbackComm f g).symm = Homeomorph.pullbackComm g f := (rfl)

@[simp] theorem Homeomorph.pullbackComm_pullbackComm (x : f.Pullback g) :
    Homeomorph.pullbackComm g f (Homeomorph.pullbackComm f g x) = x := (rfl)

@[simp] theorem Homeomorph.pullbackComm_trans_pullbackComm :
    (Homeomorph.pullbackComm f g).trans (Homeomorph.pullbackComm g f) = .refl (f.Pullback g) := by
  ext : 1; rfl

@[simp] theorem ContinuousMap.pullbackFst_comp_pullbackComm :
    (ContinuousMap.pullbackFst g f).comp
      (Homeomorph.pullbackComm f g).toContinuousMap =
      ContinuousMap.pullbackSnd f g := by
  ext : 1; rfl

@[simp] theorem ContinuousMap.pullbackSnd_comp_pullbackComm :
    (ContinuousMap.pullbackSnd g f).comp
      (Homeomorph.pullbackComm f g).toContinuousMap =
      ContinuousMap.pullbackFst f g := by
  ext : 1; rfl

@[simp] theorem ContinuousMap.pullbackComm_comp_pullbackComm :
    (Homeomorph.pullbackComm g f).toContinuousMap.comp
      (Homeomorph.pullbackComm f g).toContinuousMap = .id (f.Pullback g) := by
  ext : 1; rfl

/-- The fibre product of `φ : X → Y` with the identity map of `Y` is `X`: `(x, y) ↦ x`, with
inverse `x ↦ (x, φ x)`. The identity is the bundled `ContinuousMap.id Y`, as in fibre products of
bundled maps. -/
def Homeomorph.pullbackId [TopologicalSpace Y] (φ : C(X, Y)) :
    Function.Pullback ⇑φ ⇑(ContinuousMap.id Y) ≃ₜ X where
  toFun x := x.val.1
  invFun x := ⟨(x, φ x), rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl x.property)
  right_inv _ := rfl
  continuous_toFun := Function.Pullback.continuous_fst
  continuous_invFun := (continuous_id.prodMk φ.continuous).subtype_mk _

-- Neither this lemma nor the next one is `@[simp]`: `simp` would rewrite `⇑(ContinuousMap.id Y)`
-- to `id` in the type of their left-hand sides.
theorem Homeomorph.pullbackId_apply [TopologicalSpace Y] (φ : C(X, Y))
    (x : Function.Pullback ⇑φ ⇑(ContinuousMap.id Y)) : Homeomorph.pullbackId φ x = x.val.1 :=
  (rfl)

theorem Homeomorph.coe_pullbackId_symm_apply [TopologicalSpace Y] (φ : C(X, Y)) (x : X) :
    ((Homeomorph.pullbackId φ).symm x).val = (x, φ x) := (rfl)

section PullbackProdFst

variable {B C W : Type*} [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace W]
  (f : C(C, B))

/-- The fibre product of `f` with the first projection of `B × W` is `C × W`. -/
def Homeomorph.pullbackProdFst : (⇑f).Pullback (Prod.fst : B × W → B) ≃ₜ C × W where
  toFun x := (x.fst, x.snd.2)
  invFun y := ⟨(y.1, (f y.1, y.2)), rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl (Prod.ext x.property rfl))
  right_inv _ := rfl
  continuous_toFun := Function.Pullback.continuous_fst.prodMk
    (continuous_snd.comp Function.Pullback.continuous_snd)
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

@[simp]
theorem Homeomorph.pullbackProdFst_apply (x : (⇑f).Pullback (Prod.fst : B × W → B)) :
    Homeomorph.pullbackProdFst f x = (x.fst, x.snd.2) :=
  (rfl)

@[simp]
theorem Homeomorph.pullbackProdFst_symm_apply_val (y : C × W) :
    ((Homeomorph.pullbackProdFst f).symm y).val = (y.1, (f y.1, y.2)) :=
  (rfl)

@[simp]
theorem Homeomorph.pullbackProdFst_symm_apply_fst (y : C × W) :
    ((Homeomorph.pullbackProdFst f).symm y).fst = y.1 :=
  (rfl)

@[simp]
theorem Homeomorph.pullbackProdFst_symm_apply_snd (y : C × W) :
    ((Homeomorph.pullbackProdFst f).symm y).snd = (f y.1, y.2) :=
  (rfl)

end PullbackProdFst

section PullbackComp

variable {B C D W : Type*} [TopologicalSpace C] [TopologicalSpace D] [TopologicalSpace W]
  (f : C → B) (g : C(D, C)) (p : W → B)

/-- Pulling back along a composite is pulling back twice: the fibre product of `f ∘ g` and `p` is
the fibre product of `g` with the projection of the fibre product of `f` and `p`. -/
def Homeomorph.pullbackComp :
    (f ∘ g).Pullback p ≃ₜ (⇑g).Pullback (ContinuousMap.pullbackFst f p) where
  toFun x := ⟨(x.fst, ⟨(g x.fst, x.snd), x.property⟩),
    (congrFun (ContinuousMap.coe_pullbackFst f p) ⟨(g x.fst, x.snd), x.property⟩).symm⟩
  invFun y := ⟨(y.fst, y.snd.snd),
    (congrArg f (y.property.trans (congrFun (ContinuousMap.coe_pullbackFst f p) y.snd))).trans
      y.snd.property⟩
  left_inv _ := rfl
  right_inv y := Subtype.ext (Prod.ext rfl (Subtype.ext
    (Prod.ext (y.property.trans (congrFun (ContinuousMap.coe_pullbackFst f p) y.snd)) rfl)))
  continuous_toFun := Continuous.subtype_mk (Function.Pullback.continuous_fst.prodMk
    (Continuous.subtype_mk ((g.continuous.comp Function.Pullback.continuous_fst).prodMk
      Function.Pullback.continuous_snd) _)) _
  continuous_invFun := Continuous.subtype_mk (Function.Pullback.continuous_fst.prodMk
    (Function.Pullback.continuous_snd.comp Function.Pullback.continuous_snd)) _

@[simp]
theorem Homeomorph.pullbackComp_apply_fst (x : (f ∘ g).Pullback p) :
    (Homeomorph.pullbackComp f g p x).fst = x.fst :=
  (rfl)

@[simp]
theorem Homeomorph.pullbackComp_apply_snd_val (x : (f ∘ g).Pullback p) :
    (Homeomorph.pullbackComp f g p x).snd.val = (g x.fst, x.snd) :=
  (rfl)

@[simp]
theorem Homeomorph.pullbackComp_symm_apply_val
    (y : (⇑g).Pullback (ContinuousMap.pullbackFst f p)) :
    ((Homeomorph.pullbackComp f g p).symm y).val = (y.fst, y.snd.snd) :=
  (rfl)

@[simp]
theorem Homeomorph.pullbackComp_apply_snd_fst (x : (f ∘ g).Pullback p) :
    (Homeomorph.pullbackComp f g p x).snd.fst = g x.fst :=
  (rfl)

@[simp]
theorem Homeomorph.pullbackComp_apply_snd_snd (x : (f ∘ g).Pullback p) :
    (Homeomorph.pullbackComp f g p x).snd.snd = x.snd :=
  (rfl)

@[simp]
theorem Homeomorph.pullbackComp_symm_apply_fst
    (y : (⇑g).Pullback (ContinuousMap.pullbackFst f p)) :
    ((Homeomorph.pullbackComp f g p).symm y).fst = y.fst :=
  (rfl)

@[simp]
theorem Homeomorph.pullbackComp_symm_apply_snd
    (y : (⇑g).Pullback (ContinuousMap.pullbackFst f p)) :
    ((Homeomorph.pullbackComp f g p).symm y).snd = y.snd.snd :=
  (rfl)

end PullbackComp

variable {f g} in
/-- **Embeddings are stable under pullback.** If `f : X → Y` is an embedding and `g : Z → Y` is
continuous, then the projection `X ×_Y Z → Z` is an embedding. -/
theorem Function.Pullback.isEmbedding_snd [TopologicalSpace Y] (hf : IsEmbedding f)
    (hg : Continuous g) : IsEmbedding (Pullback.snd : f.Pullback g → Z) :=
  (isEmbedding_fst hg hf).comp (Homeomorph.pullbackComm f g).isEmbedding

section MapPullback

variable {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Type*}
  [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Z₁] [TopologicalSpace Z₂]
  {f₁ : X₁ → Y₁} {g₁ : Z₁ → Y₁} {f₂ : X₂ → Y₂} {g₂ : Z₂ → Y₂}
  (mapX : C(X₁, X₂)) (mapY : Y₁ → Y₂) (mapZ : C(Z₁, Z₂))
  (commX : f₂ ∘ ⇑mapX = mapY ∘ f₁) (commZ : g₂ ∘ ⇑mapZ = mapY ∘ g₁)

/-- Bundled continuous map between fibre products induced by compatible maps on the factors. -/
def ContinuousMap.mapPullback : C(f₁.Pullback g₁, f₂.Pullback g₂) :=
  ⟨Function.mapPullback mapX mapY mapZ commX commZ, mapX.continuous.mapPullback mapZ.continuous⟩

@[simp] theorem ContinuousMap.coe_mapPullback_apply (x : f₁.Pullback g₁) :
    (ContinuousMap.mapPullback mapX mapY mapZ commX commZ x).val = (mapX x.val.1, mapZ x.val.2) :=
        (rfl)

@[simp] theorem ContinuousMap.pullbackFst_comp_mapPullback :
    (ContinuousMap.pullbackFst f₂ g₂).comp
      (ContinuousMap.mapPullback mapX mapY mapZ commX commZ) =
      mapX.comp (ContinuousMap.pullbackFst f₁ g₁) := by
  ext : 1; rfl

@[simp] theorem ContinuousMap.pullbackSnd_comp_mapPullback :
    (ContinuousMap.pullbackSnd f₂ g₂).comp
      (ContinuousMap.mapPullback mapX mapY mapZ commX commZ) =
      mapZ.comp (ContinuousMap.pullbackSnd f₁ g₁) := by
  ext : 1; rfl

end MapPullback

section MapPullbackSnd

variable {X Y Z₁ Z₂ : Type*}
  [TopologicalSpace X] [TopologicalSpace Z₁] [TopologicalSpace Z₂]
  (f : X → Y) {p : Z₁ → Y} {q : Z₂ → Y} (g : C(Z₁, Z₂)) (hg : q ∘ ⇑g = p)

/-- Bundled continuous map `f.Pullback p → f.Pullback q` over `X` induced by a map
`g : C(Z₁, Z₂)` over `Y` (`q ∘ g = p`). -/
def ContinuousMap.mapPullbackSnd : C(f.Pullback p, f.Pullback q) :=
  ContinuousMap.mapPullback (f₁ := f) (f₂ := f) (.id X) id g rfl hg

@[simp] theorem ContinuousMap.coe_mapPullbackSnd_apply (x : f.Pullback p) :
    (ContinuousMap.mapPullbackSnd f g hg x).val = (x.val.1, g x.val.2) := (rfl)

@[simp] theorem ContinuousMap.fst_mapPullbackSnd (x : f.Pullback p) :
    (ContinuousMap.mapPullbackSnd f g hg x).fst = x.fst :=
  (rfl)

@[simp] theorem ContinuousMap.snd_mapPullbackSnd (x : f.Pullback p) :
    (ContinuousMap.mapPullbackSnd f g hg x).snd = g x.snd :=
  (rfl)

@[simp] theorem ContinuousMap.pullbackFst_comp_mapPullbackSnd :
    (ContinuousMap.pullbackFst f q).comp (ContinuousMap.mapPullbackSnd f g hg) =
      ContinuousMap.pullbackFst f p := by
  ext : 1; rfl

@[simp] theorem ContinuousMap.pullbackSnd_comp_mapPullbackSnd :
    (ContinuousMap.pullbackSnd f q).comp (ContinuousMap.mapPullbackSnd f g hg) =
      g.comp (ContinuousMap.pullbackSnd f p) := by
  ext : 1; rfl

end MapPullbackSnd

section MapPullbackFst

variable {X₁ X₂ Y Z : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Z]
  {p : X₁ → Y} {q : X₂ → Y} (g : C(X₁, X₂)) (hg : q ∘ ⇑g = p) (f : Z → Y)

/-- Bundled continuous map `p.Pullback f → q.Pullback f` over `Z` induced by a map
`g : C(X₁, X₂)` over `Y` (`q ∘ g = p`): `(x, z) ↦ (g x, z)`. -/
def ContinuousMap.mapPullbackFst : C(p.Pullback f, q.Pullback f) :=
  ContinuousMap.mapPullback (g₁ := f) (g₂ := f) g id (.id Z) hg rfl

@[simp] theorem ContinuousMap.coe_mapPullbackFst_apply (x : p.Pullback f) :
    (ContinuousMap.mapPullbackFst g hg f x).val = (g x.val.1, x.val.2) :=
  ContinuousMap.coe_mapPullback_apply _ _ _ _ _ x

@[simp] theorem ContinuousMap.fst_mapPullbackFst (x : p.Pullback f) :
    (ContinuousMap.mapPullbackFst g hg f x).fst = g x.fst :=
  congrArg Prod.fst (ContinuousMap.coe_mapPullbackFst_apply g hg f x)

@[simp] theorem ContinuousMap.snd_mapPullbackFst (x : p.Pullback f) :
    (ContinuousMap.mapPullbackFst g hg f x).snd = x.snd :=
  congrArg Prod.snd (ContinuousMap.coe_mapPullbackFst_apply g hg f x)

@[simp] theorem ContinuousMap.pullbackFst_comp_mapPullbackFst :
    (ContinuousMap.pullbackFst q f).comp (ContinuousMap.mapPullbackFst g hg f) =
      g.comp (ContinuousMap.pullbackFst p f) := by
  ext : 1; simp

@[simp] theorem ContinuousMap.pullbackSnd_comp_mapPullbackFst :
    (ContinuousMap.pullbackSnd q f).comp (ContinuousMap.mapPullbackFst g hg f) =
      ContinuousMap.pullbackSnd p f := by
  ext : 1; simp

/-- The points of `q.Pullback f` over the image of `g` are exactly the image of the map induced
by `g`. -/
theorem ContinuousMap.range_mapPullbackFst :
    range (ContinuousMap.mapPullbackFst g hg f) = Function.Pullback.fst ⁻¹' range g := by
  refine Subset.antisymm ?_ fun y ⟨x, hx⟩ ↦
    ⟨⟨(x, y.snd), (congrFun hg x).symm.trans ((congrArg q hx).trans y.property)⟩,
      Function.Pullback.ext ((fst_mapPullbackFst g hg f _).trans hx) (snd_mapPullbackFst g hg f _)⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨x.fst, (fst_mapPullbackFst g hg f x).symm⟩

/-- The map induced by an open embedding of first factors is an open embedding. -/
theorem ContinuousMap.isOpenEmbedding_mapPullbackFst (hg' : IsOpenEmbedding g) :
    IsOpenEmbedding (ContinuousMap.mapPullbackFst g hg f) := by
  have h : Subtype.val ∘ ⇑(ContinuousMap.mapPullbackFst g hg f) = Prod.map g id ∘ Subtype.val :=
    funext (ContinuousMap.coe_mapPullbackFst_apply g hg f)
  refine ⟨(IsEmbedding.subtypeVal (p := fun z : X₂ × Z ↦ q z.1 = f z.2)).of_comp_iff.1 ?_, ?_⟩
  · rw [h]
    exact (hg'.isEmbedding.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal
  · rw [range_mapPullbackFst]
    exact hg'.isOpen_range.preimage Function.Pullback.continuous_fst

end MapPullbackFst

end Pullback

section Subtype

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Prop} {f : Subtype p → Y}

/-- A function on a subtype that is continuous at `x` tends to `f x` along
`Filter.comap Subtype.val (𝓝 x.val)`. -/
theorem ContinuousAt.tendsto_comap_val {x : Subtype p} (hf : ContinuousAt f x) :
    Filter.Tendsto f (Filter.comap Subtype.val (𝓝 x.val)) (𝓝 (f x)) := by
  cases x
  rw [← nhds_subtype_eq_comap]
  exact hf.tendsto

/-- A continuous function on a subtype tends to `f x` along `Filter.comap Subtype.val (𝓝 x.val)` at
every point `x`. -/
theorem Continuous.tendsto_comap_val (hf : Continuous f) (x : Subtype p) :
    Filter.Tendsto f (Filter.comap Subtype.val (𝓝 x.val)) (𝓝 (f x)) :=
  hf.continuousAt.tendsto_comap_val

/-- An open embedding stays an open embedding when its codomain is restricted to a set containing
its range. -/
theorem Topology.IsOpenEmbedding.codRestrict {g : X → Y} (hg : IsOpenEmbedding g) (s : Set Y)
    (hs : ∀ x, g x ∈ s) : IsOpenEmbedding (s.codRestrict g hs) :=
  ⟨hg.isEmbedding.codRestrict s hs, by
    rw [range_codRestrict]
    exact hg.isOpen_range.preimage continuous_subtypeVal⟩

end Subtype

/-- **Quotient maps are stable under closed pullback.** Let `f : X → Y` be a quotient map and
`j : Y' → Y` a continuous injection. Let `g : X' → Y'` be a continuous map lying over `f`
through a closed map `i : X' → X`, so `f ∘ i = j ∘ g`, whose range contains `f ⁻¹' range j`.
Then `g` is a quotient map.

The model case is the restriction of `f` over a closed subset `C ⊆ Y`, with `i` and `j` the
inclusions of `f ⁻¹' C` and `C`. The version for an open map `i`, which covers the restriction over
an open subset, is `Topology.IsQuotientMap.of_comp_eq_comp_of_isOpenMap`. -/
theorem Topology.IsQuotientMap.of_comp_eq_comp {X X' Y Y' : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y'] {f : X → Y} {g : X' → Y'}
    {i : X' → X} {j : Y' → Y} (hf : IsQuotientMap f) (hg : Continuous g) (hi : IsClosedMap i)
    (hj : Continuous j) (hji : Function.Injective j) (hcomm : f ∘ i = j ∘ g)
    (hrange : f ⁻¹' range j ⊆ range i) : IsQuotientMap g := by
  have hsq (x : X') : j (g x) = f (i x) := (congrFun hcomm x).symm
  refine isQuotientMap_iff_isClosed.2 ⟨hji.surjective_of_preimage_range_subset hsq hrange
    hf.surjective, fun s ↦ ⟨fun hs ↦ hs.preimage hg, fun hs ↦ ?_⟩⟩
  have hjs : IsClosed (j '' s) := hf.isCoinducing.isClosed_preimage.1
    (hji.preimage_image_eq_image_preimage hsq hrange s ▸ hi _ hs)
  rw [← hji.preimage_image s]
  exact hjs.preimage hj

/-- **Quotient maps are stable under open pullback.** Let `f : X → Y` be a quotient map and
`j : Y' → Y` a continuous injection. Let `g : X' → Y'` be a continuous map lying over `f`
through an open map `i : X' → X`, so `f ∘ i = j ∘ g`, whose range contains `f ⁻¹' range j`.
Then `g` is a quotient map.

The model case is the restriction of `f` over an open subset of `Y`, which for subspaces is
`Topology.IsQuotientMap.restrictPreimage_isOpen`. The version for a closed map `i` is
`Topology.IsQuotientMap.of_comp_eq_comp`. -/
theorem Topology.IsQuotientMap.of_comp_eq_comp_of_isOpenMap {X X' Y Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    {f : X → Y} {g : X' → Y'} {i : X' → X} {j : Y' → Y} (hf : IsQuotientMap f) (hg : Continuous g)
    (hi : IsOpenMap i) (hj : Continuous j) (hji : Function.Injective j) (hcomm : f ∘ i = j ∘ g)
    (hrange : f ⁻¹' range j ⊆ range i) : IsQuotientMap g := by
  have hsq (x : X') : j (g x) = f (i x) := (congrFun hcomm x).symm
  refine ⟨isCoinducing_iff.2 fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ hs.preimage hg⟩,
    hji.surjective_of_preimage_range_subset hsq hrange hf.surjective⟩
  have hjs : IsOpen (j '' s) := hf.isOpen_preimage.1
    (hji.preimage_image_eq_image_preimage hsq hrange s ▸ hi _ hs)
  rw [← hji.preimage_image s]
  exact hjs.preimage hj

/-- If two maps `f` and `g` into `Y` are jointly a quotient map, then a function on `Y` is
continuous on an open set exactly when its composites with `f` and `g` are continuous on the
preimages of this set. -/
theorem Topology.IsQuotientMap.continuousOn_isOpen_iff_sumElim {X X' Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : X' → Y} (hq : IsQuotientMap (Sum.elim f g)) {h : Y → Z} {s : Set Y}
    (hs : IsOpen s) :
    ContinuousOn h s ↔ ContinuousOn (h ∘ f) (f ⁻¹' s) ∧ ContinuousOn (h ∘ g) (g ⁻¹' s) := by
  refine (hq.continuousOn_isOpen_iff hs).trans
    ⟨fun H ↦ ⟨H.comp continuous_inl.continuousOn fun _ ↦ id,
      H.comp continuous_inr.continuousOn fun _ ↦ id⟩, fun ⟨hf, hg⟩ p hp ↦ ?_⟩
  have ho := hs.preimage hq.continuous
  rcases p with x | x
  · exact (IsOpenEmbedding.inl.continuousAt_iff.1 <|
      hf.continuousAt ((ho.preimage continuous_inl).mem_nhds hp)).continuousWithinAt
  · exact (IsOpenEmbedding.inr.continuousAt_iff.1 <|
      hg.continuousAt ((ho.preimage continuous_inr).mem_nhds hp)).continuousWithinAt

/-- **Open maps are stable under inducing pullback.** Let `f : X → Y` be an open map and
`j : Y' → Y` a continuous injection. Let `g : X' → Y'` lie over `f` through an inducing map
`i : X' → X`, so `f ∘ i = j ∘ g`, whose range contains `f ⁻¹' range j`. Then `g` is an open map:
the image under `g` of `i ⁻¹' U` is `j ⁻¹' (f '' U)`.

The model case is the restriction of `f` over an arbitrary subset `C ⊆ Y`
(`IsOpenMap.restrictPreimage`), with `i` and `j` the inclusions of `f ⁻¹' C` and `C`; unlike for
quotient maps (`Topology.IsQuotientMap.of_comp_eq_comp`), no closedness is needed. -/
theorem IsOpenMap.of_comp_eq_comp {X X' Y Y' : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y'] {f : X → Y} {g : X' → Y'}
    {i : X' → X} {j : Y' → Y} (hf : IsOpenMap f) (hi : IsInducing i) (hj : Continuous j)
    (hji : Function.Injective j) (hcomm : f ∘ i = j ∘ g) (hrange : f ⁻¹' range j ⊆ range i) :
    IsOpenMap g := by
  intro s hs
  obtain ⟨u, hu, rfl⟩ := hi.isOpen_iff.1 hs
  have himage : g '' (i ⁻¹' u) = j ⁻¹' (f '' u) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨i x, hx, congrFun hcomm x⟩
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨x', rfl⟩ := hrange ⟨y, hxy.symm⟩
      exact ⟨x', hx, hji ((congrFun hcomm x').symm.trans hxy)⟩
  rw [himage]
  exact (hf u hu).preimage hj

namespace TauCeti

/-- Two topologies induced by maps `σ : s → α` and `τ : s → β` coincide whenever convergence of
filters on `s` to points under `σ` and `τ` are equivalent. -/
theorem induced_eq_induced_of_tendsto_iff {s α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] (σ : s → α) (τ : s → β)
    (hiff : ∀ {l : Filter s} {x : s},
      Filter.Tendsto σ l (𝓝 (σ x)) ↔ Filter.Tendsto τ l (𝓝 (τ x))) :
    TopologicalSpace.induced σ inferInstance = TopologicalSpace.induced τ inferInstance := by
  refine TopologicalSpace.ext_nhds fun x ↦ ?_
  rw [nhds_induced, nhds_induced]
  exact le_antisymm
    (Filter.tendsto_iff_comap.mp (hiff.mp Filter.tendsto_comap))
    (Filter.tendsto_iff_comap.mp (hiff.mpr Filter.tendsto_comap))

end TauCeti
