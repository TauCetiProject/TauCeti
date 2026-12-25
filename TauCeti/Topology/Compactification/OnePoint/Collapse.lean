/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Topology.Category.TopPair.Quotient

import TauCeti.Topology.Category.TopPair

/-!
# Collapsing the complement of an open subspace onto the point at infinity

Let `e : X → M` be an open embedding and `g : X → V` a map. The **collapse** of `M` along `e`
and `g` is the map `M → OnePoint V` that sends `e x` to `g x` and every point outside the range
of `e` to `∞` (`TauCeti.onePointCollapse`). When `M` is Hausdorff and `g` is proper, it is
continuous (`TauCeti.continuous_onePointCollapse`): the preimage of the complement of a compact
set `K ⊆ V` is the complement of the compact, hence closed, set `e (g⁻¹ K)`.

This is the topological core of the Pontryagin–Thom construction, where `e` is a framed tubular
neighbourhood `S × ℝᵏ → M` of a compact submanifold `S` and `g` is the projection to `ℝᵏ`, which
is proper because `S` is compact. The collapse depends continuously on a parameter: if the open
embeddings `e t` are the slices of an open embedding `(t, x) ↦ (t, e t x)` of `T × X` into
`T × M`, the collapses along them form a continuous map on `T × M`
(`TauCeti.continuous_onePointCollapse_slice`). Taking `T` to be the unit interval, this is the
source of homotopies between collapse maps.

## Main declarations

* `TauCeti.onePointCollapse e g`: the collapse of `M` onto `OnePoint V` along `e` and `g`.
* `TauCeti.onePointCollapse_apply`, `TauCeti.onePointCollapse_eq_infty_iff`: its values.
* `TauCeti.onePointCollapse_eq_onePointCollapse_iff`: its fibres, for injective `e` and `g`.
* `TauCeti.preimage_onePointCollapse`: the preimage of a set not containing `∞`.
* `TauCeti.bijOn_onePointCollapse`: the collapse is a bijection from the range of `e` onto `V` when
  `g` is bijective.
* `TauCeti.onePointCollapse_comp_of_comp_eq`: naturality of the collapse under maps pulling the
  range of `e` back into the range of another injection; reparametrization of the domain
  (`TauCeti.onePointCollapse_comp`) and transport along a bijection of `M`
  (`TauCeti.onePointCollapse_equiv_comp`) are special cases.
* `TauCeti.continuous_onePointCollapse`: continuity for an open embedding `e` into a Hausdorff
  space and a proper map `g`.
* `TauCeti.continuous_onePointCollapse_slice`: continuity of a family of collapses.
* `TauCeti.collapseClosed`, `TauCeti.ordinaryPairQuotientHomeomorphOnePoint`: the collapse of a
  closed subset `Y` of `M` onto the point at infinity of the compactification of `M ∖ Y`, and the
  resulting identification of that compactification with the pointed quotient `M/Y` for compact `M`.
* `IsClosed.t2Space_ordinaryPairQuotient`: for compact `M`, the pointed quotient `M/Y` is Hausdorff.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia,
  1965, §7 (the Pontryagin construction).
-/

public section

open Function Set Topology OnePoint

namespace TauCeti

variable {X M V W : Type*}

/-- The collapse of `M` onto the one-point compactification of `V` along `e : X → M` and
`g : X → V`: the point `e x` goes to `g x`, and every point outside the range of `e` goes to `∞`.
It is meaningful for injective `e`, and continuous for an open embedding `e` into a Hausdorff
space and a proper map `g` (`TauCeti.continuous_onePointCollapse`). -/
noncomputable def onePointCollapse (e : X → M) (g : X → V) : M → OnePoint V :=
  extend e (fun x ↦ (g x : OnePoint V)) fun _ ↦ ∞

variable {e : X → M} {g : X → V}

@[simp]
theorem onePointCollapse_apply (he : Injective e) (g : X → V) (x : X) :
    onePointCollapse e g (e x) = g x :=
  he.extend_apply _ _ x

@[simp]
theorem onePointCollapse_of_notMem_range {m : M} (hm : m ∉ range e) :
    onePointCollapse e g m = ∞ :=
  extend_apply' _ _ m hm

/-- The collapse sends exactly the points outside the range of `e` to `∞`. -/
theorem onePointCollapse_eq_infty_iff (he : Injective e) {m : M} :
    onePointCollapse e g m = ∞ ↔ m ∉ range e := by
  refine ⟨?_, onePointCollapse_of_notMem_range⟩
  rintro h ⟨x, rfl⟩
  simp [he] at h

/-- The collapse sends `m` to the point `v` of `V` exactly when `m = e x` with `g x = v`. -/
theorem onePointCollapse_eq_coe_iff (he : Injective e) {m : M} {v : V} :
    onePointCollapse e g m = v ↔ ∃ x, g x = v ∧ e x = m := by
  by_cases hm : m ∈ range e
  · obtain ⟨x, rfl⟩ := hm
    simp [he, he.eq_iff]
  · rw [onePointCollapse_of_notMem_range hm]
    exact ⟨fun h ↦ (coe_ne_infty v h.symm).elim, fun ⟨x, _, hx⟩ ↦ (hm ⟨x, hx⟩).elim⟩

/-- For injective `e` and `g`, two points have the same image under the collapse exactly when they
are equal or both lie outside the range of `e`. -/
theorem onePointCollapse_eq_onePointCollapse_iff (he : Injective e) (hg : Injective g) {m n : M} :
    onePointCollapse e g m = onePointCollapse e g n ↔ m = n ∨ m ∉ range e ∧ n ∉ range e := by
  by_cases hm : m ∈ range e <;> by_cases hn : n ∈ range e
  · obtain ⟨x, rfl⟩ := hm
    obtain ⟨y, rfl⟩ := hn
    simp [he, hg.eq_iff, he.eq_iff]
  · obtain ⟨x, rfl⟩ := hm
    simpa [he, hn] using fun h : e x = n ↦ hn ⟨x, h⟩
  · obtain ⟨y, rfl⟩ := hn
    simpa [he, hm] using fun h : m = e y ↦ hm ⟨y, h.symm⟩
  · simp [onePointCollapse_of_notMem_range, hm, hn]

/-- The preimage under the collapse of a set `s` not containing `∞` is the image under `e` of the
preimage of `s` under `g`. -/
theorem preimage_onePointCollapse (he : Injective e) {s : Set (OnePoint V)} (hs : ∞ ∉ s) :
    onePointCollapse e g ⁻¹' s = e '' (g ⁻¹' ((↑) ⁻¹' s)) := by
  ext m
  by_cases hm : m ∈ range e
  · obtain ⟨x, rfl⟩ := hm
    simp [he, he.mem_set_image]
  · simp only [mem_preimage, onePointCollapse_of_notMem_range hm, hs, false_iff]
    exact fun ⟨x, _, hx⟩ ↦ hm ⟨x, hx⟩

/-- The range of `e` is the preimage under the collapse of the points of `V`. -/
theorem preimage_onePointCollapse_range_coe (he : Injective e) :
    onePointCollapse e g ⁻¹' range ((↑) : V → OnePoint V) = range e := by
  rw [preimage_onePointCollapse he (by simp), preimage_range, preimage_univ, image_univ]

/-- The collapse along an injective map `e` and a bijection `g` restricts to a bijection from the
range of `e` onto the complement of `∞`. -/
theorem bijOn_onePointCollapse (he : Injective e) (hg : Bijective g) :
    BijOn (onePointCollapse e g) (range e) {∞}ᶜ := by
  refine ⟨fun m hm h ↦ (onePointCollapse_eq_infty_iff he).1 h hm, fun m hm n _ h ↦ ?_,
    fun v hv ↦ ?_⟩
  · exact ((onePointCollapse_eq_onePointCollapse_iff he hg.1).1 h).resolve_right fun h ↦ h.1 hm
  · obtain ⟨v, rfl⟩ := ne_infty_iff_exists.1 hv
    obtain ⟨x, rfl⟩ := hg.2 v
    exact ⟨e x, mem_range_self x, onePointCollapse_apply he g x⟩

/-- Postcomposing the collapse along `e` and `g` with the extension `OnePoint.map φ` of a map
`φ : V → W` is the collapse along `e` and `φ ∘ g`. -/
theorem map_onePointCollapse (he : Injective e) (φ : V → W) (m : M) :
    OnePoint.map φ (onePointCollapse e g m) = onePointCollapse e (φ ∘ g) m := by
  by_cases hm : m ∈ range e
  · obtain ⟨x, rfl⟩ := hm
    simp [he]
  · simp [onePointCollapse_of_notMem_range hm]

/-- **Naturality of the collapse.** If `k : M' → M` carries `e' : X' → M'` to `e` along `φ`,
`k ∘ e' = e ∘ φ`, and pulls the range of `e` back into the range of `e'`, then the collapse along
`e` and `g` after `k` is the collapse along `e'` and `g ∘ φ`. -/
theorem onePointCollapse_comp_of_comp_eq {X' M' : Type*} {e' : X' → M'} (he : Injective e)
    (he' : Injective e') {k : M' → M} {φ : X' → X} (hk : k ∘ e' = e ∘ φ)
    (hpre : k ⁻¹' range e ⊆ range e') :
    onePointCollapse e g ∘ k = onePointCollapse e' (g ∘ φ) := by
  ext1 m
  by_cases hm : m ∈ range e'
  · obtain ⟨x, rfl⟩ := hm
    exact (congrArg (onePointCollapse e g) (congrFun hk x)).trans
      ((onePointCollapse_apply he g (φ x)).trans (onePointCollapse_apply he' (g ∘ φ) x).symm)
  · rw [comp_apply, onePointCollapse_of_notMem_range hm,
      onePointCollapse_of_notMem_range fun hkm ↦ hm (hpre hkm)]

/-- Reparametrizing the domain of `e` and `g` by a bijection does not change the collapse. -/
theorem onePointCollapse_comp {Y : Type*} (he : Injective e) {φ : Y → X} (hφ : Bijective φ) :
    onePointCollapse (e ∘ φ) (g ∘ φ) = onePointCollapse e g :=
  (onePointCollapse_comp_of_comp_eq (k := id) he (he.comp hφ.1) rfl
    (hφ.2.range_comp e).superset).symm

/-- **Transport of the collapse along a bijection of the target.** Following `e` by a bijection
`ψ : M ≃ M'` precomposes the collapse along `e` and `g` with `ψ⁻¹`. -/
theorem onePointCollapse_equiv_comp {M' : Type*} (he : Injective e) (ψ : M ≃ M') :
    onePointCollapse (ψ ∘ e) g = onePointCollapse e g ∘ ψ.symm :=
  (onePointCollapse_comp_of_comp_eq (φ := id) he (ψ.injective.comp he)
    (funext fun x ↦ ψ.symm_apply_apply (e x))
    fun m ⟨x, hx⟩ ↦ ⟨x, by rw [comp_apply, hx, ψ.apply_symm_apply]⟩).symm

/-- The collapse along the slices `x ↦ e (t, x)` of a map `e : T × X → M`, as a function of
`(t, m)`, is the collapse of `T × M` along `(t, x) ↦ (t, e (t, x))`. -/
theorem onePointCollapse_slice_eq {T : Type*} {e : T × X → M} {g : T × X → V}
    (he : Injective fun q : T × X ↦ (q.1, e q)) (p : T × M) :
    onePointCollapse (fun x ↦ e (p.1, x)) (fun x ↦ g (p.1, x)) p.2 =
      onePointCollapse (fun q : T × X ↦ (q.1, e q)) g p := by
  have hslice : Injective fun x ↦ e (p.1, x) := fun x y h ↦
    (Prod.ext_iff.1 (he (Prod.ext rfl h : ((p.1, x).1, e (p.1, x)) = ((p.1, y).1, e (p.1, y))))).2
  obtain ⟨t, m⟩ := p
  by_cases hm : m ∈ range fun x ↦ e (t, x)
  · obtain ⟨x, rfl⟩ := hm
    rw [onePointCollapse_apply hslice]
    exact (onePointCollapse_apply he g (t, x)).symm
  · rw [onePointCollapse_of_notMem_range hm, onePointCollapse_of_notMem_range]
    rintro ⟨⟨t', x⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact hm ⟨x, rfl⟩

variable [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace V]

/-- **Continuity of the collapse.** For an open embedding `e` into a Hausdorff space and a proper
map `g`, the collapse of `M` onto `OnePoint V` along `e` and `g` is continuous. -/
theorem continuous_onePointCollapse [T2Space M] (he : IsOpenEmbedding e) (hg : IsProperMap g) :
    Continuous (onePointCollapse e g) := by
  refine continuous_def.2 fun s hs ↦ ?_
  by_cases hinf : ∞ ∈ s
  · -- The complement of the preimage is the image of a compact set, hence closed.
    have hc : (onePointCollapse e g ⁻¹' s)ᶜ = e '' (g ⁻¹' ((↑) ⁻¹' s : Set V)ᶜ) := by
      rw [← preimage_compl, preimage_onePointCollapse he.injective (by simpa), preimage_compl]
    rw [← isClosed_compl_iff, hc]
    exact ((hg.isCompact_preimage ((isOpen_iff_of_mem' hinf).1 hs).1).image
      he.continuous).isClosed
  · rw [preimage_onePointCollapse he.injective hinf]
    exact he.isOpenMap _ (((isOpen_iff_of_notMem hinf).1 hs).preimage hg.continuous)

/-- **Continuity of a family of collapses.** If `(t, x) ↦ (t, e (t, x))` is an open embedding of
`T × X` into the Hausdorff space `T × M` and `g` is proper, then the collapses along the slices
`x ↦ e (t, x)` and `x ↦ g (t, x)` depend continuously on `(t, m)`. -/
theorem continuous_onePointCollapse_slice {T : Type*} [TopologicalSpace T] [T2Space T]
    [T2Space M] {e : T × X → M} {g : T × X → V}
    (he : IsOpenEmbedding fun q : T × X ↦ (q.1, e q)) (hg : IsProperMap g) :
    Continuous fun p : T × M ↦ onePointCollapse (fun x ↦ e (p.1, x)) (fun x ↦ g (p.1, x)) p.2 := by
  simp_rw [onePointCollapse_slice_eq he.injective]
  exact continuous_onePointCollapse he hg

section Closed

variable [T2Space M] {Y : Set M}

/-- The collapse of a closed subset `Y` of a Hausdorff space `M` onto the point at infinity of the
one-point compactification of its complement: the identity on `M ∖ Y`, and `∞` on `Y`. When `M` is
compact, this is the quotient map to the pointed quotient `M/Y`
(`TauCeti.ordinaryPairQuotientHomeomorphOnePoint`). -/
noncomputable def collapseClosed (hY : IsClosed Y) : C(M, OnePoint ↥Yᶜ) :=
  ⟨onePointCollapse Subtype.val id,
    continuous_onePointCollapse hY.isOpen_compl.isOpenEmbedding_subtypeVal isProperMap_id⟩

/-- The collapse of `Y` is the collapse along the inclusion of its complement. -/
theorem coe_collapseClosed (hY : IsClosed Y) :
    ⇑(collapseClosed hY) = onePointCollapse (Subtype.val : ↥Yᶜ → M) id := (rfl)

/-- The collapse of `Y` is the identity on the complement of `Y`. -/
@[simp]
theorem collapseClosed_apply_coe (hY : IsClosed Y) (x : ↥Yᶜ) : collapseClosed hY x = x :=
  onePointCollapse_apply Subtype.val_injective id x

/-- The collapse of `Y` sends exactly the points of `Y` to `∞`. -/
@[simp]
theorem collapseClosed_eq_infty_iff (hY : IsClosed Y) {x : M} :
    collapseClosed hY x = ∞ ↔ x ∈ Y :=
  (onePointCollapse_eq_infty_iff Subtype.val_injective).trans (by simp)

/-- The collapse of `Y` is a map of pairs from `(M, Y)` to the compactification with its point at
infinity. -/
theorem mapsTo_collapseClosed (hY : IsClosed Y) : MapsTo (collapseClosed hY) Y {∞} :=
  fun _ ↦ (collapseClosed_eq_infty_iff hY).2

/-- The collapse of `Y` is a bijection from the complement of `Y` onto the complement of `∞`. -/
theorem bijOn_collapseClosed (hY : IsClosed Y) : BijOn (collapseClosed hY) Yᶜ {∞}ᶜ := by
  have h := bijOn_onePointCollapse (e := (Subtype.val : ↥Yᶜ → M)) Subtype.val_injective
    bijective_id
  rwa [Subtype.range_coe] at h

/-- The one-point compactification of the complement of a closed subset of a locally compact
Hausdorff space is Hausdorff. -/
theorem _root_.IsClosed.t2Space_onePoint_compl [LocallyCompactSpace M] (hY : IsClosed Y) :
    T2Space (OnePoint ↥Yᶜ) :=
  have := hY.isOpen_compl.locallyCompactSpace
  inferInstance

section Compact

variable [CompactSpace M] (hY : IsClosed Y)

/-- For a closed subset `Y` of a compact Hausdorff space `M`, the collapse of `Y` identifies the
pointed quotient `M/Y` with the one-point compactification of `M ∖ Y`. -/
noncomputable def ordinaryPairQuotientHomeomorphOnePoint :
    (TopPair.ofSubset (X := TopCat.of M) Y).ordinaryPairQuotient ≃ₜ OnePoint ↥Yᶜ :=
  have := hY.t2Space_onePoint_compl
  TopPair.ordinaryPairQuotientHomeomorph (Y := TopCat.of (OnePoint ↥Yᶜ)) _
    (TopCat.ofHom (collapseClosed hY)) ∞
    (fun _ ↦ (collapseClosed_eq_infty_iff hY).trans
      (Set.ext_iff.1 (TopPair.range_ofSubset_map (X := TopCat.of M) (B := Y)) _).symm)
    (fun x _ hx h ↦ (bijOn_collapseClosed hY).injOn (fun hxY ↦ hx ⟨⟨x, hxY⟩, rfl⟩)
      (fun hxY ↦ hx ⟨⟨x, (collapseClosed_eq_infty_iff hY).1
        (h.trans ((collapseClosed_eq_infty_iff hY).2 hxY))⟩, rfl⟩) h)
    fun _ hz ↦ let ⟨x, _, hx⟩ := (bijOn_collapseClosed hY).surjOn hz; ⟨x, hx⟩

/-- The identification of `M/Y` with the one-point compactification of `M ∖ Y` carries the quotient
map to the collapse of `Y`. -/
@[simp]
theorem ordinaryPairQuotientHomeomorphOnePoint_π (x : M) :
    ordinaryPairQuotientHomeomorphOnePoint hY
      ((TopPair.ofSubset (X := TopCat.of M) Y).ordinaryPairQuotientπ x) = collapseClosed hY x :=
  have := hY.t2Space_onePoint_compl
  TopPair.ordinaryPairQuotientHomeomorph_π (Y := TopCat.of (OnePoint ↥Yᶜ))
    (TopPair.ofSubset (X := TopCat.of M) Y) (f := TopCat.ofHom (collapseClosed hY)) _ _ _ x

/-- The identification of `M/Y` with the one-point compactification of `M ∖ Y` sends the basepoint
to `∞`. -/
@[simp]
theorem ordinaryPairQuotientHomeomorphOnePoint_basepoint :
    ordinaryPairQuotientHomeomorphOnePoint hY
      (TopPair.ofSubset (X := TopCat.of M) Y).ordinaryPairQuotientBasepoint = ∞ :=
  have := hY.t2Space_onePoint_compl
  TopPair.ordinaryPairQuotientHomeomorph_basepoint _ _ _ _

include hY in
/-- The pointed quotient of a compact Hausdorff space by a closed subset is Hausdorff. -/
theorem _root_.IsClosed.t2Space_ordinaryPairQuotient :
    T2Space (TopPair.ofSubset (X := TopCat.of M) Y).ordinaryPairQuotient :=
  have := hY.t2Space_onePoint_compl
  (ordinaryPairQuotientHomeomorphOnePoint hY).symm.t2Space

end Compact

end Closed

end TauCeti
