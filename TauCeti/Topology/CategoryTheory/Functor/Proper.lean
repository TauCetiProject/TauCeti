/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CategoryTheory.FullSubcategory
public import TauCeti.Topology.CategoryTheory.Groupoid.Basic
public import TauCeti.Topology.CategoryTheory.InducedCategory

/-!
# Properness along essential equivalences

A functor `F : C ⥤ D` between categories whose objects and total arrows carry topologies is an
essential equivalence (`CategoryTheory.Functor.IsEssentialEquivalence`), in the topological sense
of Moerdijk and Mrčun, when it is

* full in the topological sense (`CategoryTheory.Functor.IsTopologicallyFull`): it is full and
  continuous on objects, and the total arrows of `C` carry the topology induced by
  `a ↦ (F a, a.left, a.right)`, so that, when `F` is also faithful, they are the fibre product of
  the arrows of `D` with `C × C` over `D × D`;
* essentially surjective in the topological sense
  (`CategoryTheory.Functor.IsTopologicallyEssSurj`): every object `y` of `D` has a neighbourhood
  on which an object `c y'` of `C` and an arrow `F (c y') ⟶ y'` of `D` can be chosen continuously
  at `y`.

Moerdijk and Mrčun also ask `F` to be faithful; nothing here needs it.

For a Lie groupoid essential equivalence, the second condition comes from the surjective
submersion `(x, g) ↦ t g` defined on pairs of an object `x` and an arrow `g` out of `F x`.

This file proves that properness of the source–target map `a ↦ (a.left, a.right)` passes along
such functors in both directions.

* `CategoryTheory.Functor.isProperMap_source_target_of_isTopologicallyFull`: if `F` is
  topologically full, properness for `D` gives properness for `C`. For the pullback groupoid along
  a continuous map this is `CategoryTheory.InducedCategory.isProperMap_source_target`.
* `CategoryTheory.Functor.isProperMap_source_target_of_isTopologicallyEssSurj`: if `D` is a
  topological groupoid and `F` is full, continuous on total arrows and topologically essentially
  surjective, properness for `C` gives properness for `D`. Near a pair `(y, z)`, an arrow
  `g : y' ⟶ z'` of `D` is conjugated by the chosen arrows into an arrow between images of
  objects of `C`, which is the image of an arrow of `C`.
* `CategoryTheory.Functor.isProperMap_source_target_iff_of_isEssentialEquivalence`: for an
  essential equivalence onto a topological groupoid the two properness conditions are equivalent.

Neither direction uses faithfulness, a separation axiom, or any topology on individual hom types.

When the target map of `D` is a local homeomorphism, as for an étale groupoid, the continuous local
choices exist as soon as `F` is essentially surjective and its object map is a local
homeomorphism (`CategoryTheory.Functor.isTopologicallyEssSurj_of_isLocalHomeomorph`). Hence
properness of an étale groupoid is detected on its full restriction to any open set of objects
meeting every isomorphism class (`TauCeti.isProperMap_source_target_fullSubcategory_iff`), and on
its pullback along any local homeomorphism whose image meets every isomorphism class, such as the
disjoint union of a family of charts
(`CategoryTheory.InducedCategory.isProperMap_source_target_iff`).

## References

* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Cambridge Stud. Adv.
  Math. 91, Cambridge University Press (2003), Chapter 5.
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2.
-/

public section

open CategoryTheory Filter Topology

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Category D] [TopologicalSpace C] [TopologicalSpace D]
  [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)]

/-- A functor is *topologically full* when it is full and continuous on objects, and the total
arrows of its source carry the topology induced by `a ↦ (F a, a.left, a.right)`. -/
structure IsTopologicallyFull (F : C ⥤ D) : Prop where
  /-- The functor is full. -/
  full : F.Full
  /-- Continuity of the object map. -/
  continuous_obj : Continuous F.obj
  /-- The arrow topology of the source is induced by the image arrow and the two endpoints. -/
  isInducing : IsInducing fun a : Quiver.Total C ↦ (F.toPrefunctor.mapTotal a, a.left, a.right)

/-- A functor is *topologically essentially surjective* when near every object `y` of the target
one can choose an object `c y'` of the source and an arrow `α y' : F (c y') ⟶ y'`, both continuous
at `y`. -/
structure IsTopologicallyEssSurj (F : C ⥤ D) : Prop where
  /-- Continuous local choices of a preimage object and of an arrow from its image. -/
  exists_local_section : ∀ y : D, ∃ (c : D → C) (α : D → Quiver.Total D), ContinuousAt c y ∧
    ContinuousAt α y ∧ ∀ᶠ y' in 𝓝 y, (α y').left = F.obj (c y') ∧ (α y').right = y'

/-- A functor is an *essential equivalence* when it is topologically full and topologically
essentially surjective. Faithfulness, which Moerdijk and Mrčun also ask for, is not included. -/
structure IsEssentialEquivalence (F : C ⥤ D) : Prop
    extends F.IsTopologicallyFull, F.IsTopologicallyEssSurj

/-- **Properness pulls back along a topologically full functor.** Let `F : C ⥤ D` be full and
continuous on objects, and let the total arrows of `C` carry the topology induced by
`a ↦ (F a, a.left, a.right)`. If the source–target map of `D` is proper, so is that of `C`. -/
theorem isProperMap_source_target_of_isTopologicallyFull {F : C ⥤ D}
    (hFt : F.IsTopologicallyFull) (hp : IsProperMap fun a : Quiver.Total D ↦ (a.left, a.right)) :
    IsProperMap fun a : Quiver.Total C ↦ (a.left, a.right) := by
  obtain ⟨_, hF, hFi⟩ := hFt
  refine isProperMap_iff_ultrafilter.2 ⟨continuous_snd.comp hFi.continuous, fun 𝒰 p h ↦ ?_⟩
  have hF𝒰 : Tendsto (fun a : Quiver.Total D ↦ (a.left, a.right))
      (𝒰.map F.toPrefunctor.mapTotal) (𝓝 (F.obj p.1, F.obj p.2)) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    exact ((hF.prodMap hF).tendsto p).comp h
  obtain ⟨⟨y, z, g⟩, hg, hle⟩ := hp.ultrafilter_le_nhds_of_tendsto hF𝒰
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
  -- The limit arrow of `D` is the image of an arrow of `C` with the limit endpoints.
  have hk : F.toPrefunctor.mapTotal ⟨p.1, p.2, F.preimage g⟩ = ⟨F.obj p.1, F.obj p.2, g⟩ :=
    congrArg (Quiver.Total.mk _ _) (F.map_preimage g)
  refine ⟨⟨p.1, p.2, F.preimage g⟩, rfl, hFi.tendsto_nhds_iff.2 (Tendsto.prodMk_nhds ?_ h)⟩
  rw [hk]
  exact hle

/-- **Properness descends along a topologically essentially surjective full functor.** Let `D`
be a topological groupoid and `F : C ⥤ D` a full functor, continuous on total arrows. Suppose that
near every object `y` of `D` one can choose an object `c y'` of `C` and an arrow
`α y' : F (c y') ⟶ y'`, both continuous at `y`. If the source–target map of `C` is proper, so is
that of `D`. -/
theorem isProperMap_source_target_of_isTopologicallyEssSurj [IsGroupoid D]
    [TauCeti.IsTopologicalGroupoid D] {F : C ⥤ D} [F.Full]
    (hF : Continuous F.toPrefunctor.mapTotal) (hsec : F.IsTopologicallyEssSurj)
    (hp : IsProperMap fun a : Quiver.Total C ↦ (a.left, a.right)) :
    IsProperMap fun a : Quiver.Total D ↦ (a.left, a.right) := by
  refine isProperMap_iff_ultrafilter.2 ⟨by fun_prop, fun 𝒰 p h ↦ ?_⟩
  obtain ⟨c, α, hc, hα, hcα⟩ := hsec.exists_local_section p.1
  obtain ⟨c', β, hc', hβ, hc'β⟩ := hsec.exists_local_section p.2
  have hy : Tendsto Quiver.Total.left 𝒰 (𝓝 p.1) := (continuous_fst.tendsto p).comp h
  have hz : Tendsto Quiver.Total.right 𝒰 (𝓝 p.2) := (continuous_snd.tendsto p).comp h
  -- Restrict `𝒰` to the set `S` of arrows whose endpoints are in the domains of the two local
  -- choices.
  let S : Set (Quiver.Total D) := {g | ((α g.left).left = F.obj (c g.left) ∧
    (α g.left).right = g.left) ∧ ((β g.right).left = F.obj (c' g.right) ∧
      (β g.right).right = g.right)}
  have hrange : Set.range ((↑) : S → Quiver.Total D) ∈ 𝒰 :=
    Subtype.range_coe ▸ (hy.eventually hcα).and (hz.eventually hc'β)
  let 𝒱 : Ultrafilter S := 𝒰.comap Subtype.val_injective hrange
  have hmap : Filter.map ((↑) : S → Quiver.Total D) 𝒱 = 𝒰 := by
    rw [Ultrafilter.coe_comap, map_comap_of_mem hrange]
  have h𝒱 {f : Quiver.Total D → D} {l : Filter D} (hf : Tendsto f 𝒰 l) :
      Tendsto (fun g : S ↦ f g) 𝒱 l := tendsto_map'_iff.1 (hmap ▸ hf)
  -- On `S`, the arrow `m g = α g.left ≫ g ≫ (β g.right)⁻¹` joins images of objects of `C`, so it
  -- is the image of an arrow `Φ g` of `C`.
  let m (g : S) : Quiver.Total D :=
    ((α g.val.left).comp g g.property.1.2).comp ⟨(β g.val.right).right, (β g.val.right).left,
      CategoryTheory.inv (β g.val.right).hom⟩ (by simpa using g.property.2.2.symm)
  let Φ (g : S) : Quiver.Total C :=
    ⟨c g.val.left, c' g.val.right,
      F.preimage (Quiver.homOfEq (m g).hom (by simp [m, g.property.1.1])
        (by simp [m, g.property.2.1]))⟩
  have hΦ (g : S) : F.toPrefunctor.mapTotal (Φ g) = m g := by
    rw [Prefunctor.mapTotal_mk]
    exact (congrArg (Quiver.Total.mk _ _) (F.map_preimage _)).trans
      (Quiver.Total.mk_homOfEq _ _ _)
  -- The arrows `Φ g` converge in `C`, by properness.
  have hΦ𝒱 : Tendsto (fun a : Quiver.Total C ↦ (a.left, a.right)) (𝒱.map Φ)
      (𝓝 (c p.1, c' p.2)) :=
    (hc.tendsto.comp (h𝒱 hy)).prodMk_nhds (hc'.tendsto.comp (h𝒱 hz))
  obtain ⟨k, hk, hle⟩ := hp.ultrafilter_le_nhds_of_tendsto hΦ𝒱
  obtain ⟨⟨hαl, hαr⟩, ⟨hβl, hβr⟩⟩ := And.intro hcα.self_of_nhds hc'β.self_of_nhds
  obtain ⟨hkl, hkr⟩ := Prod.mk.inj hk
  -- Undo the conjugation: `g = (α g.left)⁻¹ ≫ m g ≫ β g.right` depends continuously on the three
  -- arrows.
  have hαinv : Tendsto (fun g : S ↦ (⟨(α g.val.left).right, (α g.val.left).left,
      CategoryTheory.inv (α g.val.left).hom⟩ : Quiver.Total D)) 𝒱
      (𝓝 ⟨(α p.1).right, (α p.1).left, CategoryTheory.inv (α p.1).hom⟩) :=
    TauCeti.IsTopologicalGroupoid.continuous_inverse.continuousAt.tendsto.comp
      (hα.tendsto.comp (h𝒱 hy))
  have hval := hαinv.totalComp ((((hF.tendsto k).comp hle).congr hΦ).totalComp
    (hβ.tendsto.comp (h𝒱 hz)) (fun g ↦ by simp [m, g.property.2.1]) (by simp [hkr, hβl]))
      (fun g ↦ by simp [m, g.property.1.1]) (by simp [hkl, hαl])
  replace hval : Tendsto (fun g : S ↦ g.val) 𝒱 _ := hval.congr fun g ↦ by
    dsimp only [Function.comp_apply]
    rw [Quiver.Total.comp_congr rfl (Quiver.Total.comp_inv_comp_right _ _ _ _) _ (by simp),
      Quiver.Total.inv_comp_comp]
  refine ⟨_, ?_, hmap.ge.trans hval⟩
  simp [hαr, hβr]

/-- **Properness is invariant under essential equivalences.** Let `D` be a topological groupoid
and `F : C ⥤ D` an essential equivalence. Then the source–target map of `C` is proper exactly when
that of `D` is. -/
theorem isProperMap_source_target_iff_of_isEssentialEquivalence [IsGroupoid D]
    [TauCeti.IsTopologicalGroupoid D] {F : C ⥤ D} (hF : F.IsEssentialEquivalence) :
    IsProperMap (fun a : Quiver.Total C ↦ (a.left, a.right)) ↔
      IsProperMap fun a : Quiver.Total D ↦ (a.left, a.right) :=
  have := hF.full
  ⟨isProperMap_source_target_of_isTopologicallyEssSurj
      (continuous_fst.comp hF.isInducing.continuous) hF.toIsTopologicallyEssSurj,
    isProperMap_source_target_of_isTopologicallyFull hF.toIsTopologicallyFull⟩

omit [TopologicalSpace (Quiver.Total C)] in
/-- **Essential surjectivity along a local homeomorphism is topological.** Let `D` be a
topological groupoid whose target map is a local homeomorphism, and `F : C ⥤ D` an essentially
surjective functor whose object map is a local homeomorphism. Then `F` is topologically
essentially surjective. -/
theorem isTopologicallyEssSurj_of_isLocalHomeomorph [IsGroupoid D]
    [TauCeti.IsTopologicalGroupoid D]
    (ht : IsLocalHomeomorph (Quiver.Total.right : Quiver.Total D → D)) {F : C ⥤ D} [F.EssSurj]
    (hFo : IsLocalHomeomorph F.obj) : F.IsTopologicallyEssSurj := by
  refine ⟨fun y ↦ ?_⟩
  -- A local inverse `φ.symm` of the target through an arrow `F x ⟶ y` gives arrows into objects
  -- near `y`; their sources stay near `F x`, where a local inverse `ψ.symm` of `F.obj` lifts them.
  obtain ⟨φ, hgφ, hφ⟩ := ht ⟨F.obj (F.objPreimage y), y, (F.objObjPreimageIso y).hom⟩
  obtain ⟨ψ, hxψ, hψ⟩ := hFo (F.objPreimage y)
  have hy : y ∈ φ.target := by
    have := φ.map_source hgφ
    rw [← hφ] at this
    exact this
  have hτ : ContinuousAt (fun y' ↦ (φ.symm y').left) y :=
    TauCeti.IsTopologicalGroupoid.continuous_source.continuousAt.comp (φ.continuousAt_symm hy)
  have hτy : (φ.symm y).left ∈ ψ.target := by
    have := φ.left_inv hgφ
    rw [← hφ] at this
    rw [this]
    have := ψ.map_source hxψ
    rw [← hψ] at this
    exact this
  refine ⟨fun y' ↦ ψ.symm (φ.symm y').left, φ.symm,
    (ψ.continuousAt_symm hτy).comp (f := fun y' ↦ (φ.symm y').left) hτ,
    φ.continuousAt_symm hy, ?_⟩
  filter_upwards [hτ.preimage_mem_nhds (ψ.open_target.mem_nhds hτy),
    φ.open_target.mem_nhds hy] with y' hy'ψ hy'φ
  refine ⟨?_, ?_⟩
  · rw [hψ]
    exact (ψ.right_inv hy'ψ).symm
  · have := φ.right_inv hy'φ
    rw [← hφ] at this
    exact this

end CategoryTheory.Functor

namespace TauCeti

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C]

/-- **Properness is detected on an open transversal.** Let `C` be a topological groupoid whose
target map is a local homeomorphism, and `P` an open property of objects meeting every
isomorphism class. The source–target map of the full restriction to `P` is proper exactly when
that of `C` is. -/
theorem isProperMap_source_target_fullSubcategory_iff
    (ht : IsLocalHomeomorph (Quiver.Total.right : Quiver.Total C → C)) {P : ObjectProperty C}
    (hP : IsOpen {x | P x}) (hPC : ∀ y : C, ∃ x, P x ∧ Nonempty (x ≅ y)) :
    IsProperMap (fun a : Quiver.Total P.FullSubcategory ↦ (a.left, a.right)) ↔
      IsProperMap fun a : Quiver.Total C ↦ (a.left, a.right) := by
  have : P.ι.EssSurj := ⟨fun y ↦
    let ⟨x, hx, e⟩ := hPC y
    ⟨⟨x, hx⟩, e⟩⟩
  exact ⟨Functor.isProperMap_source_target_of_isTopologicallyEssSurj P.continuous_mapTotal_ι
    (Functor.isTopologicallyEssSurj_of_isLocalHomeomorph ht
      (isOpenEmbedding_obj_fullSubcategory hP).isLocalHomeomorph),
    isProperMap_source_target_fullSubcategory⟩

end TauCeti

namespace CategoryTheory.InducedCategory

variable {M D : Type*} [Category D] [IsGroupoid D] [TopologicalSpace M] [TopologicalSpace D]
  [TopologicalSpace (Quiver.Total D)] [TauCeti.IsTopologicalGroupoid D] {f : M → D}

/-- **Properness is detected on a refinement by local homeomorphisms.** Let `D` be a topological
groupoid whose target map is a local homeomorphism, and `f : M → D` a local homeomorphism whose
image meets every isomorphism class, such as the disjoint union of a family of charts covering the
orbits. The source–target map of the pullback groupoid along `f` is proper exactly when that of
`D` is. -/
theorem isProperMap_source_target_iff
    (ht : IsLocalHomeomorph (Quiver.Total.right : Quiver.Total D → D)) (hf : IsLocalHomeomorph f)
    (hfD : ∀ y : D, ∃ x, Nonempty (f x ≅ y)) :
    IsProperMap (fun a : Quiver.Total (InducedCategory D f) ↦ ((a.left : M), (a.right : M))) ↔
      IsProperMap fun a : Quiver.Total D ↦ (a.left, a.right) := by
  have : (inducedFunctor f).EssSurj := ⟨fun y ↦
    let ⟨x, e⟩ := hfD y
    ⟨x, e⟩⟩
  exact ⟨Functor.isProperMap_source_target_of_isTopologicallyEssSurj
    (continuous_mapTotal_inducedFunctor f)
    (Functor.isTopologicallyEssSurj_of_isLocalHomeomorph ht hf),
    isProperMap_source_target hf.continuous⟩

end CategoryTheory.InducedCategory
