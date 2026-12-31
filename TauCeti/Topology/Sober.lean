/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober
public import TauCeti.Logic.Equiv.Set

import TauCeti.Topology.Closure

/-!
# Generic points and generizations

In a sober space, the generic points of irreducible components are precisely the points
with no proper generization. Every point of a closed subset is a specialization of such a
generic point of that subset, which has no proper generization in the subset
(`IsClosed.exists_maximal_specializes`). These facts let one choose component-generic points
without Noetherianity or a dimension argument. Likewise, a component-generic point of a `T₀` space
in the image of a continuous map from a quasi-sober space is the image of a component-generic point
(`Continuous.exists_mem_genericPoints_specializes_apply_eq`). In a Noetherian space, every dense
open set contains all the component-generic points. In a `T₀` space, so does every dense set which
is locally finite near them (`Dense.genericPoints_subset_of_locallyFinite`).

In a Noetherian quasi-sober space, the union of the closures of the points of a set `s` is closed
as soon as every point outside `s` has a neighbourhood containing none of its specializations in
`s` (`TauCeti.exists_mem_specializes_of_mem_closure`).

In a quasi-sober space where the closure of every component-generic point has nonempty
interior, a generization-stable subset is dense exactly when it contains all component-generic
points, and a nowhere dense subset contains no component-generic point
(`IsNowhereDense.disjoint_genericPoints`).

Even without `T₀`, the component-generic points of a quasi-sober space are the points which are
maximal for the specialization preorder (`TauCeti.isMax_iff_mem_genericPoints`).

In a sober space, `x ↦ closure {x}` is a bijection from component-generic points onto
irreducible components. For a continuous map between sober spaces, bijections on
component-generic points are therefore equivalent to bijections on irreducible components by
closure of image; a continuous generalizing map between quasi-sober spaces sends irreducible
components onto irreducible components by closure of image, and, when the target is irreducible
and `T₀`, every component-generic point to its generic point. The fibre of a generalizing map over
the chosen generic point of an irreducible quasi-sober target is dense, also without `T₀`
(`GeneralizingMap.dense_preimage_genericPoint`). Bijections on component-generic
points restrict along open embeddings, and can be checked on an open cover of the target and its
inverse-image cover of the source; this permits component labels obtained on affine charts to be
glued. For a generalizing map into a quasi-sober space, such as a flat morphism of schemes, a
bijection on irreducible components by closure of image is inverted by taking preimages.
-/

public section

open Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- A generization of a component-generic point has the same closure as that point. -/
theorem Specializes.closure_eq_of_mem_genericPoints {x y : X}
    (hy : y ⤳ x) (hx : x ∈ genericPoints X) : _root_.closure {y} = _root_.closure {x} :=
  (hx.2 isIrreducible_singleton.closure hy.closure_subset).antisymm hy.closure_subset

/-- If a continuous map from a quasi-sober space sends `x` to a component-generic point of a `T₀`
space, then some component-generic point of the source specializing to `x` has the same image. In
particular every component-generic point in the image is the image of a component-generic point. -/
theorem Continuous.exists_mem_genericPoints_specializes_apply_eq {Y : Type*}
    [TopologicalSpace Y] [QuasiSober X] [T0Space Y] {f : X → Y} (hf : Continuous f) {x : X}
    (hx : f x ∈ genericPoints Y) : ∃ η ∈ genericPoints X, η ⤳ x ∧ f η = f x := by
  let C : irreducibleComponents X :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  have hη := (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent
  exact ⟨_, (genericPoints.ofComponent C).property, hη,
    (inseparable_iff_closure_eq.mpr ((hη.map hf).closure_eq_of_mem_genericPoints hx)).eq⟩

attribute [local instance] specializationPreorder in
/-- In a quasi-sober space, the points which are maximal for the specialization preorder, that is,
the points of codimension zero, are exactly the generic points of the irreducible components. A
maximal point has the closure of the generic point of its irreducible component. -/
theorem TauCeti.isMax_iff_mem_genericPoints [QuasiSober X] {x : X} :
    IsMax x ↔ x ∈ genericPoints X := by
  refine ⟨fun h ↦ ?_, fun hx y hxy ↦ specializes_iff_closure_subset.mpr
    (Specializes.closure_eq_of_mem_genericPoints hxy hx).le⟩
  let C : irreducibleComponents X :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  have hη := (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent
  rw [genericPoints, mem_ofPred_eq, hη.closure_subset.antisymm (h hη).closure_subset,
    (genericPoints.isGenericPoint_ofComponent C).def]
  exact C.property

namespace TauCeti

variable [QuasiSober X] [T0Space X]

attribute [local instance] specializationPreorder in
/-- In a sober space, the generic points of irreducible components are exactly the points
with no proper generization. -/
theorem mem_genericPoints_iff {x : X} :
    x ∈ genericPoints X ↔ ∀ y : X, y ⤳ x → y = x := by
  rw [← isMax_iff_mem_genericPoints]
  exact ⟨fun h y hy ↦ (hy.antisymm (h hy)).eq, fun h y hy ↦ (h y hy).le⟩

/-- In a sober space, `x ↦ closure {x}` maps the component-generic points bijectively onto the
irreducible components. -/
theorem bijOn_closure_singleton_genericPoints :
    BijOn (fun x : X ↦ closure {x}) (genericPoints X) (irreducibleComponents X) :=
  Equiv.bijOn_of_coe_eq genericPoints.equiv fun z ↦ by
    rw [genericPoints.equiv_apply]
    exact (genericPoints.isGenericPoint z).def.symm

end TauCeti

/-- The component-generic points are stable under generization. -/
theorem TauCeti.stableUnderGeneralization_genericPoints {X : Type*} [TopologicalSpace X] :
    StableUnderGeneralization (genericPoints X) := by
  intro x y hyx hx
  rw [genericPoints, mem_ofPred_eq,
    hyx.closure_eq_of_mem_genericPoints hx]
  exact hx

/-- If every component-generic point has closure with nonempty interior, a dense set stable
under generization contains every component-generic point. -/
theorem Dense.genericPoints_subset_of_nonempty_interior
    {X : Type*} [TopologicalSpace X] {s : Set X} (hd : Dense s)
    (hinterior : ∀ x ∈ genericPoints X, (interior (closure {x})).Nonempty)
    (hs : StableUnderGeneralization s) : genericPoints X ⊆ s :=
  fun x hx ↦ hd.mem_of_nonempty_interior_closure_singleton hs (hinterior x hx)

/-- If every component-generic point has closure with nonempty interior, a nowhere dense set
contains no component-generic point: the complement of its closure is a dense open. -/
theorem IsNowhereDense.disjoint_genericPoints {X : Type*} [TopologicalSpace X] {Z : Set X}
    (hinterior : ∀ x ∈ genericPoints X, (interior (closure {x})).Nonempty)
    (hZ : IsNowhereDense Z) : Disjoint Z (genericPoints X) := by
  have hU := isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_closure, hZ.closure⟩
  exact Set.disjoint_left.mpr fun _ hz hg ↦ hU.2.genericPoints_subset_of_nonempty_interior
    hinterior hU.1.stableUnderGeneralization hg (subset_closure hz)

/-- In a quasi-sober space where each component-generic point has closure with nonempty
interior, a set stable under generization is dense exactly when it contains all
component-generic points. -/
theorem TauCeti.dense_iff_genericPoints_subset_of_nonempty_interior
    {X : Type*} [TopologicalSpace X] [QuasiSober X] {s : Set X}
    (hinterior : ∀ x ∈ genericPoints X, (interior (closure {x})).Nonempty)
    (hs : StableUnderGeneralization s) : Dense s ↔ genericPoints X ⊆ s :=
  ⟨fun hd ↦ hd.genericPoints_subset_of_nonempty_interior hinterior hs,
    fun h ↦ (dense_iff_closure_eq.mpr genericPoints.closure).mono h⟩

/-- Every point of a closed subset of a quasi-sober space is a specialization of a generic
point of an irreducible component of that subset. -/
theorem IsClosed.exists_genericPoint_specializes {X : Type*} [TopologicalSpace X]
    [QuasiSober X] {s : Set X} (hs : IsClosed s) {x : X} (hx : x ∈ s) :
    ∃ z : s, z ∈ genericPoints s ∧ (z : X) ⤳ x := by
  let : QuasiSober s := hs.isClosedEmbedding_subtypeVal.quasiSober
  let C : irreducibleComponents s :=
    ⟨irreducibleComponent (⟨x, hx⟩ : s), irreducibleComponent_mem_irreducibleComponents _⟩
  refine ⟨(genericPoints.ofComponent C).val, (genericPoints.ofComponent C).property, ?_⟩
  exact ((genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent).map
    continuous_subtypeVal

/-- Every point of a closed subset of a quasi-sober `T₀` space is a specialization of a point of
the subset with no proper generization in the subset, namely the generic point of an irreducible
component of the subset. -/
theorem IsClosed.exists_maximal_specializes {X : Type*} [TopologicalSpace X] [QuasiSober X]
    [T0Space X] {s : Set X} (hs : IsClosed s) {x : X} (hx : x ∈ s) :
    ∃ z ∈ s, z ⤳ x ∧ ∀ y ∈ s, y ⤳ z → y = z := by
  let : QuasiSober s := hs.isClosedEmbedding_subtypeVal.quasiSober
  obtain ⟨z, hz, hzx⟩ := hs.exists_genericPoint_specializes hx
  refine ⟨z, z.property, hzx, fun y hy hyz ↦ ?_⟩
  exact congrArg Subtype.val ((TauCeti.mem_genericPoints_iff.mp hz) ⟨y, hy⟩
    ((subtype_specializes_iff _ _).mpr hyz))

/-- **Closures in Noetherian spaces consisting of specializations.** Let `s` be a subset of a
Noetherian quasi-sober space such that every point `η ∉ s` has a neighbourhood containing no
specialization of `η` in `s`. Then every point of the closure of `s` is a specialization of a point
of `s`, so that the union of the closures of the points of `s` is closed. -/
theorem TauCeti.exists_mem_specializes_of_mem_closure
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] [QuasiSober X] {s : Set X}
    (h : ∀ η ∉ s, ∃ U : Set X, IsOpen U ∧ η ∈ U ∧ ∀ y ∈ s, η ⤳ y → y ∉ U) {x : X}
    (hx : x ∈ closure s) : ∃ y ∈ s, y ⤳ x := by
  obtain ⟨z, hz, hzx⟩ := isClosed_closure.exists_genericPoint_specializes hx
  refine ⟨z, by_contra fun hzs ↦ ?_, hzx⟩
  obtain ⟨U, hU, hzU, hsU⟩ := h z hzs
  -- Near `z`, the closure of `s` consists of specializations of `z`.
  obtain ⟨_, ⟨V, hV, rfl⟩, hne, hVz⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
      (closure {z}) hz
  have hzV : (z : X) ∈ V :=
    (isGenericPoint_closure.mem_open_set_iff (hV.preimage continuous_subtypeVal)).mpr
      (hne.mono (subset_inter hVz subset_rfl))
  obtain ⟨y, ⟨hyU, hyV⟩, hys⟩ := mem_closure_iff.mp z.property (U ∩ V) (hU.inter hV) ⟨hzU, hzV⟩
  have hzy : z ⤳ ⟨y, subset_closure hys⟩ := specializes_iff_mem_closure.mpr (hVz hyV)
  exact hsU y hys (hzy.map continuous_subtypeVal) hyU

/-- In a Noetherian space, a dense open set contains the generic point of every irreducible
component. -/
theorem Dense.genericPoints_subset {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] {U : Set X} (hU : Dense U) (hUo : IsOpen U) :
    genericPoints X ⊆ U := by
  -- Each irreducible component contains a nonempty open set, which meets `U`.
  intro η hη
  obtain ⟨o, ho, hne, hoC⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hη
  obtain ⟨y, hyo, hyU⟩ := hU.inter_open_nonempty o ho hne
  exact (isGenericPoint_closure (x := η)).mem_open_set_iff hUo |>.mpr ⟨y, hoC hyo, hyU⟩

/-- A dense subset of a `T₀` space which is locally finite near the component-generic points
contains all of them. -/
theorem Dense.genericPoints_subset_of_locallyFinite [T0Space X] {s : Set X} (hd : Dense s)
    (hs : ∀ x ∈ genericPoints X, ∃ W ∈ 𝓝 x, (W ∩ s).Finite) : genericPoints X ⊆ s := by
  intro x hx
  obtain ⟨W, hW, hfin⟩ := hs x hx
  have h : x ∈ closure (W ∩ s) := mem_closure_iff_nhds.mpr fun t ht ↦ by
    simpa only [inter_assoc] using mem_closure_iff_nhds.mp (hd x) _ (Filter.inter_mem ht hW)
  rw [← biUnion_of_singleton (W ∩ s), hfin.closure_biUnion] at h
  obtain ⟨y, hy, hyx⟩ := mem_iUnion₂.mp h
  have hxy := (specializes_iff_mem_closure.mpr hyx).closure_eq_of_mem_genericPoints hx
  exact (inseparable_iff_closure_eq.mpr hxy).eq ▸ hy.2

/-- A finite dense subset of a `T₀` space contains every component-generic point. -/
theorem Dense.genericPoints_subset_of_finite [T0Space X] {s : Set X} (hd : Dense s)
    (hs : s.Finite) : genericPoints X ⊆ s :=
  hd.genericPoints_subset_of_locallyFinite fun _ _ ↦
    ⟨univ, Filter.univ_mem, hs.subset inter_subset_right⟩

section Maps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

open TopologicalSpace in
/-- For a continuous map from a Noetherian quasi-sober space to a `T₀` space, if the image of a
closed subset misses a point `η` that specializes to every point of the target, then so does the
closure of that image.

Adapted from [AxiomMath/MMP](https://github.com/AxiomMath/MMP/blob/53e5ba1a99cff54a19cae10b910942ef991710e2/MMP/AlgebraicGeometry/Morphisms/GenericSmoothness.lean#L137-L156). -/
theorem Continuous.notMem_closure_image_of_notMem_image_genericPoint
    [NoetherianSpace X] [QuasiSober X] [T0Space Y]
    {f : X → Y} (hf : Continuous f) {Z : Set X} (hZ : IsClosed Z) {η : Y}
    (hη : ∀ y, η ⤳ y) (hZη : η ∉ f '' Z) : η ∉ closure (f '' Z) := by
  obtain ⟨S, hS, hSZ⟩ := NoetherianSpace.exists_finset_irreducible (⟨Z, hZ⟩ : Closeds X)
  have hZeq : Z = ⋃ C ∈ S, (C : Set X) := by
    simpa [Closeds.coe_finset_sup] using congrArg (fun C : Closeds X ↦ (C : Set X)) hSZ
  have hcl : closure (f '' Z) ⊆ ⋃ C ∈ S, closure (f '' (C : Set X)) := by
    rw [hZeq, Set.image_iUnion₂]
    exact closure_minimal (Set.iUnion₂_mono fun _ _ ↦ subset_closure)
      (S.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure)
  intro hmem
  obtain ⟨C, hCS, hηC⟩ := Set.mem_iUnion₂.mp (hcl hmem)
  obtain ⟨g, hg⟩ : ∃ g, IsGenericPoint g (C : Set X) :=
    ⟨_, (hS ⟨C, hCS⟩).isGenericPoint_genericPoint C.isClosed⟩
  have h₁ : f '' (C : Set X) ⊆ closure {f g} := by
    rw [← isGenericPoint_def.mp hg, ← Set.image_singleton]
    exact image_closure_subset_closure_image hf
  have hsp : f g ⤳ η :=
    specializes_iff_mem_closure.mpr (closure_minimal h₁ isClosed_closure hηC)
  exact hZη ⟨g, hZeq ▸ Set.mem_iUnion₂.mpr ⟨C, hCS, hg.mem⟩, (hsp.antisymm (hη _)).eq⟩

/-- A continuous generalizing map into a quasi-sober space sends component-generic points to
component-generic points. -/
theorem GeneralizingMap.mapsTo_genericPoints [QuasiSober Y] {f : X → Y}
    (hf : GeneralizingMap f) (hc : Continuous f) :
    MapsTo f (genericPoints X) (genericPoints Y) := by
  intro x hx
  refine ⟨isIrreducible_singleton.closure, fun Z hZ hxZ ↦ ?_⟩
  have hη := hZ.isGenericPoint_genericPoint_closure
  obtain ⟨x', hx'x, hx'⟩ := hf (hη.specializes
    (subset_closure (hxZ (subset_closure (mem_singleton _)))))
  have hxx' : x ⤳ x' := specializes_iff_closure_subset.mpr
    (hx'x.closure_eq_of_mem_genericPoints hx).le
  have hfx : f x ⤳ hZ.genericPoint := hx' ▸ hxx'.map hc
  exact subset_closure.trans (hη.def ▸ hfx.closure_subset)

/-- A continuous generalizing map, for instance a flat morphism of schemes, sends the generic
point of every irreducible component of its source to the generic point of an irreducible
quasi-sober `T₀` target. -/
theorem GeneralizingMap.apply_eq_genericPoint_of_mem_genericPoints [QuasiSober Y] [T0Space Y]
    [IrreducibleSpace Y] {f : X → Y} (hf : GeneralizingMap f) (hc : Continuous f) {x : X}
    (hx : x ∈ genericPoints X) : f x = genericPoint Y :=
  (TauCeti.mem_genericPoints_iff.mp (hf.mapsTo_genericPoints hc hx) _
    ((genericPoint_spec Y).specializes (mem_univ (f x)))).symm

/-- The fibre over the generic point of a generalizing map, for instance of a flat morphism of
schemes, into an irreducible quasi-sober space is dense: every point of the source generalizes to
a point over the generic point. -/
theorem GeneralizingMap.dense_preimage_genericPoint [QuasiSober Y] [IrreducibleSpace Y]
    {f : X → Y} (hf : GeneralizingMap f) : Dense (f ⁻¹' {genericPoint Y}) := by
  intro x
  obtain ⟨x', hx'x, hx'⟩ := hf (genericPoint_specializes (f x))
  exact closure_mono (singleton_subset_iff.2 hx') (specializes_iff_mem_closure.1 hx'x)

/-- A continuous generalizing map between quasi-sober spaces, for instance a flat morphism of
schemes, sends the irreducible components of its source onto irreducible components of its
target by closure of image. -/
theorem GeneralizingMap.mapsTo_closure_image_irreducibleComponents [QuasiSober X]
    [QuasiSober Y] {f : X → Y} (hf : GeneralizingMap f) (hc : Continuous f) :
    MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y) := by
  intro C hC
  let η := genericPoints.ofComponent ⟨C, hC⟩
  have hη : IsGenericPoint η.val C := genericPoints.isGenericPoint_ofComponent ⟨C, hC⟩
  have hmem : f η ∈ genericPoints Y := hf.mapsTo_genericPoints hc η.property
  dsimp only
  rw [← hη.def, ← (isGenericPoint_closure.image hc).def]
  -- Membership in `genericPoints Y` is by definition that `closure {f η}` is a component.
  exact hmem

/-- A point is component-generic if and only if its image under an open embedding is
component-generic in the ambient space. -/
@[simp]
theorem Topology.IsOpenEmbedding.mem_genericPoints_iff {j : X → Y}
    (hj : IsOpenEmbedding j) (x : X) :
    j x ∈ genericPoints Y ↔ x ∈ genericPoints X := by
  simp only [genericPoints, mem_ofPred_eq]
  have hcl : closure {x} = j ⁻¹' closure {j x} := by
    rw [hj.isEmbedding.closure_eq_preimage_closure_image, image_singleton]
  constructor
  · intro hx
    rw [hcl]
    exact preimage_mem_irreducibleComponents hx hj
      ⟨j x, subset_closure (mem_singleton _), ⟨x, rfl⟩⟩
  · intro hx
    refine ⟨isIrreducible_singleton.closure, fun Z hZ hxZ ↦ ?_⟩
    have hnonempty : (Z ∩ range j).Nonempty :=
      ⟨j x, hxZ (subset_closure (mem_singleton _)), ⟨x, rfl⟩⟩
    have hpre : j ⁻¹' Z ⊆ closure {x} := hx.2 (hZ.preimage hj hnonempty) (by
      rw [hcl]
      exact preimage_mono hxZ)
    refine (subset_closure_inter_of_isPreirreducible_of_isOpen hZ.2
      hj.isOpen_range hnonempty).trans (closure_minimal ?_ isClosed_closure)
    rintro y ⟨hy, z, rfl⟩
    have hz := hpre hy
    rwa [hcl] at hz

/-- An open embedding maps the component-generic points onto the component-generic points in
its range. -/
theorem Topology.IsOpenEmbedding.image_genericPoints {j : X → Y}
    (hj : IsOpenEmbedding j) : j '' genericPoints X = genericPoints Y ∩ range j := by
  have hpre : j ⁻¹' genericPoints Y = genericPoints X :=
    Set.ext fun x ↦ hj.mem_genericPoints_iff x
  rw [← hpre, Set.image_preimage_eq_inter_range]

/-- For a continuous map between sober spaces, bijectivity on component-generic points is
equivalent to bijectivity on irreducible components by closure of image. -/
theorem Continuous.bijOn_genericPoints_iff
    [QuasiSober X] [T0Space X] [QuasiSober Y] [T0Space Y]
    {f : X → Y} (hf : Continuous f) :
    Set.BijOn f (genericPoints X) (genericPoints Y) ↔
      Set.BijOn (fun Z ↦ closure (f '' Z)) (irreducibleComponents X)
        (irreducibleComponents Y) := by
  have hcX := TauCeti.bijOn_closure_singleton_genericPoints (X := X)
  have hcY := TauCeti.bijOn_closure_singleton_genericPoints (X := Y)
  have hcomp : (fun Z ↦ closure (f '' Z)) ∘ (fun x : X ↦ closure {x}) =
      (fun y : Y ↦ closure {y}) ∘ f := funext fun x ↦ by
    simp only [Function.comp_apply]
    exact (isGenericPoint_closure.image hf).def.symm
  rw [← hcX.image_eq, ← bijOn_comp_iff hcX.injOn, hcomp]
  constructor
  · exact hcY.comp
  · intro h
    have hmaps : MapsTo f (genericPoints X) (genericPoints Y) := fun x hx ↦ by
      simpa only [genericPoints, mem_ofPred_eq, Function.comp_apply] using h.mapsTo hx
    refine ⟨hmaps, h.injOn.of_comp, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, hxy⟩ := h.surjOn (hcY.mapsTo hy)
    exact ⟨x, hx, hcY.injOn (hmaps hx) hy hxy⟩

/-- Bijections on component-generic points restrict along open embeddings: if `f` is bijective
on component-generic points, `f (j x) = k (g x)` for open embeddings `j` and `k`, and
`f ⁻¹' range k ⊆ range j`, then `g` is bijective on component-generic points. The maps `f`
and `g` need not be continuous. -/
theorem TauCeti.bijOn_genericPoints_of_isOpenEmbedding
    {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {f : X → Y} {j : U → X} {k : V → Y} {g : U → V}
    (hj : IsOpenEmbedding j) (hk : IsOpenEmbedding k)
    (hrange : f ⁻¹' range k ⊆ range j) (hcomm : ∀ x, f (j x) = k (g x))
    (h : BijOn f (genericPoints X) (genericPoints Y)) :
    BijOn g (genericPoints U) (genericPoints V) := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun v hv ↦ ?_⟩
  · rw [← hk.mem_genericPoints_iff, ← hcomm]
    exact h.mapsTo ((hj.mem_genericPoints_iff x).mpr hx)
  · refine hj.injective (h.injOn ((hj.mem_genericPoints_iff x).mpr hx)
      ((hj.mem_genericPoints_iff y).mpr hy) ?_)
    rw [hcomm, hcomm, hxy]
  · obtain ⟨x, hx, hxv⟩ := h.surjOn ((hk.mem_genericPoints_iff v).mpr hv)
    obtain ⟨u, rfl⟩ := hrange ⟨v, hxv.symm⟩
    refine ⟨u, (hj.mem_genericPoints_iff u).mp hx, hk.injective ?_⟩
    rw [← hcomm, hxv]

/-- A map is bijective on component-generic points exactly when it is so on every chart of an
open cover of the target and its inverse-image cover of the source. The maps `f` and `g i` need
not be continuous, and commute with the open embeddings as `f (j i x) = k i (g i x)`. -/
theorem TauCeti.bijOn_genericPoints_iff_of_isOpenEmbedding
    {ι : Type*} {U V : ι → Type*}
    [∀ i, TopologicalSpace (U i)] [∀ i, TopologicalSpace (V i)]
    {f : X → Y} {j : ∀ i, U i → X} {k : ∀ i, V i → Y} {g : ∀ i, U i → V i}
    (hj : ∀ i, IsOpenEmbedding (j i)) (hk : ∀ i, IsOpenEmbedding (k i))
    (hcover : ∀ y, ∃ i, y ∈ range (k i))
    (hrange : ∀ i, f ⁻¹' range (k i) ⊆ range (j i))
    (hcomm : ∀ i x, f (j i x) = k i (g i x)) :
    BijOn f (genericPoints X) (genericPoints Y) ↔
      ∀ i, BijOn (g i) (genericPoints (U i)) (genericPoints (V i)) := by
  refine ⟨fun h i ↦ TauCeti.bijOn_genericPoints_of_isOpenEmbedding (hj i) (hk i) (hrange i)
    (hcomm i) h, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hcover (f x)
    obtain ⟨z, rfl⟩ := hrange i hi
    rw [hcomm]
    exact (hk i).mem_genericPoints_iff _ |>.mpr
      ((h i).mapsTo ((hj i).mem_genericPoints_iff _ |>.mp hx))
  · intro x hx y hy hxy
    obtain ⟨i, hi⟩ := hcover (f x)
    obtain ⟨z, rfl⟩ := hrange i hi
    obtain ⟨w, rfl⟩ := hrange i (show f y ∈ range (k i) from hxy ▸ hi)
    have hzw : g i z = g i w := (hk i).injective (by simpa only [hcomm] using hxy)
    exact congrArg (j i) ((h i).injOn
      ((hj i).mem_genericPoints_iff _ |>.mp hx)
      ((hj i).mem_genericPoints_iff _ |>.mp hy) hzw)
  · intro y hy
    obtain ⟨i, z, rfl⟩ := hcover y
    obtain ⟨w, hw, hwz⟩ := (h i).surjOn ((hk i).mem_genericPoints_iff _ |>.mp hy)
    exact ⟨j i w, (hj i).mem_genericPoints_iff _ |>.mpr hw, by rw [hcomm, hwz]⟩

/-- **Closure of image and preimage are inverse bijections on irreducible components.** Let
`f` be a generalizing map into a quasi-sober space, for example a flat morphism of
schemes, such that `Z ↦ closure (f '' Z)` maps the irreducible components of the source
bijectively onto those of the target. Then `W ↦ f ⁻¹' W` maps the irreducible components of the
target bijectively onto those of the source, inverting that bijection. -/
theorem GeneralizingMap.invOn_preimage_closure_image_irreducibleComponents
    [QuasiSober Y] {f : X → Y}
    (hf : GeneralizingMap f)
    (h : BijOn (fun Z ↦ closure (f '' Z)) (irreducibleComponents X)
      (irreducibleComponents Y)) :
    InvOn (f ⁻¹' ·) (fun Z ↦ closure (f '' Z))
      (irreducibleComponents X) (irreducibleComponents Y) := by
  have key : LeftInvOn (f ⁻¹' ·) (fun Z ↦ closure (f '' Z))
      (irreducibleComponents X) := by
    intro Z hZ
    refine subset_antisymm (fun x hx ↦ ?_)
      ((subset_preimage_image f Z).trans (preimage_mono subset_closure))
    -- The generic point of the component `closure (f '' Z)` generalizes `f x`; lift it to a
    -- generalization `x'` of `x`, which lies on a component `Z'` with the same closed image.
    have hW := h.mapsTo hZ
    have hη := hW.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hW)
    obtain ⟨x', hx'x, hx'⟩ := hf (hη.specializes hx)
    obtain ⟨Z', hZ', hsub⟩ :=
      exists_mem_irreducibleComponents_subset_of_isIrreducible (closure {x'})
        isIrreducible_singleton.closure
    have hle : closure (f '' Z) ⊆ closure (f '' Z') := by
      rw [← hη.def]
      exact closure_mono (singleton_subset_iff.mpr
        ⟨x', hsub (subset_closure (mem_singleton x')), hx'⟩)
    have hZZ' : Z' = Z := h.injOn hZ' hZ (subset_antisymm (hW.2 (h.mapsTo hZ').1 hle) hle)
    exact hZZ' ▸ hsub (specializes_iff_mem_closure.mp hx'x)
  exact ⟨key, h.surjOn.leftInvOn_of_rightInvOn key⟩

/-- For a generalizing map into a quasi-sober space, a closure-of-image bijection on
irreducible components induces a preimage bijection in the opposite direction. -/
theorem GeneralizingMap.bijOn_preimage_irreducibleComponents [QuasiSober Y] {f : X → Y}
    (hf : GeneralizingMap f)
    (h : BijOn (fun Z ↦ closure (f '' Z)) (irreducibleComponents X)
      (irreducibleComponents Y)) :
    BijOn (f ⁻¹' ·) (irreducibleComponents Y) (irreducibleComponents X) :=
  h.symm (hf.invOn_preimage_closure_image_irreducibleComponents h).symm

end Maps
