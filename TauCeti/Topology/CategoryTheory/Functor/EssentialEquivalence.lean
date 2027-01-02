/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CategoryTheory.Functor.Continuous
public import TauCeti.Topology.CategoryTheory.Groupoid.Basic

/-!
# Topological essential equivalences

A functor `F : C ⥤ D` between categories whose objects and total arrows carry topologies is a
topological essential equivalence (`CategoryTheory.Functor.IsTopologicalEssentialEquivalence`), in
the sense of Moerdijk and Mrčun, when it is

* full in the topological sense (`CategoryTheory.Functor.IsTopologicallyFull`): it is full and
  continuous on objects, and the total arrows of `C` carry the topology induced by
  `a ↦ (F a, a.left, a.right)`, so that, when `F` is also faithful, they are the fibre product of
  the arrows of `D` with `C × C` over `D × D`;
* essentially surjective in the topological sense
  (`CategoryTheory.Functor.IsTopologicallyEssSurj`): every object `y` of `D` has a neighbourhood
  on which an object `c y'` of `C` and an arrow `F (c y') ⟶ y'` of `D` can be chosen continuously
  at `y`.

Moerdijk and Mrčun also ask `F` to be faithful; this predicate does not include it.

For a Lie groupoid essential equivalence, the second condition comes from the surjective
submersion `(x, g) ↦ t g` defined on pairs of an object `x` and an arrow `g` out of `F x`.
When the target map of `D` is a local homeomorphism, as for an étale groupoid, the continuous local
choices exist as soon as `F` is essentially surjective and its object map is a local
homeomorphism (`CategoryTheory.Functor.isTopologicallyEssSurj_of_isLocalHomeomorph`).
In both cases the choices are continuous on a whole neighbourhood of `y`, and not only at `y`. This
stronger condition is `CategoryTheory.Functor.HasContinuousLocalLifts`, stated with the predicate
`CategoryTheory.Functor.HasContinuousLiftsOn` for a given set of objects; it is what gluing the
local choices by a partition of unity requires.
Conversely, a topologically essentially surjective functor into a groupoid is essentially
surjective (`CategoryTheory.Functor.IsTopologicallyEssSurj.essSurj`). When every object of `C`
has a compact neighbourhood, the continuous local choices also reach compact sets from compact
sets: every compact set `K` of objects of `D` lies in the targets of arrows out of the image of a
compact set of objects of `C`
(`CategoryTheory.Functor.IsTopologicallyEssSurj.exists_isCompact_forall_mem_exists_nonempty_hom`).

Topological essential equivalences compose
(`CategoryTheory.Functor.IsTopologicalEssentialEquivalence.comp`), when the last category is a
topological groupoid. Topological fullness composes because the arrows of `C` are recorded by
their images in `D` and their endpoints, and those images by their images in `E` and their
endpoints (`CategoryTheory.Functor.IsTopologicallyFull.comp`). For essential surjectivity, a local
choice `F (c₁ y') ⟶ y'` in `D` near `c₂ z`, carried to `E` by the second functor and followed by a
local choice `G (c₂ z') ⟶ z'` in `E`, is a local choice for `F ⋙ G`, continuous because composition
is (`CategoryTheory.Functor.IsTopologicallyEssSurj.comp`). Continuous local lifts compose in the
same way (`CategoryTheory.Functor.HasContinuousLocalLifts.comp`). A topologically full functor is
continuous on total arrows (`CategoryTheory.Functor.IsTopologicallyFull.isTopologicallyContinuous`).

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

/-- A functor *has continuous lifts on* a set `U` of objects of the target when for `y ∈ U` an
object `c y` of the source and an arrow `α y : F (c y) ⟶ y` can be chosen continuously on all
of `U`. -/
structure HasContinuousLiftsOn (F : C ⥤ D) (U : Set D) : Prop where
  /-- Choices of a preimage object and of an arrow from its image, continuous on `U`. -/
  exists_continuousOn : ∃ (c : D → C) (α : D → Quiver.Total D),
    ContinuousOn c U ∧ ContinuousOn α U ∧ ∀ y ∈ U, (α y).left = F.obj (c y) ∧ (α y).right = y

/-- A functor *has continuous local lifts of objects* when it has continuous lifts on a
neighbourhood of every object of the target. This strengthens
`CategoryTheory.Functor.IsTopologicallyEssSurj`, which asks for continuity at that object only. For
Lie groupoids both hold when `(x, g) ↦ t g` is a surjective submersion, by local sections. -/
structure HasContinuousLocalLifts (F : C ⥤ D) : Prop where
  /-- Every object has a neighbourhood with continuous lifts. -/
  exists_mem_nhds : ∀ y₀ : D, ∃ U ∈ 𝓝 y₀, F.HasContinuousLiftsOn U

/-- A functor is a *topological essential equivalence* when it is topologically full and
topologically essentially surjective. Faithfulness, which Moerdijk and Mrčun also ask for, is not
included. -/
structure IsTopologicalEssentialEquivalence (F : C ⥤ D) : Prop
    extends F.IsTopologicallyFull, F.IsTopologicallyEssSurj

/-- Let `F` be a topologically full functor. If the arrows `F.map (f p)` and the endpoints of the
arrows `f p` depend continuously on `p ∈ s`, then so do the arrows `f p`. -/
theorem IsTopologicallyFull.continuousOn_totalMk {F : C ⥤ D} (hF : F.IsTopologicallyFull)
    {X : Type*} [TopologicalSpace X] {s : Set X} {x y : X → C} {f : ∀ p, x p ⟶ y p}
    (hx : ContinuousOn x s) (hy : ContinuousOn y s)
    (hf : ContinuousOn (fun p ↦ (⟨_, _, F.map (f p)⟩ : Quiver.Total D)) s) :
    ContinuousOn (fun p ↦ (⟨_, _, f p⟩ : Quiver.Total C)) s :=
  hF.isInducing.continuousOn_iff.2 (hf.prodMk (hx.prodMk hy))

omit [TopologicalSpace (Quiver.Total C)] in
/-- Continuous lifts on a set restrict to its subsets. -/
theorem HasContinuousLiftsOn.mono {F : C ⥤ D} {U V : Set D} (hF : F.HasContinuousLiftsOn U)
    (hVU : V ⊆ U) : F.HasContinuousLiftsOn V where
  exists_continuousOn :=
    let ⟨c, α, hc, hα, h⟩ := hF.exists_continuousOn
    ⟨c, α, hc.mono hVU, hα.mono hVU, fun y hy ↦ h y (hVU hy)⟩

omit [TopologicalSpace (Quiver.Total C)] in
/-- If a functor into a groupoid has continuous lifts on `U`, the objects in `U` are isomorphic to
objects in its image. -/
theorem HasContinuousLiftsOn.mem_essImage [IsGroupoid D] {F : C ⥤ D} {U : Set D}
    (hF : F.HasContinuousLiftsOn U) {y : D} (hy : y ∈ U) : F.essImage y :=
  let ⟨c, α, _, _, h⟩ := hF.exists_continuousOn
  ⟨c y, ⟨asIso (Quiver.homOfEq (α y).hom (h y hy).1 (h y hy).2)⟩⟩

omit [TopologicalSpace (Quiver.Total C)] in
/-- A functor with continuous local lifts of objects is topologically essentially surjective. -/
theorem HasContinuousLocalLifts.isTopologicallyEssSurj {F : C ⥤ D}
    (hF : F.HasContinuousLocalLifts) : F.IsTopologicallyEssSurj where
  exists_local_section y₀ :=
    let ⟨_, hU, hFU⟩ := hF.exists_mem_nhds y₀
    let ⟨c, α, hc, hα, h⟩ := hFU.exists_continuousOn
    ⟨c, α, hc.continuousAt hU, hα.continuousAt hU, mem_of_superset hU h⟩

omit [TopologicalSpace (Quiver.Total C)] in
/-- **Continuous local lifts along a local homeomorphism.** Let `D` be a topological groupoid
whose target map is a local homeomorphism, and `F : C ⥤ D` an essentially surjective functor whose
object map is a local homeomorphism. Then `F` has continuous local lifts of objects. -/
theorem hasContinuousLocalLifts_of_isLocalHomeomorph [IsGroupoid D]
    [TauCeti.IsTopologicalGroupoid D]
    (ht : IsLocalHomeomorph (Quiver.Total.right : Quiver.Total D → D)) {F : C ⥤ D} [F.EssSurj]
    (hFo : IsLocalHomeomorph F.obj) : F.HasContinuousLocalLifts := by
  refine ⟨fun y ↦ ?_⟩
  -- A local inverse `φ.symm` of the target through an arrow `F x ⟶ y` gives arrows into objects
  -- near `y`; their sources stay near `F x`, where a local inverse `ψ.symm` of `F.obj` lifts them.
  obtain ⟨φ, hgφ, hφ⟩ := ht ⟨F.obj (F.objPreimage y), y, (F.objObjPreimageIso y).hom⟩
  obtain ⟨ψ, hxψ, hψ⟩ := hFo (F.objPreimage y)
  have hy : y ∈ φ.target := by
    have := φ.map_source hgφ
    rw [← hφ] at this
    exact this
  have hτ : ContinuousOn (fun y' ↦ (φ.symm y').left) φ.target :=
    TauCeti.IsTopologicalGroupoid.continuous_source.comp_continuousOn φ.continuousOn_symm
  have hτy : (φ.symm y).left ∈ ψ.target := by
    have := φ.left_inv hgφ
    rw [← hφ] at this
    rw [this]
    have := ψ.map_source hxψ
    rw [← hψ] at this
    exact this
  refine ⟨φ.target ∩ (fun y' ↦ (φ.symm y').left) ⁻¹' ψ.target,
    (hτ.isOpen_inter_preimage φ.open_target ψ.open_target).mem_nhds ⟨hy, hτy⟩,
    fun y' ↦ ψ.symm (φ.symm y').left, φ.symm,
    ψ.continuousOn_symm.comp (hτ.mono Set.inter_subset_left) fun _ h ↦ h.2,
    φ.continuousOn_symm.mono Set.inter_subset_left, fun y' h ↦ ⟨?_, ?_⟩⟩
  · rw [hψ]
    exact (ψ.right_inv h.2).symm
  · have := φ.right_inv h.1
    rw [← hφ] at this
    exact this

omit [TopologicalSpace (Quiver.Total C)] in
/-- **Essential surjectivity along a local homeomorphism is topological.** Let `D` be a
topological groupoid whose target map is a local homeomorphism, and `F : C ⥤ D` an essentially
surjective functor whose object map is a local homeomorphism. Then `F` is topologically
essentially surjective. -/
theorem isTopologicallyEssSurj_of_isLocalHomeomorph [IsGroupoid D]
    [TauCeti.IsTopologicalGroupoid D]
    (ht : IsLocalHomeomorph (Quiver.Total.right : Quiver.Total D → D)) {F : C ⥤ D} [F.EssSurj]
    (hFo : IsLocalHomeomorph F.obj) : F.IsTopologicallyEssSurj :=
  (hasContinuousLocalLifts_of_isLocalHomeomorph ht hFo).isTopologicallyEssSurj

omit [TopologicalSpace (Quiver.Total C)] in
/-- A topologically essentially surjective functor into a groupoid is essentially surjective: the
local choice at `y` itself gives an arrow `F (c y) ⟶ y`, which is an isomorphism. -/
theorem IsTopologicallyEssSurj.essSurj [IsGroupoid D] {F : C ⥤ D}
    (hF : F.IsTopologicallyEssSurj) : F.EssSurj where
  mem_essImage y := by
    obtain ⟨c, α, -, -, hα⟩ := hF.exists_local_section y
    obtain ⟨hl, hr⟩ := hα.self_of_nhds
    exact ⟨c y, ⟨asIso (Quiver.homOfEq (α y).hom hl hr)⟩⟩

omit [TopologicalSpace (Quiver.Total C)] in
/-- **Compact sets of objects are reached from compact sets of preimages.** Let `F : C ⥤ D` be
topologically essentially surjective, where every object of `C` has a compact neighbourhood. For
every compact set `K` of objects of `D` there is a compact set `K'` of objects of `C` such that
every object of `K` is the target of an arrow out of the image of some object of `K'`. -/
theorem IsTopologicallyEssSurj.exists_isCompact_forall_mem_exists_nonempty_hom
    [WeaklyLocallyCompactSpace C] {F : C ⥤ D} (hF : F.IsTopologicallyEssSurj) {K : Set D}
    (hK : IsCompact K) :
    ∃ K' : Set C, IsCompact K' ∧ ∀ y ∈ K, ∃ x ∈ K', Nonempty (F.obj x ⟶ y) := by
  choose c α hc _ hα using hF.exists_local_section
  choose W hW hWc using fun y ↦ exists_compact_mem_nhds (c y y)
  -- Near `y`, the local choice at `y` has its object in the compact neighbourhood `W y`.
  obtain ⟨t, -, hKt⟩ := hK.elim_nhds_subcover
    (fun y ↦ {y' | c y y' ∈ W y ∧ (α y y').left = F.obj (c y y') ∧ (α y y').right = y'})
    fun y _ ↦ ((hc y).eventually_mem (hWc y)).and (hα y)
  refine ⟨⋃ y ∈ t, W y, t.isCompact_biUnion fun y _ ↦ hW y, fun y' hy' ↦ ?_⟩
  obtain ⟨y, hyt, hWy, hl, hr⟩ := Set.mem_iUnion₂.1 (hKt hy')
  exact ⟨c y y', Set.mem_iUnion₂.2 ⟨y, hyt, hWy⟩, ⟨Quiver.homOfEq (α y y').hom hl hr⟩⟩

section Comp

variable {E : Type*} [Category E] [TopologicalSpace E] [TopologicalSpace (Quiver.Total E)]
  {F : C ⥤ D} {G : D ⥤ E}

/-- A topologically full functor is continuous on objects and on total arrows: its total arrow
map is the first component of the inducing map `a ↦ (F a, a.left, a.right)`. -/
theorem IsTopologicallyFull.isTopologicallyContinuous (hF : F.IsTopologicallyFull) :
    F.IsTopologicallyContinuous :=
  ⟨hF.continuous_obj, continuous_fst.comp hF.isInducing.continuous⟩

/-- **Topologically full functors compose.** The arrows of `C` carry the topology induced by
their images in `D` and their endpoints, and those images carry the topology induced by their
images in `E` and their endpoints. -/
theorem IsTopologicallyFull.comp (hF : F.IsTopologicallyFull) (hG : G.IsTopologicallyFull) :
    (F ⋙ G).IsTopologicallyFull where
  full := have := hF.full; have := hG.full; inferInstance
  continuous_obj := hG.continuous_obj.comp hF.continuous_obj
  isInducing := by
    -- Recording an arrow `a` of `C` by `(F a, a.left, a.right)` and then `F a` by
    -- `(G (F a), F a.left, F a.right)` is inducing, and the result is a continuous function of
    -- `(G (F a), a.left, a.right)`.
    have hFc := hF.isTopologicallyContinuous
    refine .of_comp (g := fun p : Quiver.Total E × C × C ↦
        ((p.1, F.obj p.2.1, F.obj p.2.2), p.2.1, p.2.2)) ?_ ?_
      ((hG.isInducing.prodMap .id).comp hF.isInducing)
    · exact (hG.isTopologicallyContinuous.continuous_mapTotal.comp hFc.continuous_mapTotal).prodMk
        (continuous_snd.comp hF.isInducing.continuous)
    · exact (continuous_fst.prodMk
        ((hF.continuous_obj.comp (continuous_fst.comp continuous_snd)).prodMk
          (hF.continuous_obj.comp (continuous_snd.comp continuous_snd)))).prodMk continuous_snd

omit [TopologicalSpace (Quiver.Total C)] in
/-- **Topologically essentially surjective functors compose.** Let `E` be a topological groupoid,
and let `F : C ⥤ D` and `G : D ⥤ E` be topologically essentially surjective, with `G` continuous on
total arrows. Then `F ⋙ G` is topologically essentially surjective: near `z : E`, the object
`c₁ (c₂ z')` and the composite arrow `G (F (c₁ (c₂ z'))) ⟶ G (c₂ z') ⟶ z'` of the local choices
for `G` and for `F` are a continuous local choice. -/
theorem IsTopologicallyEssSurj.comp [IsGroupoid E] [TauCeti.IsTopologicalGroupoid E]
    (hF : F.IsTopologicallyEssSurj) (hG : G.IsTopologicallyEssSurj)
    (hGc : Continuous G.toPrefunctor.mapTotal) : (F ⋙ G).IsTopologicallyEssSurj := by
  classical
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨c₂, α₂, hc₂, hα₂, h₂⟩ := hG.exists_local_section z
  obtain ⟨c₁, α₁, hc₁, hα₁, h₁⟩ := hF.exists_local_section (c₂ z)
  -- Near `z`, the image under `G` of the arrow `α₁ (c₂ z')` of `D` ends where `α₂ z'` starts.
  let u : E → Quiver.Total E := fun z' ↦ G.toPrefunctor.mapTotal (α₁ (c₂ z'))
  have hu : ContinuousAt u z := hGc.continuousAt.comp (hα₁.comp hc₂)
  have h₁' := hc₂.eventually h₁
  have hK : ∀ᶠ z' in 𝓝 z, (u z').right = (α₂ z').left := by
    filter_upwards [h₁', h₂] with z' h₁z' h₂z'
    rw [Prefunctor.mapTotal_right, h₁z'.2, h₂z'.1, Functor.toPrefunctor_obj]
  refine ⟨fun z' ↦ c₁ (c₂ z'),
    fun z' ↦ if h : (u z').right = (α₂ z').left then (u z').comp (α₂ z') h else α₂ z',
    hc₁.comp hc₂, ?_, ?_⟩
  · -- Near `z` the chosen arrow is the composite, continuous because composition is.
    exact hu.dite_totalComp hα₂ hK
  · filter_upwards [hK, h₁', h₂] with z' hz' h₁z' h₂z'
    simp only [hz', ↓reduceDIte]
    simp [u, h₁z'.1, h₂z'.2]

omit [TopologicalSpace (Quiver.Total C)] in
/-- **Functors with continuous local lifts compose.** Let `E` be a topological groupoid, and let
`F : C ⥤ D` and `G : D ⥤ E` have continuous local lifts of objects, with `G` continuous on total
arrows. Then `F ⋙ G` has continuous local lifts of objects: if `c₂` are lifts for `G` near `z : E`
and `c₁` are lifts for `F` near `c₂ z`, then `c₁ (c₂ z')` with the composite arrow
`G (F (c₁ (c₂ z'))) ⟶ G (c₂ z') ⟶ z'` are lifts for `F ⋙ G` near `z`. -/
theorem HasContinuousLocalLifts.comp [IsGroupoid E] [TauCeti.IsTopologicalGroupoid E]
    (hF : F.HasContinuousLocalLifts) (hG : G.HasContinuousLocalLifts)
    (hGc : Continuous G.toPrefunctor.mapTotal) : (F ⋙ G).HasContinuousLocalLifts := by
  classical
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨U, hU, hGU⟩ := hG.exists_mem_nhds z
  obtain ⟨c₂, α₂, hc₂, hα₂, h₂⟩ := (hGU.mono interior_subset).exists_continuousOn
  obtain ⟨V, hV, hFV⟩ := hF.exists_mem_nhds (c₂ z)
  obtain ⟨c₁, α₁, hc₁, hα₁, h₁⟩ := (hFV.mono interior_subset).exists_continuousOn
  have hW : IsOpen (interior U ∩ c₂ ⁻¹' interior V) :=
    hc₂.isOpen_inter_preimage isOpen_interior isOpen_interior
  have hcW := hc₂.mono (Set.inter_subset_left (t := c₂ ⁻¹' interior V))
  -- On this open set, the image under `G` of the arrow `α₁ (c₂ z')` of `D` ends where `α₂ z'`
  -- starts.
  let u : E → Quiver.Total E := fun z' ↦ G.toPrefunctor.mapTotal (α₁ (c₂ z'))
  have hu : ContinuousOn u (interior U ∩ c₂ ⁻¹' interior V) :=
    hGc.comp_continuousOn (hα₁.comp hcW fun _ h ↦ h.2)
  have hK : ∀ z' ∈ interior U ∩ c₂ ⁻¹' interior V, (u z').right = (α₂ z').left := fun z' h ↦ by
    rw [Prefunctor.mapTotal_right, (h₁ _ h.2).2, (h₂ _ h.1).1, Functor.toPrefunctor_obj]
  refine ⟨_, hW.mem_nhds ⟨mem_interior_iff_mem_nhds.2 hU, mem_interior_iff_mem_nhds.2 hV⟩,
    fun z' ↦ c₁ (c₂ z'),
    fun z' ↦ if h : (u z').right = (α₂ z').left then (u z').comp (α₂ z') h else α₂ z',
    hc₁.comp hcW fun _ h ↦ h.2, fun z' h ↦ ?_, fun z' h ↦ ?_⟩
  · -- Near each point of the open set the arrow is the composite of continuous arrows.
    have hz' := hW.mem_nhds h
    exact ((hu.continuousAt hz').dite_totalComp
      ((hα₂.mono Set.inter_subset_left).continuousAt hz')
        (mem_of_superset hz' hK)).continuousWithinAt
  · simp only [hK z' h, ↓reduceDIte]
    simp [u, (h₁ _ h.2).1, (h₂ _ h.1).2]

/-- **Topological essential equivalences compose**, into a topological groupoid. -/
theorem IsTopologicalEssentialEquivalence.comp [IsGroupoid E] [TauCeti.IsTopologicalGroupoid E]
    (hF : F.IsTopologicalEssentialEquivalence) (hG : G.IsTopologicalEssentialEquivalence) :
    (F ⋙ G).IsTopologicalEssentialEquivalence :=
  { hF.toIsTopologicallyFull.comp hG.toIsTopologicallyFull with
    toIsTopologicallyEssSurj := hF.toIsTopologicallyEssSurj.comp hG.toIsTopologicallyEssSurj
      hG.toIsTopologicallyFull.isTopologicallyContinuous.continuous_mapTotal }

end Comp

end CategoryTheory.Functor
