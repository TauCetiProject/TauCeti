/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Topology.CategoryTheory.Functor.EssentialEquivalence
public import TauCeti.Topology.CategoryTheory.Nerve.Subdivision

/-!
# Morita invariance of the fat classifying space

Let `φ : E ⥤ C` be a functor of topological groupoids which is faithful and topologically full (the
arrows of `E` carry the topology induced from those of `C` and from their endpoints, see
`CategoryTheory.Functor.IsTopologicallyFull`), and suppose that the objects of `C` have a numerable
cover on whose members a preimage up to isomorphism can be chosen continuously
(`CategoryTheory.Functor.HasContinuousLiftsOn`): an open cover with a family of weights subordinate
to it (`TauCeti.IsSubordinateWeights`). Then `φ` induces a homotopy equivalence of fat classifying
spaces (`TauCeti.fatClassifyingSpaceHomotopyEquivOfIsSubordinateWeights`). If the objects of `C`
form a paracompact normal space, a partition of unity gives such weights as soon as `φ` has
continuous local lifts (`CategoryTheory.Functor.HasContinuousLocalLifts`,
`TauCeti.fatClassifyingSpaceHomotopyEquiv`).

These hypotheses are stronger than `CategoryTheory.Functor.IsTopologicalEssentialEquivalence`, which
does not ask `φ` to be faithful and asks for local lifts continuous at one point only. So the
homotopy type of the fat classifying space is the same for two groupoids joined by a span, or a
zigzag, of functors as above, in which each groupoid that is the target of a functor satisfies the
hypothesis on its objects, for instance has a paracompact normal space of objects. In particular the
classifying space of an étale groupoid with paracompact normal space of objects does not change when
its space of objects is refined along a local homeomorphism meeting every orbit
(`TauCeti.fatClassifyingSpaceInducedCategoryHomotopyEquiv`), for instance along a refinement of an
orbifold atlas.

In general `φ` has no continuous inverse functor, and the homotopy inverse is constructed from local
choices. Let `c_a : V_a → E` be local lifts with arrows `γ_a(x) : φ (c_a x) ⟶ x`, over an open cover
`V` of the objects of `C`. As `φ` is fully faithful, they define a functor `(a, x) ↦ c_a x` on
indexed copies of the objects of `C`, and a partition of unity subordinate to `V` turns it into a
map from the fat classifying space of `C` to that of `E`
(`TauCeti.fatClassifyingSpace.subdivide`). Both composites with the map induced by `φ` are again of
this form, for functors which the arrows `γ_a(x)` and their lifts to `E` compare with the identity
functors, so they are homotopic to the identity
(`TauCeti.fatClassifyingSpace.fatClassifyingSpaceMap_homotopic_subdivide`).

## References

* G. Segal, *Classifying spaces and spectral sequences*, Publ. Math. IHÉS **34** (1968), 105–112.
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Sections 2 and 4.
* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Cambridge Stud. Adv.
  Math. 91, Cambridge University Press (2003), Section 5.4.
-/

public noncomputable section

open CategoryTheory Convexity Topology

open scoped ContinuousMap

universe v u w

namespace TauCeti

open IndexedCopies

section Lift

variable {A : Type*} {C E : Type*} [Category C] [Category E] {φ : E ⥤ C} [φ.Full] [φ.Faithful]
  {c : A → C → E}

/-- Objects `c a x` of `E` with isomorphisms `γ a x : φ (c a x) ≅ x` define a functor
`(a, x) ↦ c a x` on indexed copies of the objects of `C`, since `φ` is fully faithful. -/
private def liftCopies (γ : ∀ a x, φ.obj (c a x) ≅ x) : IndexedCopies A C ⥤ E where
  obj m := c m.1 m.2
  map {m m'} h := φ.preimage ((γ m.1 m.2).hom ≫ h.hom ≫ (γ m'.1 m'.2).inv)
  map_id m := φ.map_injective (by simp)
  map_comp f g := φ.map_injective (by simp)

/-- Followed by `φ`, the functor of local lifts is isomorphic to `(a, x) ↦ x`. -/
private def liftCopiesCompIso (γ : ∀ a x, φ.obj (c a x) ≅ x) :
    (inducedFunctor _ : IndexedCopies A C ⥤ C) ⋙ 𝟭 C ≅ liftCopies γ ⋙ φ :=
  NatIso.ofComponents (fun m ↦ (γ m.1 m.2).symm) (by simp [liftCopies])

private theorem comp_preimageIso_hom (γ : ∀ a x, φ.obj (c a x) ≅ x) (a b : A) {x y : E}
    (f : x ⟶ y) :
    f ≫ (φ.preimageIso (γ b (φ.obj y)).symm).hom = (φ.preimageIso (γ a (φ.obj x)).symm).hom ≫
      φ.preimage ((γ a (φ.obj x)).hom ≫ φ.map f ≫ (γ b (φ.obj y)).inv) :=
  φ.map_injective (by simp)

/-- Preceded by `φ`, the functor of local lifts is isomorphic to `(a, e) ↦ e`. -/
private def mapCompLiftCopiesIso (γ : ∀ a x, φ.obj (c a x) ≅ x) :
    (inducedFunctor _ : IndexedCopies A E ⥤ E) ⋙ 𝟭 E ≅ IndexedCopies.map A φ ⋙ liftCopies γ :=
  NatIso.ofComponents (fun m ↦ φ.preimageIso (γ m.1 (φ.obj m.2)).symm)
    -- `(map A φ ⋙ liftCopies γ).map f` is `φ.preimage (_ ≫ φ.map f.hom ≫ _)` by definition of
    -- `IndexedCopies.map` and `liftCopies` on arrows.
    fun f ↦ comp_preimageIso_hom γ _ _ f.hom

end Lift

section Continuity

variable {A : Type*} {C E : Type*} [Category C] [Category E] [TopologicalSpace C]
  [TopologicalSpace E] [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total E)]
  {φ : E ⥤ C} [φ.Full] [φ.Faithful] {c : A → C → E} {V : A → Set C} [IsGroupoid C]
  [IsTopologicalGroupoid C] {γ : ∀ a x, φ.obj (c a x) ≅ x}

/-- The functor of local lifts is continuous wherever the lifts are. -/
private theorem isContinuousOver_liftCopies (hφ : φ.IsTopologicallyFull)
    (hc : ∀ a, ContinuousOn (c a) (V a))
    (hγ : ∀ a, ContinuousOn (fun x ↦ (⟨_, _, (γ a x).hom⟩ : Quiver.Total C)) (V a)) :
    IsContinuousOver (liftCopies γ) V := by
  refine isContinuousOver_iff.2 fun a b ↦ ?_
  have hs := (IsTopologicalGroupoid.continuous_source (C := C)).continuousOn
    (s := {h | h.left ∈ V a ∧ h.right ∈ V b})
  have ht := (IsTopologicalGroupoid.continuous_target (C := C)).continuousOn
    (s := {h | h.left ∈ V a ∧ h.right ∈ V b})
  refine hφ.isInducing.continuousOn_iff.2 (ContinuousOn.prodMk ?_
    (((hc a).comp hs fun _ h ↦ h.1).prodMk ((hc b).comp ht fun _ h ↦ h.2)))
  -- The image under `φ` of the lift of `f : x ⟶ y` is `γ a x ≫ f ≫ (γ b y)⁻¹`.
  refine (((hγ a).comp hs fun _ h ↦ h.1).totalMk_comp (continuousOn_id.totalMk_comp
    ((hγ b).comp ht fun _ h ↦ h.2).totalMk_iso_inv)).congr fun h _ ↦ ?_
  exact congrArg (fun g ↦ (⟨_, _, g⟩ : Quiver.Total C)) (φ.map_preimage _)

end Continuity

section Main

variable {C E : Type u} [Category.{v} C] [Category.{v} E] [IsGroupoid C] [IsGroupoid E]
  [TopologicalSpace C] [TopologicalSpace E] [TopologicalSpace (Quiver.Total C)]
  [TopologicalSpace (Quiver.Total E)] [IsTopologicalGroupoid C] [IsTopologicalGroupoid E]
  {φ : E ⥤ C}

omit [TopologicalSpace (Quiver.Total E)] [IsGroupoid E] [IsTopologicalGroupoid E]
  [IsTopologicalGroupoid C] in
/-- Lifts of the objects in `U`, extended to all of `C` by essential surjectivity. -/
private theorem exists_liftOn [φ.EssSurj] {U : Set C} (hU : φ.HasContinuousLiftsOn U) :
    ∃ (c : C → E) (γ : ∀ x, φ.obj (c x) ≅ x), ContinuousOn c U ∧
      ContinuousOn (fun x ↦ (⟨_, _, (γ x).hom⟩ : Quiver.Total C)) U := by
  classical
  obtain ⟨c, α, hc, hα, h⟩ := hU.exists_continuousOn
  let s (x : C) : Σ e : E, φ.obj e ≅ x := if hx : x ∈ U then
    ⟨c x, asIso (Quiver.homOfEq (α x).hom (h x hx).1 (h x hx).2)⟩
    else ⟨φ.objPreimage x, φ.objObjPreimageIso x⟩
  refine ⟨fun x ↦ (s x).1, fun x ↦ (s x).2, hc.congr fun x hx ↦ ?_, hα.congr fun x hx ↦ ?_⟩
  · simp [s, hx]
  · have hs : s x = ⟨c x, asIso (Quiver.homOfEq (α x).hom (h x hx).1 (h x hx).2)⟩ := by
      simp [s, hx]
    exact (congrArg (fun t : Σ e : E, φ.obj e ≅ x ↦ (⟨_, x, t.2.hom⟩ : Quiver.Total C)) hs).trans
      (Quiver.Total.mk_homOfEq (α x) _ _)

/-- A homotopy inverse of the map induced by a faithful, topologically full functor with continuous
lifts on the members of a numerable cover. -/
private theorem exists_homotopyInverse_fatClassifyingSpaceMap [φ.Faithful]
    (hφ : φ.IsTopologicallyFull) {A : Type w} {V : A → Set C} {ρ : C → StdSimplex ℝ A}
    (hV : ∀ a, IsOpen (V a)) (hρ : IsSubordinateWeights ρ V)
    (hφV : ∀ a, φ.HasContinuousLiftsOn (V a)) :
    ∃ g : C(fatClassifyingSpace C, fatClassifyingSpace E),
      (g.comp (fatClassifyingSpaceMap φ
        hφ.isTopologicallyContinuous.continuous_mapTotal).hom).Homotopic (.id _) ∧
      ((fatClassifyingSpaceMap φ
        hφ.isTopologicallyContinuous.continuous_mapTotal).hom.comp g).Homotopic (.id _) := by
  classical
  have := hφ.full
  have hφt := hφ.isTopologicallyContinuous.continuous_mapTotal
  have : φ.EssSurj := ⟨fun y ↦ let ⟨a, ha⟩ := hρ.exists_mem y; (hφV a).mem_essImage ha⟩
  choose c γ hc hγ using fun a ↦ exists_liftOn (hφV a)
  -- Subdividing uses some linear order of the indices.
  let _ : LinearOrder A := linearOrderOfSTO WellOrderingRel
  let G : IndexedCopies A C ⥤ E := liftCopies γ
  have hG : IsContinuousOver G V := isContinuousOver_liftCopies hφ hc hγ
  have hsC := IsTopologicalGroupoid.continuous_source (C := C)
  have htC := IsTopologicalGroupoid.continuous_target (C := C)
  refine ⟨⟨_, fatClassifyingSpace.continuous_subdivide hsC hV hG hρ⟩, ?_, ?_⟩
  · have h := fatClassifyingSpace.fatClassifyingSpaceMap_homotopic_subdivide (P := 𝟭 E)
      IsTopologicalGroupoid.continuous_source IsTopologicalGroupoid.continuous_target
      Functor.isTopologicallyContinuous_id
      (V := fun a ↦ φ.obj ⁻¹' V a) (fun a ↦ (hV a).preimage hφ.continuous_obj)
      (hρ.comp hφ.continuous_obj) (mapCompLiftCopiesIso γ) fun a ↦ ?_
    · rw [fatClassifyingSpaceMap_id] at h
      convert h.symm using 1
      ext p
      exact fatClassifyingSpace.subdivide_fatClassifyingSpaceMap G _ φ hφt p
    · refine hφ.isInducing.continuousOn_iff.2 (ContinuousOn.prodMk ?_
        (continuousOn_id.prodMk ((hc a).comp hφ.continuous_obj.continuousOn fun _ h ↦ h)))
      refine ((hγ a).totalMk_iso_inv.comp hφ.continuous_obj.continuousOn fun _ h ↦ h).congr
        fun x _ ↦ ?_
      -- The component of `mapCompLiftCopiesIso γ` at `(a, x)` is `φ.preimage (γ a (φ x))⁻¹`, by
      -- definition of `Functor.preimageIso`, so its image under `φ` is `(γ a (φ x))⁻¹`.
      exact congrArg (fun g ↦ (⟨_, _, g⟩ : Quiver.Total C)) (φ.map_preimage _)
  · have h := fatClassifyingSpace.fatClassifyingSpaceMap_homotopic_subdivide (P := 𝟭 C) hsC htC
      Functor.isTopologicallyContinuous_id hV hρ (liftCopiesCompIso γ) fun a ↦
        (hγ a).totalMk_iso_inv
    rw [fatClassifyingSpaceMap_id] at h
    convert h.symm using 1
    ext p
    exact fatClassifyingSpace.fatClassifyingSpaceMap_subdivide G _ φ hφt p

variable (φ) in
/-- **Morita invariance of the fat classifying space**, for a numerable cover. Let `φ : E ⥤ C` be a
faithful and topologically full functor of topological groupoids, and let `V` be an open family of
sets of objects of `C` with continuous lifts of objects on each `V a`. If a family `ρ` of weights is
subordinate to `V`, as for a partition of unity, then the map of fat classifying spaces induced by
`φ` is a homotopy equivalence. -/
def fatClassifyingSpaceHomotopyEquivOfIsSubordinateWeights [φ.Faithful]
    (hφ : φ.IsTopologicallyFull) {A : Type w} {V : A → Set C} {ρ : C → StdSimplex ℝ A}
    (hV : ∀ a, IsOpen (V a)) (hρ : IsSubordinateWeights ρ V)
    (hφV : ∀ a, φ.HasContinuousLiftsOn (V a)) :
    fatClassifyingSpace E ≃ₕ fatClassifyingSpace C where
  toFun := (fatClassifyingSpaceMap φ hφ.isTopologicallyContinuous.continuous_mapTotal).hom
  invFun := (exists_homotopyInverse_fatClassifyingSpaceMap hφ hV hρ hφV).choose
  left_inv := (exists_homotopyInverse_fatClassifyingSpaceMap hφ hV hρ hφV).choose_spec.1
  right_inv := (exists_homotopyInverse_fatClassifyingSpaceMap hφ hV hρ hφV).choose_spec.2

/-- The homotopy equivalence of a functor with continuous lifts on a numerable cover is the map it
induces. -/
@[simp]
theorem coe_fatClassifyingSpaceHomotopyEquivOfIsSubordinateWeights [φ.Faithful]
    (hφ : φ.IsTopologicallyFull) {A : Type w} {V : A → Set C} {ρ : C → StdSimplex ℝ A}
    (hV : ∀ a, IsOpen (V a)) (hρ : IsSubordinateWeights ρ V)
    (hφV : ∀ a, φ.HasContinuousLiftsOn (V a)) :
    ⇑(fatClassifyingSpaceHomotopyEquivOfIsSubordinateWeights φ hφ hV hρ hφV) =
      fatClassifyingSpaceMap φ hφ.isTopologicallyContinuous.continuous_mapTotal :=
  (rfl)

omit [IsGroupoid C] [IsGroupoid E] [TopologicalSpace (Quiver.Total E)] [IsTopologicalGroupoid C]
  [IsTopologicalGroupoid E] in
/-- Over a paracompact normal space of objects, continuous local lifts exist on the members of an
open cover with a subordinate partition of unity. -/
private theorem exists_isSubordinate_hasContinuousLiftsOn [NormalSpace C] [ParacompactSpace C]
    (hφ : φ.HasContinuousLocalLifts) :
    ∃ (V : C → Set C) (ρ : PartitionOfUnity C C), (∀ y, IsOpen (V y)) ∧ ρ.IsSubordinate V ∧
      ∀ y, φ.HasContinuousLiftsOn (V y) := by
  choose U hU hφU using hφ.exists_mem_nhds
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun y ↦ interior (U y))
    (fun _ ↦ isOpen_interior) fun y _ ↦ Set.mem_iUnion.2 ⟨y, mem_interior_iff_mem_nhds.2 (hU y)⟩
  exact ⟨_, ρ, fun _ ↦ isOpen_interior, hρ, fun y ↦ (hφU y).mono interior_subset⟩

variable (φ) in
/-- **Morita invariance of the fat classifying space.** Let `φ : E ⥤ C` be a faithful and
topologically full functor of topological groupoids with continuous local lifts of objects, and
suppose that the objects of `C` form a paracompact normal space. Then the map of fat classifying
spaces induced by `φ` is a homotopy equivalence. -/
def fatClassifyingSpaceHomotopyEquiv [NormalSpace C] [ParacompactSpace C] [φ.Faithful]
    (hφ : φ.IsTopologicallyFull) (hφ' : φ.HasContinuousLocalLifts) :
    fatClassifyingSpace E ≃ₕ fatClassifyingSpace C :=
  have h := (exists_isSubordinate_hasContinuousLiftsOn hφ').choose_spec.choose_spec
  fatClassifyingSpaceHomotopyEquivOfIsSubordinateWeights φ hφ h.1
    h.2.1.isSubordinateWeights_toStdSimplex h.2.2

/-- The homotopy equivalence of a functor with continuous local lifts is the map it induces. -/
@[simp]
theorem coe_fatClassifyingSpaceHomotopyEquiv [NormalSpace C] [ParacompactSpace C] [φ.Faithful]
    (hφ : φ.IsTopologicallyFull) (hφ' : φ.HasContinuousLocalLifts) :
    ⇑(fatClassifyingSpaceHomotopyEquiv φ hφ hφ') =
      fatClassifyingSpaceMap φ hφ.isTopologicallyContinuous.continuous_mapTotal :=
  (rfl)

end Main

section InducedCategory

variable {M D : Type u} [Category.{v} D] [IsGroupoid D] [TopologicalSpace M] [TopologicalSpace D]
  [TopologicalSpace (Quiver.Total D)] [IsTopologicalGroupoid D] [NormalSpace D]
  [ParacompactSpace D] {f : M → D}

/-- **Refinement invariance of the classifying space of an étale groupoid.** Let `D` be a
topological groupoid whose target map is a local homeomorphism and whose objects form a paracompact
normal space, and let `f : M → D` be a local homeomorphism whose image meets every orbit. Then the
pullback of `D` along `f` has the same fat classifying space as `D`, up to homotopy. -/
def fatClassifyingSpaceInducedCategoryHomotopyEquiv (hf : IsLocalHomeomorph f)
    (ht : IsLocalHomeomorph (Quiver.Total.right : Quiver.Total D → D))
    (hsurj : ∀ y : D, ∃ x : M, Nonempty (f x ≅ y)) :
    fatClassifyingSpace (InducedCategory D f) ≃ₕ fatClassifyingSpace D :=
  have : (inducedFunctor f).EssSurj := ⟨hsurj⟩
  have := InducedCategory.isTopologicalGroupoid hf.continuous
  fatClassifyingSpaceHomotopyEquiv (inducedFunctor f)
    (InducedCategory.isTopologicallyFull_inducedFunctor f hf.continuous)
    (Functor.hasContinuousLocalLifts_of_isLocalHomeomorph ht hf)

/-- The homotopy equivalence of a refinement is the map induced by the induced functor. -/
@[simp]
theorem coe_fatClassifyingSpaceInducedCategoryHomotopyEquiv (hf : IsLocalHomeomorph f)
    (ht : IsLocalHomeomorph (Quiver.Total.right : Quiver.Total D → D))
    (hsurj : ∀ y : D, ∃ x : M, Nonempty (f x ≅ y)) :
    ⇑(fatClassifyingSpaceInducedCategoryHomotopyEquiv hf ht hsurj) =
      fatClassifyingSpaceMap (inducedFunctor f)
        (InducedCategory.continuous_mapTotal_inducedFunctor f) :=
  (rfl)

end InducedCategory

end TauCeti
