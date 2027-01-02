/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.Topology.ContinuousMap.CodRestrict
public import TauCeti.Topology.Homotopy.Path

/-!
# Point-set topology of path components

Paths and path homotopies based in `pathComponent x₀` remain in that component, without any
local path-connectedness assumption. This gives path connectedness of the component as a
subspace; under local path connectedness of the ambient space, openness of path components also
gives local path connectedness of the subspace.

## Main declarations

* `TauCeti.homotopic_pathComponent_of_map_subtypeVal_homotopic`: path homotopies reflect along
  the inclusion of a path component.
* `Topology.IsEmbedding.homotopic_of_map_homotopic`: path homotopies reflect along an embedding
  whose range contains the path component of the source.
* Instances making `↥(pathComponent x₀)` and `↥Set.univ` path connected, and `↥(pathComponent x₀)`
  locally path connected.
* `TauCeti.pathComponentSelf`: a point viewed in its own path component.
* `Homeomorph.pathComponentOfPathConnectedSpace`: a path-connected space is homeomorphic to the
  path component of any of its points.
* `ZerothHomotopy.mk_eq_mk_iff`: two points have the same path component exactly when they are
  joined by a path.
* `Joined.eq_of_totallyDisconnectedSpace` and
  `ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace`: in a totally disconnected space,
  the path components are the points, and every path is constant
  (`Path.subsingleton_of_totallyDisconnectedSpace`).
* `Homeomorph.joined_iff` and `Homeomorph.zerothHomotopyCongr`: a homeomorphism preserves and
  reflects being joined by a path, so it induces a bijection of path components.
* `Homeomorph.pathComponent`: a homeomorphism sending `a` to `b` restricts to a homeomorphism of
  the path component of `a` onto the path component of `b`.
* `TauCeti.PathComponentBasepoints`: a choice of a basepoint in each path component, with
  `TauCeti.PathComponentBasepoints.choose` giving one. Each chosen basepoint is joined to the
  points of its component (`TauCeti.PathComponentBasepoints.joined_point_mk`).
* `Continuous.pathComponent_subset_preimage`: the preimage of a union of path components under a
  continuous map is a union of path components.
* `ContinuousMap.finite_zerothHomotopy_of_finite_image_preimage_pathComponent`: a space has
  finitely many path components if the target does and only finitely many source components
  map into each target component.
* `IsClopen.pathComponent_subset`: a clopen set is a union of path components.
* `IsClopen.isPathConnected_iff_subset_pathComponent`: a clopen set containing `y` is
  path-connected exactly when it lies in the path component of `y`.
* `Path.subtypeHomeomorphOfPathComponentSubset`: paths in a subspace containing the path component
  of their source are the paths in the ambient space. In particular the loop space of a path
  component, at any of its points, is the loop space of the ambient space at that point.
* `ContinuousMap.codRestrictPathComponent`: corestriction of a continuous map out of a
  path-connected space to the path component of the image of a basepoint.
-/

public section

open scoped unitInterval
open Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] (x₀ : X)

/-- Two paths in a subspace `S` containing the path component of their source, which are homotopic
in the ambient space, are already homotopic in `S`: the homotopy never leaves the path component. -/
theorem homotopic_of_map_subtypeVal_homotopic_of_pathComponent_subset {S : Set X} {a b : S}
    (hS : pathComponent (a : X) ⊆ S) {γ δ : Path a b}
    (h : (γ.map continuous_subtypeVal).Homotopic (δ.map continuous_subtypeVal)) :
    γ.Homotopic δ := by
  obtain ⟨H⟩ := h
  have hmem : ∀ p : I × I, H p ∈ S := fun p => hS <|
    Joined.mem_pathComponent
      ((H.evalAt p.2).mem_pathComponent p.1)
      (H.map_zero_left p.2 ▸ (γ.map continuous_subtypeVal).mem_pathComponent p.2)
  exact Path.homotopic_of_continuous_square (fun p => ⟨H p, hmem p⟩)
    (H.continuous.subtype_mk hmem) (fun t => Subtype.ext (H.map_zero_left t))
    (fun t => Subtype.ext (H.map_one_left t)) (fun t => Subtype.ext (H.source t))
    (fun t => Subtype.ext (H.target t))

/-- Two paths in a path component which are homotopic in the ambient space are already
homotopic in the path component. -/
theorem homotopic_pathComponent_of_map_subtypeVal_homotopic
    {a b : pathComponent x₀} {γ δ : Path a b}
    (h : (γ.map continuous_subtypeVal).Homotopic
      (δ.map continuous_subtypeVal)) :
    γ.Homotopic δ :=
  homotopic_of_map_subtypeVal_homotopic_of_pathComponent_subset
    (pathComponent_congr a.property).subset h

/-- The path component of a point, as a subspace, is path connected. -/
instance instPathConnectedSpaceSubtypePathComponent :
    PathConnectedSpace (pathComponent x₀) :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent

omit x₀ in
/-- The universal set of a path-connected space is path connected as a subspace. -/
instance instPathConnectedSpaceSubtypeUniv [PathConnectedSpace X] :
    PathConnectedSpace (Set.univ : Set X) :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_univ

/-- In a locally path connected space the path components are open, hence locally path connected
as subspaces. -/
instance instLocallyPathConnectedSpaceSubtypePathComponent [LocallyPathConnectedSpace X] :
    LocallyPathConnectedSpace (pathComponent x₀) :=
  (IsOpen.pathComponent x₀).locallyPathConnectedSpace

/-- In a path-connected space, the path component of any point is the whole space: the
inclusion of the path component of `x₀` is a homeomorphism onto `X`, and this is its inverse. -/
def _root_.Homeomorph.pathComponentOfPathConnectedSpace [PathConnectedSpace X] :
    X ≃ₜ pathComponent x₀ :=
  (Homeomorph.Set.univ X).symm.trans <|
    Homeomorph.setCongr (Set.eq_univ_of_forall (PathConnectedSpace.joined x₀)).symm

@[simp]
theorem _root_.Homeomorph.coe_pathComponentOfPathConnectedSpace_apply [PathConnectedSpace X]
    (x : X) : (Homeomorph.pathComponentOfPathConnectedSpace x₀ x : X) = x :=
  (rfl)

@[simp]
theorem _root_.Homeomorph.coe_pathComponentOfPathConnectedSpace_symm_apply [PathConnectedSpace X]
    (y : pathComponent x₀) : ((Homeomorph.pathComponentOfPathConnectedSpace x₀).symm y : X) = y :=
  (rfl)

/-- The basepoint of `X`, viewed as a point of its own path component. -/
abbrev pathComponentSelf : (pathComponent x₀ : Set X) :=
  ⟨x₀, mem_pathComponent_self x₀⟩

/-- Two points lie in the same path component exactly when they are joined by a path. -/
@[simp]
theorem _root_.ZerothHomotopy.mk_eq_mk_iff {x y : X} :
    ZerothHomotopy.mk x = ZerothHomotopy.mk y ↔ Joined x y :=
  ⟨Quotient.exact, fun h ↦ ZerothHomotopy.sound h.somePath⟩

/-- In a totally disconnected space, points joined by a path are equal. -/
theorem _root_.Joined.eq_of_totallyDisconnectedSpace [TotallyDisconnectedSpace X] {x y : X}
    (h : Joined x y) : x = y := by
  obtain ⟨γ⟩ := h
  simpa using (isPreconnected_range γ.continuous).subsingleton
    (Set.mem_range_self 0) (Set.mem_range_self 1)

/-- In a totally disconnected space every path is constant, so there is at most one path between
two points. -/
instance _root_.Path.subsingleton_of_totallyDisconnectedSpace [TotallyDisconnectedSpace X]
    (x y : X) : Subsingleton (Path x y) :=
  ⟨fun γ δ ↦ Path.ext <| funext fun t ↦
    ((TotallyDisconnectedSpace.eq_of_continuous γ γ.continuous t 0).trans γ.source).trans
      ((TotallyDisconnectedSpace.eq_of_continuous δ δ.continuous t 0).trans δ.source).symm⟩

/-- In a totally disconnected space, distinct points lie in distinct path components. -/
theorem _root_.ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace
    [TotallyDisconnectedSpace X] : Function.Injective (ZerothHomotopy.mk (X := X)) :=
  fun _ _ h ↦ Joined.eq_of_totallyDisconnectedSpace (Quotient.exact h)

section Homeomorph

variable {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)

/-- Two points are joined by a path exactly when their images under a homeomorphism are. -/
@[simp]
theorem _root_.Homeomorph.joined_iff {a b : X} : Joined (e a) (e b) ↔ Joined a b :=
  ⟨fun h ↦ by simpa using h.map e.symm.continuous, fun h ↦ h.map e.continuous⟩

/-- A homeomorphism induces a bijection of the sets of path components. -/
def _root_.Homeomorph.zerothHomotopyCongr : ZerothHomotopy X ≃ ZerothHomotopy Y :=
  Quotient.congr e.toEquiv fun _ _ ↦ e.joined_iff.symm

@[simp]
theorem _root_.Homeomorph.zerothHomotopyCongr_mk (a : X) :
    e.zerothHomotopyCongr (.mk a) = .mk (e a) := by
  rw [Homeomorph.zerothHomotopyCongr.eq_1]
  -- `Quotient.congr` computes on the class `ZerothHomotopy.mk a = Quotient.mk _ a`
  rfl

@[simp]
theorem _root_.Homeomorph.zerothHomotopyCongr_symm_mk (b : Y) :
    e.zerothHomotopyCongr.symm (.mk b) = .mk (e.symm b) := by
  rw [Equiv.symm_apply_eq, Homeomorph.zerothHomotopyCongr_mk, Homeomorph.apply_symm_apply]

/-- A homeomorphism `e` with `e a = b` restricts to a homeomorphism from the path component of `a`
to the path component of `b`. -/
def _root_.Homeomorph.pathComponent {a : X} {b : Y} (h : e a = b) :
    pathComponent a ≃ₜ pathComponent b :=
  e.sets <| ((e.preimage_pathComponent b).trans <|
    congrArg _root_.pathComponent (e.symm_apply_eq.2 h.symm)).symm

@[simp]
theorem _root_.Homeomorph.coe_pathComponent_apply {a : X} {b : Y} (h : e a = b)
    (x : pathComponent a) : (e.pathComponent h x : Y) = e x :=
  (rfl)

@[simp]
theorem _root_.Homeomorph.coe_pathComponent_symm_apply {a : X} {b : Y} (h : e a = b)
    (y : pathComponent b) : ((e.pathComponent h).symm y : X) = e.symm y :=
  (rfl)

/-- The restriction of `e` to path components sends `a` to `b`. -/
@[simp]
theorem _root_.Homeomorph.pathComponent_apply_self {a : X} {b : Y} (h : e a = b) :
    e.pathComponent h (pathComponentSelf a) = pathComponentSelf b :=
  Subtype.ext h

/-- The inverse of the restriction of `e` to path components sends `b` to `a`. -/
@[simp]
theorem _root_.Homeomorph.pathComponent_symm_apply_self {a : X} {b : Y} (h : e a = b) :
    (e.pathComponent h).symm (pathComponentSelf b) = pathComponentSelf a :=
  Subtype.ext (e.symm_apply_eq.2 h.symm)

end Homeomorph

/-- A choice of a basepoint in each path component of a space: a section of the projection
`ZerothHomotopy.mk` to the set of path components. -/
@[ext]
structure PathComponentBasepoints (X : Type*) [TopologicalSpace X] where
  /-- The chosen basepoint of a path component. -/
  point : ZerothHomotopy X → X
  /-- The chosen basepoint of a path component lies in that component. -/
  mk_point : ∀ c, ZerothHomotopy.mk (point c) = c

attribute [simp] PathComponentBasepoints.mk_point

/-- Some choice of a basepoint in each path component, through a right inverse of the surjection
`ZerothHomotopy.mk`. -/
noncomputable def PathComponentBasepoints.choose (X : Type*) [TopologicalSpace X] :
    PathComponentBasepoints X :=
  ⟨Function.surjInv ZerothHomotopy.mk_surjective, Function.surjInv_eq _⟩

instance (X : Type*) [TopologicalSpace X] : Nonempty (PathComponentBasepoints X) :=
  ⟨PathComponentBasepoints.choose X⟩

/-- The chosen basepoint of the path component of `x` is joined to `x`. -/
theorem PathComponentBasepoints.joined_point_mk (β : PathComponentBasepoints X) (x : X) :
    Joined (β.point (ZerothHomotopy.mk x)) x :=
  Quotient.exact (β.mk_point (ZerothHomotopy.mk x))

/-- A continuous map `f` sends the chosen basepoint of the path component of `y` into the path
component of `f y`. -/
theorem PathComponentBasepoints.mk_apply_point_mk {Y : Type*} [TopologicalSpace Y]
    (β : PathComponentBasepoints Y) {f : Y → X} (hf : Continuous f) (y : Y) :
    ZerothHomotopy.mk (f (β.point (ZerothHomotopy.mk y))) = ZerothHomotopy.mk (f y) :=
  Quotient.sound ((β.joined_point_mk y).map hf)

end TauCeti

/-- **Path homotopies reflect along an embedding whose range contains a path component.** Let
`e : X → Y` be an embedding whose range contains the path component of `e a`. Two paths in `X` from
`a` to `b` whose images in `Y` are homotopic are already homotopic: the homotopy never leaves the
range of `e`. -/
theorem Topology.IsEmbedding.homotopic_of_map_homotopic {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X → Y} (he : IsEmbedding e) {a b : X}
    (hS : pathComponent (e a) ⊆ Set.range e) {p q : Path a b}
    (h : (p.map he.continuous).Homotopic (q.map he.continuous)) : p.Homotopic q := by
  let f := he.toHomeomorph
  -- By definition `f x` is `e x` as a point of `range e` (`Equiv.ofInjective` and
  -- `Equiv.toHomeomorphOfIsInducing` keep the values of `e`), so `hS` bounds the path component of
  -- `f a` and `h` is about the paths `f ∘ p` and `f ∘ q` read in `Y`.
  have hf : (p.map f.continuous).Homotopic (q.map f.continuous) :=
    TauCeti.homotopic_of_map_subtypeVal_homotopic_of_pathComponent_subset hS h
  -- The images of `p` and `q` under `f.symm ∘ f` are `p` and `q`.
  convert (hf.map f.symm.toContinuousMap).pathCast
    (f.symm_apply_apply a).symm (f.symm_apply_apply b).symm using 1 <;>
  · ext t
    exact (f.symm_apply_apply _).symm

/-- **The preimage of a union of path components is a union of path components.** A continuous map
sends the path component of `x` into the path component of its image. -/
theorem Continuous.pathComponent_subset_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {t : Set Y} {f : X → Y} (hf : Continuous f)
    (ht : ∀ y ∈ t, pathComponent y ⊆ t) {x : X} (hx : x ∈ f ⁻¹' t) :
    pathComponent x ⊆ f ⁻¹' t :=
  fun _ hz ↦ ht _ hx (hf.mapsTo_pathComponent x hz)

open Set in
/-- If the target has finitely many path components and only finitely many components
of the source map into each of them, the source has finitely many path components.
It suffices to check target components meeting the image. -/
theorem ContinuousMap.finite_zerothHomotopy_of_finite_image_preimage_pathComponent
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    [Finite (ZerothHomotopy Y)]
    (h : ∀ x, (ZerothHomotopy.mk '' (f ⁻¹' pathComponent (f x))).Finite) :
    Finite (ZerothHomotopy X) := by
  let q : ZerothHomotopy X → ZerothHomotopy Y :=
    ZerothHomotopy.lift (fun x ↦ .mk (f x))
      fun _ _ γ ↦ ZerothHomotopy.sound (γ.map f.continuous)
  refine finite_univ_iff.mp (Finite.of_finite_fibers q (toFinite _) ?_)
  rintro _ ⟨c, -, rfl⟩
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
  refine (h x).subset ?_
  rintro c ⟨-, hc⟩
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective c
  have heq := mem_singleton_iff.mp hc
  simp only [q, ZerothHomotopy.lift_mk] at heq
  exact ⟨y, mem_pathComponent_iff.mpr (ZerothHomotopy.mk_eq_mk_iff.mp heq.symm), rfl⟩

/-- **A clopen set is a union of path components.** A clopen set contains the connected component,
hence the path component, of each of its points. -/
theorem IsClopen.pathComponent_subset {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    (hS : IsClopen S) : ∀ y ∈ S, pathComponent y ⊆ S := fun _ hy ↦
  (pathComponent_subset_component _).trans (hS.connectedComponent_subset hy)

/-- **A clopen set is path-connected exactly when it is a single path component.** A clopen set
containing `y` contains the path component of `y`, so it is path-connected exactly when it lies in
that path component. -/
theorem IsClopen.isPathConnected_iff_subset_pathComponent {Y : Type*} [TopologicalSpace Y]
    {S : Set Y} (hS : IsClopen S) {y : Y} (hy : y ∈ S) :
    IsPathConnected S ↔ S ⊆ pathComponent y := by
  refine ⟨fun h ↦ h.subset_pathComponent hy, fun h ↦ ?_⟩
  rw [h.antisymm (hS.pathComponent_subset y hy)]
  exact isPathConnected_pathComponent

namespace Path

variable {X : Type*} [TopologicalSpace X]

/-- **Paths in a subspace containing a path component.** If a subspace `S` contains the path
component of `a ∈ S`, mapping along the inclusion identifies the paths in `S` from `a` to `b` with
the paths in the ambient space with the same endpoints. The inverse corestricts a path to `S`,
which it never leaves (`Path.mem_pathComponent`). -/
def subtypeHomeomorphOfPathComponentSubset {S : Set X} {a b : S}
    (hS : pathComponent (a : X) ⊆ S) : Path a b ≃ₜ Path (a : X) (b : X) where
  toFun γ := γ.map continuous_subtypeVal
  invFun γ := γ.codRestrict fun t ↦ hS (γ.mem_pathComponent t)
  left_inv γ := by
    ext t
    simp
  right_inv γ := map_codRestrict γ _
  continuous_toFun := continuous_induced_rng.2 <|
    (ContinuousMap.continuous_postcomp ⟨Subtype.val, continuous_subtypeVal⟩).comp
      continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 <|
    (ContinuousMap.isInducing_postcomp ⟨Subtype.val, continuous_subtypeVal⟩
      IsInducing.subtypeVal).continuous_iff.2 <| continuous_induced_dom.congr fun γ ↦ by
        ext t
        simp

@[simp]
theorem subtypeHomeomorphOfPathComponentSubset_apply {S : Set X} {a b : S}
    (hS : pathComponent (a : X) ⊆ S) (γ : Path a b) (t : I) :
    subtypeHomeomorphOfPathComponentSubset hS γ t = γ t :=
  (rfl)

@[simp]
theorem coe_subtypeHomeomorphOfPathComponentSubset_symm_apply {S : Set X} {a b : S}
    (hS : pathComponent (a : X) ⊆ S) (γ : Path (a : X) (b : X)) (t : I) :
    ((subtypeHomeomorphOfPathComponentSubset hS).symm γ t : X) = γ t :=
  codRestrict_coe γ _ t

/-- Corestricting a path to a subspace containing its path component and then mapping it back along
the inclusion gives the original path. -/
@[simp]
theorem map_subtypeVal_subtypeHomeomorphOfPathComponentSubset_symm {S : Set X} {a b : S}
    (hS : pathComponent (a : X) ⊆ S) (γ : Path (a : X) (b : X)) :
    ((subtypeHomeomorphOfPathComponentSubset hS).symm γ).map continuous_subtypeVal = γ :=
  (subtypeHomeomorphOfPathComponentSubset hS).apply_symm_apply γ

end Path

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X]

/-- Corestrict a continuous map `f : C(X, Y)` out of a path-connected space, sending `x₀` to `y₀`,
to `pathComponent y₀`. -/
def codRestrictPathComponent (f : C(X, Y)) {x₀ : X} {y₀ : Y} (hf : f x₀ = y₀) :
    C(X, pathComponent y₀) :=
  f.codRestrict (pathComponent y₀) fun x ↦
    hf ▸ (PathConnectedSpace.joined x₀ x).map f.continuous

/-- The values of `f.codRestrictPathComponent hf` in `Y` are those of `f`. -/
@[simp]
theorem coe_codRestrictPathComponent_apply (f : C(X, Y)) {x₀ : X} {y₀ : Y} (hf : f x₀ = y₀)
    (x : X) : (f.codRestrictPathComponent hf x : Y) = f x :=
  f.coe_codRestrict_apply _ _ x

/-- Composing `f.codRestrictPathComponent hf` with the inclusion of `pathComponent y₀` recovers
`f`. -/
@[simp]
theorem subtypeVal_comp_codRestrictPathComponent (f : C(X, Y)) {x₀ : X} {y₀ : Y}
    (hf : f x₀ = y₀) :
    (subtypeVal (pathComponent y₀)).comp (f.codRestrictPathComponent hf) = f :=
  f.subtypeVal_comp_codRestrict _ _

/-- `f.codRestrictPathComponent hf` sends `x₀` to `TauCeti.pathComponentSelf y₀`. -/
@[simp]
theorem codRestrictPathComponent_apply_self (f : C(X, Y)) {x₀ : X} {y₀ : Y} (hf : f x₀ = y₀) :
    f.codRestrictPathComponent hf x₀ = TauCeti.pathComponentSelf y₀ :=
  Subtype.ext ((f.coe_codRestrictPathComponent_apply hf x₀).trans hf)

end ContinuousMap
