/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.KrullDimension
public import TauCeti.Topology.Closure

/-!
# Closed points of Jacobson spaces

For a continuous map from a Jacobson space, every point with locally closed singleton in its
image, in particular every closed point, has a closed lift. Indeed, its nonempty locally closed
fiber contains a closed point by `nonempty_inter_closedPoints`. This is the topological input for
closed-point lifting along morphisms locally of finite type into Jacobson schemes.

A locally closed subset of a Jacobson space with only finitely many closed points is finite, since
it lies in the closure of its closed points. For a scheme locally of finite type over a field,
this reduces the finiteness of a closed subset, such as a fibre of a morphism, to counting its
closed points. In particular, a finite locally closed subset is closed
(`IsLocallyClosed.isClosed_of_finite`).

Since the closed points of a Jacobson space are dense, the image of the closed points under a
continuous map has the same closure as the whole image: `Continuous.closure_image_closedPoints`,
the case of `Continuous.closure_image_of_dense` for the dense set of closed points.

A locally closed subset of a Jacobson space lies in an open set as soon as its closed points do
(`IsLocallyClosed.subset_iff_inter_closedPoints_subset`). This is how pointwise properties of
sheaves that hold on open sets, such as the vanishing of a germ, propagate from the closed points.
In particular, the closed points in each open of a Jacobson space determine inclusion and equality
of opens.

A dense set of closed points in a space of positive Krull dimension is infinite
(`Dense.infinite_of_subset_closedPoints`), since a finite set of closed points is closed and
discrete. This is how the density of the rational points of a scheme shows that there are infinitely
many of them.

A space is Jacobson as soon as each of its points lies in a closed subspace which is Jacobson
(`JacobsonSpace.of_forall_exists_isClosed`). In particular a space is Jacobson if its connected
components are (`jacobsonSpace_iff_forall_connectedComponent`). The components need not be open, so
this is not a case of locality for open covers.
-/

public section

namespace Continuous

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [JacobsonSpace X]
  {f : X → Y}

/-- Every point with locally closed singleton, in particular every closed point, in the image of a
continuous map from a Jacobson space has a closed lift. -/
theorem exists_isClosed_singleton_of_mem_range (hf : Continuous f) {y : Y}
    (hy : IsLocallyClosed {y}) (hyf : y ∈ Set.range f) :
    ∃ x : X, IsClosed {x} ∧ f x = y := by
  obtain ⟨x, hx⟩ := hyf
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints (Z := f ⁻¹' {y}) ⟨x, hx⟩ (hy.preimage hf)
  exact ⟨z, hzc, hz⟩

/-- The image of the closed points of a Jacobson space under a continuous map is dense in the
closure of the whole image. -/
theorem closure_image_closedPoints (hf : Continuous f) :
    closure (f '' closedPoints X) = closure (Set.range f) :=
  hf.closure_image_of_dense (dense_iff_closure_eq.mpr closure_closedPoints)

end Continuous

/-- A finite set of closed points is closed. -/
theorem Set.Finite.isClosed_of_subset_closedPoints {X : Type*} [TopologicalSpace X] {S : Set X}
    (h : S.Finite) (hS : S ⊆ closedPoints X) : IsClosed S := by
  rw [← S.biUnion_of_singleton]
  exact h.isClosed_biUnion fun _ hx ↦ hS hx

/-- **A dense set of closed points in a space of positive Krull dimension is infinite.** -/
theorem Dense.infinite_of_subset_closedPoints {X : Type*} [TopologicalSpace X] {S : Set X}
    (hd : Dense S) (hS : S ⊆ closedPoints X) (hdim : 0 < topologicalKrullDim X) : S.Infinite := by
  intro hfin
  -- A finite set of closed points is closed and discrete, and `S` is dense, so `X` is discrete.
  have huniv : S = Set.univ :=
    (hfin.isClosed_of_subset_closedPoints hS).closure_eq.symm.trans hd.closure_eq
  have hdisc := hfin.isDiscrete_of_subset_closedPoints hS
  rw [huniv, isDiscrete_univ_iff] at hdisc
  exact hdim.not_ge (topologicalKrullDim_zero_of_discreteTopology X)

/-- **A locally closed subset of a Jacobson space with finitely many closed points is finite**: it
lies in the closure of its closed points, and a finite set of closed points is closed. -/
theorem IsLocallyClosed.finite_of_finite_inter_closedPoints {X : Type*} [TopologicalSpace X]
    [JacobsonSpace X] {Z : Set X} (hZ : IsLocallyClosed Z) (h : (Z ∩ closedPoints X).Finite) :
    Z.Finite := by
  refine h.subset (subset_closure.trans ?_)
  rw [← JacobsonSpace.closure_inter_closedPoints_eq_closure hZ,
    (h.isClosed_of_subset_closedPoints Set.inter_subset_right).closure_eq]

/-- **A finite locally closed subset of a Jacobson space is closed.** -/
theorem IsLocallyClosed.isClosed_of_finite {X : Type*} [TopologicalSpace X] [JacobsonSpace X]
    {Z : Set X} (hZ : IsLocallyClosed Z) (h : Z.Finite) : IsClosed Z := by
  refine isClosed_of_closure_subset ?_
  rw [← JacobsonSpace.closure_inter_closedPoints_eq_closure hZ,
    ((h.inter_of_left _).isClosed_of_subset_closedPoints Set.inter_subset_right).closure_eq]
  exact Set.inter_subset_left

/-- **A locally closed subset of a Jacobson space lies in an open set if its closed points do.** -/
theorem IsLocallyClosed.subset_iff_inter_closedPoints_subset {X : Type*} [TopologicalSpace X]
    [JacobsonSpace X] {Z V : Set X} (hZ : IsLocallyClosed Z) (hV : IsOpen V) :
    Z ⊆ V ↔ Z ∩ closedPoints X ⊆ V := by
  refine ⟨fun h ↦ Set.inter_subset_left.trans h, fun h x hx ↦ ?_⟩
  by_contra hxV
  obtain ⟨y, ⟨hyZ, hyV⟩, hyc⟩ := nonempty_inter_closedPoints (Z := Z ∩ Vᶜ) ⟨x, hx, hxV⟩
    (hZ.inter hV.isClosed_compl.isLocallyClosed)
  exact hyV (h ⟨hyZ, hyc⟩)

/-- An open in a Jacobson space lies in another open if all its closed points do. -/
theorem TopologicalSpace.Opens.le_of_forall_closedPoints {X : Type*} [TopologicalSpace X]
    [JacobsonSpace X] {U V : TopologicalSpace.Opens X}
    (h : ∀ x : X, IsClosed {x} → x ∈ U → x ∈ V) : U ≤ V :=
  (U.isOpen.isLocallyClosed.subset_iff_inter_closedPoints_subset V.isOpen).mpr
    fun x hx ↦ h x (mem_closedPoints_iff.mp hx.2) hx.1

/-- Opens in a Jacobson space are determined by the closed points they contain. -/
theorem TopologicalSpace.Opens.ext_of_forall_closedPoints {X : Type*} [TopologicalSpace X]
    [JacobsonSpace X] {U V : TopologicalSpace.Opens X}
    (h : ∀ x : X, IsClosed {x} → (x ∈ U ↔ x ∈ V)) : U = V :=
  le_antisymm
    (le_of_forall_closedPoints fun x hx ↦ (h x hx).mp)
    (le_of_forall_closedPoints fun x hx ↦ (h x hx).mpr)

/-- **A space covered by closed Jacobson subspaces is Jacobson.** The closed subspaces may be
infinite in number and need not be open. -/
theorem JacobsonSpace.of_forall_exists_isClosed {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∃ C : Set X, IsClosed C ∧ x ∈ C ∧ JacobsonSpace C) : JacobsonSpace X := by
  refine jacobsonSpace_iff_locallyClosed.mpr fun Z ⟨x, hx⟩ hZ ↦ ?_
  obtain ⟨C, hC, hxC, _⟩ := h x
  -- a closed point of `C` in the trace of `Z` is closed in the whole space
  obtain ⟨y, hyZ, hy⟩ := nonempty_inter_closedPoints (Z := ((↑) : C → X) ⁻¹' Z) ⟨⟨x, hxC⟩, hx⟩
    (hZ.preimage continuous_subtypeVal)
  refine ⟨y, hyZ, mem_closedPoints_iff.mpr ?_⟩
  simpa using hC.isClosedEmbedding_subtypeVal.isClosedMap _ (mem_closedPoints_iff.mp hy)

/-- **A space is Jacobson if and only if all its connected components are.** -/
theorem jacobsonSpace_iff_forall_connectedComponent {X : Type*} [TopologicalSpace X] :
    JacobsonSpace X ↔ ∀ x : X, JacobsonSpace (connectedComponent x) :=
  ⟨fun _ _ ↦ .of_isClosedEmbedding isClosed_connectedComponent.isClosedEmbedding_subtypeVal,
    fun h ↦ .of_forall_exists_isClosed fun x ↦
      ⟨_, isClosed_connectedComponent, mem_connectedComponent, h x⟩⟩
