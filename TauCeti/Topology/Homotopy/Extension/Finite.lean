/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.Topology.Homotopy.Extension.Basic
import TauCeti.Topology.Homotopy.Extension.Union
import TauCeti.Topology.Homotopy.Extension.Segment

/-!
# Finite sets of points have the homotopy extension property

Points of a manifold have the homotopy extension property, and so do disjoint unions of closed
subsets having it (`TauCeti.HasHomotopyExtensionProperty.union_of_disjoint`). So finite
sets of points of a manifold have the homotopy extension property
(`Set.Finite.hasHomotopyExtensionProperty_of_chartedSpace`), in every dimension and with no
connectedness or countability assumption.

So a map `θ : X → Y` defined on a manifold can be moved by a homotopy to a map which sends finitely
many given points `x` of `X` to prescribed points `y x` of `Y`, as soon as each image `θ x` can be
joined to `y x` (`Set.Finite.exists_homotopic_forall_eq`). In Morse theory the points are the
critical points of a function, all sent to one point `y₀`, and the resulting map turns the
trajectories between them into loops at `y₀`. If `X` is a
closed connected manifold of dimension at least two and `θ` is the identity, such a map is also
obtained by collapsing an embedded arc through the points
(`TauCeti.exists_isClosedEmbedding_hasHomotopyExtensionProperty_range`).

## Main results

* `TauCeti.hasHomotopyExtensionProperty_singleton_of_chartedSpace`,
  `Set.Finite.hasHomotopyExtensionProperty_of_chartedSpace`: points and finite sets of points of a
  manifold have the homotopy extension property.
* `Set.Finite.exists_homotopic_forall_eq`: a map on a manifold is homotopic to one sending finitely
  many given points to prescribed points, if their images can be joined to them.
-/

public section

open Set unitInterval

namespace TauCeti

universe u

variable {X : Type u} [TopologicalSpace X]

section ChartedSpace

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [T2Space X]

include E

/-- **A point of a manifold has the homotopy extension property.** -/
theorem hasHomotopyExtensionProperty_singleton_of_chartedSpace (x : X) :
    HasHomotopyExtensionProperty ({x} : Set X) := by
  have := FiniteDimensional.proper_real E
  simpa using (chartAt E x).hasHomotopyExtensionProperty_symm_image_segment
    (x := chartAt E x x) (y := chartAt E x x) (by simp)

/-- **A finite set of points of a manifold has the homotopy extension property.** -/
theorem _root_.Set.Finite.hasHomotopyExtensionProperty_of_chartedSpace {P : Set X}
    (hP : P.Finite) : HasHomotopyExtensionProperty P := by
  induction P, hP using Set.Finite.induction_on with
  | empty => exact hasHomotopyExtensionProperty_empty
  | @insert x P hx _ ih =>
    exact (hasHomotopyExtensionProperty_singleton_of_chartedSpace E x).union_of_disjoint ih
      isClosed_singleton ih.isClosed (disjoint_singleton_left.2 hx)

/-- **Moving finitely many points.** Let `X` be a manifold, `P` a finite set of points of `X`, and
`θ : X → Y` a map such that each `θ x`, for `x ∈ P`, can be joined to a prescribed point `y x`. Then
`θ` is homotopic to a map sending every point `x` of `P` to `y x`. -/
theorem _root_.Set.Finite.exists_homotopic_forall_eq {P : Set X} (hP : P.Finite) {Y : Type*}
    [TopologicalSpace Y] (θ : C(X, Y)) {y : X → Y} (h : ∀ x ∈ P, Joined (θ x) (y x)) :
    ∃ θ' : C(X, Y), θ.Homotopic θ' ∧ ∀ x ∈ P, θ' x = y x := by
  have : Finite P := hP
  -- On the discrete space `P`, the chosen paths form a homotopy to the map `y`.
  let H : (θ.restrict P).Homotopy ⟨fun x : P ↦ y x, continuous_of_discreteTopology⟩ :=
    { toFun := fun p ↦ (h p.2 p.2.property).somePath p.1
      continuous_toFun := continuous_prod_of_discrete_right.2 fun x ↦
        (h x x.property).somePath.continuous
      map_zero_left := fun x ↦ (h x x.property).somePath.source
      map_one_left := fun x ↦ (h x x.property).somePath.target }
  have hP' := hP.hasHomotopyExtensionProperty_of_chartedSpace E
  obtain ⟨θ', G, hG⟩ := hP'.exists_homotopy_of_restrict hP.isClosed θ H
  refine ⟨θ', ⟨G⟩, fun x hx ↦ ?_⟩
  rw [← G.apply_one]
  exact (hG 1 ⟨x, hx⟩).trans (H.apply_one ⟨x, hx⟩)

end ChartedSpace

end TauCeti
