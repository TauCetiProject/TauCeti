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

Disjoint unions of closed subsets with the homotopy extension property have it
(`TauCeti.HasHomotopyExtensionProperty.union_of_disjoint`). So in a `T₁` space a finite set of
points has the homotopy extension property as soon as each of its points does
(`Set.Finite.hasHomotopyExtensionProperty`). A map `θ : X → Y` can then be moved by a homotopy which
runs, at finitely many such points `x`, through prescribed paths starting at `θ x`
(`Set.Finite.exists_homotopy_forall_eq`). In particular, if the points can be joined to `x₀`, which
also has the homotopy extension property, then the identity of `X` is homotopic, relative to `x₀`,
to a map which sends all of them to `x₀`
(`Set.Finite.exists_homotopicRel_id_apply_eq_of_hasHomotopyExtensionProperty`).

Points of a manifold have the homotopy extension property. So finite sets of points of a manifold
have it (`Set.Finite.hasHomotopyExtensionProperty_of_chartedSpace`), in every dimension and with no
connectedness or countability assumption, and a map `θ : X → Y` defined on a manifold is homotopic
to a map which sends finitely many given points `x` of `X` to prescribed points `y x` of `Y`, as
soon as each image `θ x` can be joined to `y x` (`Set.Finite.exists_homotopic_forall_eq`). In Morse
theory the points are the critical points of a function, all sent to one point `y₀`, and the
resulting map turns the trajectories between them into loops at `y₀`. If `X` is a closed connected
manifold of dimension at least two and `θ` is the identity, such a map is also obtained by
collapsing an embedded arc through the points
(`TauCeti.exists_isClosedEmbedding_hasHomotopyExtensionProperty_range`).

## Main results

* `Set.Finite.hasHomotopyExtensionProperty`: a finite set of points with the homotopy extension
  property has it.
* `Set.Finite.exists_homotopy_forall_eq`: a homotopy of a given map with prescribed tracks at
  finitely many points with the homotopy extension property.
* `Set.Finite.exists_homotopicRel_id_apply_eq_of_hasHomotopyExtensionProperty`: a self-map homotopic
  to the identity relative to `x₀` which sends finitely many points joined to `x₀` to `x₀`, if they
  and `x₀` have the homotopy extension property.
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

section Finite

variable [T1Space X] {P : Set X}

/-- **A finite set of points with the homotopy extension property has the homotopy extension
property.** -/
theorem _root_.Set.Finite.hasHomotopyExtensionProperty (hP : P.Finite)
    (h : ∀ x ∈ P, HasHomotopyExtensionProperty ({x} : Set X)) :
    HasHomotopyExtensionProperty P := by
  induction P, hP using Set.Finite.induction_on with
  | empty => exact hasHomotopyExtensionProperty_empty
  | @insert x P hx hP ih =>
    exact (h x (mem_insert x P)).union_of_disjoint (ih fun y hy ↦ h y (mem_insert_of_mem x hy))
      isClosed_singleton hP.isClosed (disjoint_singleton_left.2 hx)

/-- **Moving finitely many points along prescribed paths.** Let `P` be a finite set of points of `X`
with the homotopy extension property, `θ : X → Y` a map, and `γ x`, for `x ∈ P`, a path starting at
`θ x`. Then some homotopy starting at `θ` runs through `γ x` at every point `x` of `P`. -/
theorem _root_.Set.Finite.exists_homotopy_forall_eq (hP : P.Finite)
    (h : ∀ x ∈ P, HasHomotopyExtensionProperty ({x} : Set X)) {Y : Type*} [TopologicalSpace Y]
    (θ : C(X, Y)) {y : P → Y} (γ : ∀ x : P, Path (θ x) (y x)) :
    ∃ (θ' : C(X, Y)) (G : θ.Homotopy θ'), ∀ (t : I) (x : P), G (t, (x : X)) = γ x t := by
  have : Finite P := hP
  -- On the discrete space `P`, the paths form a homotopy to the map `y`.
  let H : (θ.restrict P).Homotopy ⟨y, continuous_of_discreteTopology⟩ :=
    { toFun := fun p ↦ γ p.2 p.1
      continuous_toFun := continuous_prod_of_discrete_right.2 fun x ↦ (γ x).continuous
      map_zero_left := fun x ↦ (γ x).source
      map_one_left := fun x ↦ (γ x).target }
  exact (hP.hasHomotopyExtensionProperty h).exists_homotopy_of_restrict hP.isClosed θ H

/-- **Collapsing finitely many points to a base point.** Let `P` be a finite set of points of `X`
which are joined to `x₀`, such that `x₀` and the points of `P` have the homotopy extension property.
Then some self-map `θ` of `X`, homotopic to the identity relative to `x₀`, sends every point of `P`
to `x₀`. -/
theorem _root_.Set.Finite.exists_homotopicRel_id_apply_eq_of_hasHomotopyExtensionProperty
    (hP : P.Finite) {x₀ : X}
    (hx : ∀ x ∈ insert x₀ P, HasHomotopyExtensionProperty ({x} : Set X))
    (h : ∀ x ∈ P, Joined x x₀) :
    ∃ θ : C(X, X), θ.HomotopicRel (ContinuousMap.id X) {x₀} ∧ ∀ x ∈ P, θ x = x₀ := by
  classical
  -- Move `x₀` along the constant path, and the other points along paths to `x₀`.
  let γ (x : ↥(insert x₀ P)) : Path (ContinuousMap.id X x) x₀ :=
    if hx : (x : X) = x₀ then (Path.refl x₀).cast hx rfl
    else (h x (x.property.resolve_left hx)).somePath
  obtain ⟨θ, G, hG⟩ := (hP.insert x₀).exists_homotopy_forall_eq hx (ContinuousMap.id X) γ
  refine ⟨θ, .symm ⟨{ G with prop' := ?_ }⟩, fun x hx ↦ ?_⟩
  · intro t x (hx : x = x₀)
    rw [hx]
    have hγ : γ ⟨x₀, mem_insert x₀ P⟩ = Path.refl x₀ := by simp [γ]
    exact (hG t ⟨x₀, mem_insert x₀ P⟩).trans (congrArg (· t) hγ)
  · rw [← G.apply_one, hG 1 ⟨x, mem_insert_of_mem x₀ hx⟩, Path.target]

end Finite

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
    (hP : P.Finite) : HasHomotopyExtensionProperty P :=
  hP.hasHomotopyExtensionProperty fun x _ ↦
    hasHomotopyExtensionProperty_singleton_of_chartedSpace E x

/-- **Moving finitely many points.** Let `X` be a manifold, `P` a finite set of points of `X`, and
`θ : X → Y` a map such that each `θ x`, for `x ∈ P`, can be joined to a prescribed point `y x`. Then
`θ` is homotopic to a map sending every point `x` of `P` to `y x`. -/
theorem _root_.Set.Finite.exists_homotopic_forall_eq {P : Set X} (hP : P.Finite) {Y : Type*}
    [TopologicalSpace Y] (θ : C(X, Y)) {y : X → Y} (h : ∀ x ∈ P, Joined (θ x) (y x)) :
    ∃ θ' : C(X, Y), θ.Homotopic θ' ∧ ∀ x ∈ P, θ' x = y x := by
  obtain ⟨θ', G, hG⟩ := hP.exists_homotopy_forall_eq
    (fun x _ ↦ hasHomotopyExtensionProperty_singleton_of_chartedSpace E x) θ
    fun x : P ↦ (h x x.property).somePath
  refine ⟨θ', ⟨G⟩, fun x hx ↦ ?_⟩
  rw [← G.apply_one, hG 1 ⟨x, hx⟩, Path.target]

end ChartedSpace

end TauCeti
