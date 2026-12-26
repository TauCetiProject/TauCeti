/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.Topology.Homotopy.Extension.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Topology.Homotopy.Extension.Segment

/-!
# Finite sets of points have the homotopy extension property

Two disjoint compact subsets of a locally compact Hausdorff space which have the homotopy extension
property have it together (`TauCeti.HasHomotopyExtensionProperty.union_of_disjoint`): two homotopies
which extend the given ones can be slowed down to the constant homotopy away from disjoint
neighbourhoods of the two subsets, and then glued. Points of a manifold have the homotopy extension
property, so finite sets of points of a manifold have it as well
(`Set.Finite.hasHomotopyExtensionProperty_of_chartedSpace`), in every dimension and with no
connectedness or countability assumption.

So a map `θ : X → Y` defined on a manifold can be moved by a homotopy to a map which sends finitely
many given points of `X` to one point `y₀` of `Y`, as soon as their images can be joined to `y₀`
(`Set.Finite.exists_homotopic_forall_eq`). In Morse theory the points are the critical points of a
function, and the resulting map turns the trajectories between them into loops at `y₀`. If `X` is a
closed connected manifold of dimension at least two and `θ` is the identity, such a map is also
obtained by collapsing an embedded arc through the points
(`TauCeti.exists_isClosedEmbedding_hasHomotopyExtensionProperty_range`).

## Main results

* `TauCeti.HasHomotopyExtensionProperty.union_of_disjoint`: the union of two disjoint compact
  subsets with the homotopy extension property has it.
* `TauCeti.hasHomotopyExtensionProperty_singleton_of_chartedSpace`,
  `Set.Finite.hasHomotopyExtensionProperty_of_chartedSpace`: points and finite sets of points of a
  manifold have the homotopy extension property.
* `Set.Finite.exists_homotopic_forall_eq`: a map on a manifold is homotopic to one sending finitely
  many given points to `y₀`, if their images can be joined to `y₀`.
-/

public section

open Set unitInterval

namespace TauCeti

universe u

variable {X : Type u} [TopologicalSpace X] {A B : Set X}

/-- **Disjoint unions of compact cofibrations.** In a locally compact Hausdorff space, the union of
two disjoint compact subsets with the homotopy extension property has the homotopy extension
property. -/
theorem HasHomotopyExtensionProperty.union_of_disjoint [T2Space X] [LocallyCompactSpace X]
    (hA : HasHomotopyExtensionProperty A) (hB : HasHomotopyExtensionProperty B)
    (hAc : IsCompact A) (hBc : IsCompact B) (hAB : Disjoint A B) :
    HasHomotopyExtensionProperty (A ∪ B) := by
  classical
  refine hasHomotopyExtensionProperty_iff.2 fun f H hH ↦ ?_
  obtain ⟨GA, hGA₀, hGA⟩ := hA.exists_extension f
    (H.comp ((ContinuousMap.id I).prodMap (.inclusion subset_union_left))) fun a ↦ hH _
  obtain ⟨GB, hGB₀, hGB⟩ := hB.exists_extension f
    (H.comp ((ContinuousMap.id I).prodMap (.inclusion subset_union_right))) fun b ↦ hH _
  obtain ⟨w, hwA, hwB, -⟩ := exists_continuous_zero_one_of_isCompact hAc hBc.isClosed hAB
  -- The time factors `u` and `v` are `1` on `A` and on `B`, and one of them vanishes at each point.
  let u : C(X, I) := ⟨fun x ↦ projIcc 0 1 zero_le_one (1 - 2 * w x), by fun_prop⟩
  let v : C(X, I) := ⟨fun x ↦ projIcc 0 1 zero_le_one (2 * w x - 1), by fun_prop⟩
  have hu (x : X) (hx : 1 / 2 ≤ w x) : u x = 0 := projIcc_of_le_left zero_le_one (by linarith)
  have hv (x : X) (hx : w x ≤ 1 / 2) : v x = 0 := projIcc_of_le_left zero_le_one (by linarith)
  have huA (a : X) (ha : a ∈ A) : u a = 1 := projIcc_of_right_le zero_le_one (by simp [hwA ha])
  have hvB (b : X) (hb : b ∈ B) : v b = 1 := projIcc_of_right_le zero_le_one (by norm_num [hwB hb])
  refine ⟨⟨fun p ↦ if w p.2 ≤ 1 / 2 then GA (p.1 * u p.2, p.2) else GB (p.1 * v p.2, p.2),
    Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const fun p hp ↦ ?_⟩,
      fun x ↦ ?_, ?_⟩
  · rw [hu _ hp.ge, hv _ hp.le, mul_zero, hGA₀, hGB₀]
  · simp [hGA₀, hGB₀]
  · rintro t ⟨x, hx | hx⟩
    · have hw : w x ≤ 1 / 2 := by norm_num [hwA hx]
      simp only [ContinuousMap.coe_mk, hw, ite_true, huA x hx, mul_one]
      exact hGA t ⟨x, hx⟩
    · have hw : ¬ w x ≤ 1 / 2 := by norm_num [hwB hx]
      simp only [ContinuousMap.coe_mk, hw, ite_false, hvB x hx, mul_one]
      exact hGB t ⟨x, hx⟩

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
  have := ChartedSpace.locallyCompactSpace E X
  induction P, hP using Set.Finite.induction_on with
  | empty => exact hasHomotopyExtensionProperty_empty
  | @insert x P hx hP ih =>
    exact (hasHomotopyExtensionProperty_singleton_of_chartedSpace E x).union_of_disjoint ih
      isCompact_singleton hP.isCompact (disjoint_singleton_left.2 hx)

/-- **Collapsing finitely many points.** Let `X` be a manifold, `P` a finite set of points of `X`,
and `θ : X → Y` a map sending each point of `P` to a point which can be joined to `y₀`. Then `θ` is
homotopic to a map sending every point of `P` to `y₀`. -/
theorem _root_.Set.Finite.exists_homotopic_forall_eq {P : Set X} (hP : P.Finite) {Y : Type*}
    [TopologicalSpace Y] (θ : C(X, Y)) {y₀ : Y} (h : ∀ x ∈ P, Joined (θ x) y₀) :
    ∃ θ' : C(X, Y), θ.Homotopic θ' ∧ ∀ x ∈ P, θ' x = y₀ := by
  have : Finite P := hP
  -- On the discrete space `P`, the chosen paths form a homotopy to the constant map.
  let H : (θ.restrict P).Homotopy (.const P y₀) :=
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
