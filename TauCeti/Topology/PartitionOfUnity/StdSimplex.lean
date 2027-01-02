/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.PartitionOfUnity
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Partitions of unity as families of points of a standard simplex

A partition of unity `ρ` on a space `X` indexed by `A` assigns to each `x : X` the point
`ρ.toStdSimplex x` of the standard simplex on `A` with barycentric coordinates `ρ a x`. What is
used of a partition of unity subordinate to a family `V` of subsets is recorded by the predicate
`TauCeti.IsSubordinateWeights`: the coordinates are continuous, and near each point `x` only
finitely many of them, all with `x ∈ V a`, are nonzero. This predicate makes sense for any map
into the standard simplex. Unlike a map into the metric or weak topology of the simplex on an
infinite set `A`, it keeps the subordination to `V`, and it is stable under pullback
(`TauCeti.IsSubordinateWeights.comp`).

## Main declarations

* `TauCeti.IsSubordinateWeights`: locally finite families of weights subordinate to a family of
  subsets.
* `PartitionOfUnity.toStdSimplex`: the weights of a partition of unity.
* `PartitionOfUnity.IsSubordinate.isSubordinateWeights_toStdSimplex`: the weights of a subordinate
  partition of unity are subordinate.
-/

public section

open Convexity Topology

namespace TauCeti

/-- A family `ρ` of points of the standard simplex on `A`, indexed by a space `X`, is
*subordinate* to the family `V` of subsets of `X` if its barycentric coordinates are continuous
and every point `x` has a neighbourhood on which all but finitely many coordinates vanish, the
remaining ones having an index `a` with `x ∈ V a`. -/
structure IsSubordinateWeights {A X : Type*} [TopologicalSpace X] (ρ : X → StdSimplex ℝ A)
    (V : A → Set X) : Prop where
  /-- Each barycentric coordinate is continuous. -/
  continuous_weights : ∀ a, Continuous fun x ↦ (ρ x).weights a
  /-- Near `x` only finitely many coordinates are nonzero, all with an index `a` such that
  `x ∈ V a`. -/
  exists_finset : ∀ x, ∃ K : Finset A, (∀ a ∈ K, x ∈ V a) ∧ ∀ᶠ y in 𝓝 x, (ρ y).weights.support ⊆ K

/-- Subordinate families of weights pull back along continuous maps. -/
theorem IsSubordinateWeights.comp {A X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ρ : X → StdSimplex ℝ A} {V : A → Set X} (hρ : IsSubordinateWeights ρ V) {f : Y → X}
    (hf : Continuous f) : IsSubordinateWeights (ρ ∘ f) fun a ↦ f ⁻¹' V a where
  continuous_weights a := (hρ.continuous_weights a).comp hf
  exists_finset y :=
    let ⟨K, hK, h⟩ := hρ.exists_finset (f y)
    ⟨K, hK, hf.continuousAt.eventually h⟩

/-- The sets to which a family of weights is subordinate cover the space, since the weights at each
point have sum `1`. -/
theorem IsSubordinateWeights.exists_mem {A X : Type*} [TopologicalSpace X] {ρ : X → StdSimplex ℝ A}
    {V : A → Set X} (hρ : IsSubordinateWeights ρ V) (x : X) : ∃ a, x ∈ V a :=
  let ⟨_, hK, h⟩ := hρ.exists_finset x
  let ⟨a, ha⟩ := (ρ x).support_weights_nonempty
  ⟨a, hK a (h.self_of_nhds ha)⟩

end TauCeti

namespace PartitionOfUnity

variable {A X : Type*} [TopologicalSpace X]

/-- The point of the standard simplex on `A` whose barycentric coordinates are the values at `x`
of a partition of unity indexed by `A`. -/
noncomputable def toStdSimplex (ρ : PartitionOfUnity A X) (x : X) : StdSimplex ℝ A where
  weights := Finsupp.onFinset (ρ.finsupport x) (fun a ↦ ρ a x) fun _ h ↦ (ρ.mem_finsupport x).2 h
  nonneg a := ρ.nonneg a x
  total := by
    rw [Finsupp.onFinset_sum _ fun _ ↦ rfl]
    exact ρ.sum_finsupport (Set.mem_univ x)

@[simp]
theorem weights_toStdSimplex_apply (ρ : PartitionOfUnity A X) (x : X) (a : A) :
    (ρ.toStdSimplex x).weights a = ρ a x :=
  (rfl)

@[simp]
theorem support_weights_toStdSimplex (ρ : PartitionOfUnity A X) (x : X) :
    (ρ.toStdSimplex x).weights.support = ρ.finsupport x := by
  ext a
  simp

/-- The weights of a partition of unity subordinate to `V` are subordinate to `V`. -/
theorem IsSubordinate.isSubordinateWeights_toStdSimplex {ρ : PartitionOfUnity A X}
    {V : A → Set X} (hρ : ρ.IsSubordinate V) : TauCeti.IsSubordinateWeights ρ.toStdSimplex V where
  continuous_weights a := (ρ a).continuous
  exists_finset x := ⟨ρ.fintsupport x, fun a ha ↦ hρ a ((ρ.mem_fintsupport_iff x a).1 ha), by
    simpa only [support_weights_toStdSimplex] using ρ.eventually_finsupport_subset x⟩

end PartitionOfUnity
