/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Basic facts about continuous maps

For a nontrivial space `Y`, the space `C(X, Y)` of continuous maps is a subsingleton exactly when
`X` is empty (`TauCeti.subsingleton_continuousMap_iff_isEmpty`). In particular, for a nontrivial
topological ring `R`, the ring `C(X, R)` is the zero ring exactly when `X` is empty.

The iterates `φ^[n]` of a continuous self-map `φ`, as continuous maps, compose by adding the
numbers of iterations (`ContinuousMap.mk_iterate_comp_mk_iterate`).

The inclusion `s → t` of subsets, as a continuous map, takes only `a` to `a`
(`ContinuousMap.preimage_inclusion_singleton`): this is the hypothesis under which it induces a map
of local homology at a point.

If a continuous map `e : W → X` carries `T` onto `S`, then a continuous map on `X` is constant on
`S` exactly when its precomposition with `e` is constant on `T`
(`ContinuousMap.eqOn_const_iff_comp`). This transports boundary conditions on maps, for instance
when comparing homotopy classes relative to corresponding subspaces along a homeomorphism.
-/

public section

namespace TauCeti

/-- For a nontrivial space `Y`, the continuous maps `X → Y` form a subsingleton exactly when `X` is
empty. -/
@[simp]
theorem subsingleton_continuousMap_iff_isEmpty {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Nontrivial Y] : Subsingleton C(X, Y) ↔ IsEmpty X :=
  ⟨fun _ ↦ not_nonempty_iff.1 fun _ ↦ not_nontrivial C(X, Y) inferInstance,
    fun _ ↦ inferInstance⟩

end TauCeti

namespace ContinuousMap

/-- The composite of the iterates `φ^[m]` and `φ^[n]` of a continuous self-map `φ`, as continuous
maps, is the iterate `φ^[m + n]`. -/
theorem mk_iterate_comp_mk_iterate {X : Type*} [TopologicalSpace X] (φ : C(X, X)) (m n : ℕ) :
    (⟨φ^[m], φ.continuous.iterate m⟩ : C(X, X)).comp ⟨φ^[n], φ.continuous.iterate n⟩ =
      ⟨φ^[m + n], φ.continuous.iterate (m + n)⟩ :=
  ext fun z ↦ (Function.iterate_add_apply φ m n z).symm

/-- The inclusion `s → t` of subsets, as a continuous map, takes only `a` to `a`. -/
theorem preimage_inclusion_singleton {X : Type*} [TopologicalSpace X] {s t : Set X} (h : s ⊆ t)
    (a : s) : inclusion h ⁻¹' {Set.inclusion h a} = {a} :=
  Set.ext fun _ ↦ (Set.inclusion_injective h).eq_iff

/-- If a continuous map `e` carries `T` onto `S`, then a map is constant on `S` exactly when its
precomposition with `e` is constant on `T`, with the same value. -/
theorem eqOn_const_iff_comp {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Y] {S : Set X} {T : Set W} (e : C(W, X)) (hTS : e '' T = S) (f : C(X, Y))
    (y : Y) : Set.EqOn f (fun _ ↦ y) S ↔ Set.EqOn (f.comp e) (fun _ ↦ y) T := by
  rw [← hTS, ← Set.eqOn_comp_right_iff]
  simp only [coe_comp, Function.comp_def]

end ContinuousMap
