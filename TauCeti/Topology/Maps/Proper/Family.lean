/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Base change for proper families of subsets

A family of subsets `S y` of a space `B`, indexed by `y ∈ Y`, has the total space
`{(y, b) | b ∈ S y}` over `Y`. If the projection from the total space to `Y` is proper, then so is
the projection for the reindexed family `z ↦ S (g z)`, for every continuous `g : Z → Y`. This is
the stability of proper maps under base change (`IsProperMap.pullback_snd`), for the model of the
fibre product inside `Z × B`.
-/

public section

variable {Y Z B : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace B]

/-- **Base change for proper families of subsets.** If the projection `(y, b) ↦ y` from the pairs
with `b ∈ S y` is proper and `g` is continuous, then the projection `(z, b) ↦ z` from the pairs with
`b ∈ S (g z)` is proper. -/
theorem IsProperMap.fst_mem_comp {S : Y → Set B}
    (hS : IsProperMap fun p : {p : Y × B // p.2 ∈ S p.1} ↦ p.val.1) {g : Z → Y}
    (hg : Continuous g) :
    IsProperMap fun p : {p : Z × B // p.2 ∈ S (g p.1)} ↦ p.val.1 := by
  let e : {p : Z × B // p.2 ∈ S (g p.1)} ≃ₜ
      Function.Pullback (fun p : {p : Y × B // p.2 ∈ S p.1} ↦ p.val.1) g :=
    { toFun := fun p ↦ ⟨(⟨(g p.val.1, p.val.2), p.property⟩, p.val.1), rfl⟩
      invFun := fun q ↦ ⟨(q.val.2, q.val.1.val.2),
        (congrArg (q.val.1.val.2 ∈ S ·) q.property).mp q.val.1.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ Subtype.ext (Prod.ext (Subtype.ext (Prod.ext q.property.symm rfl)) rfl)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (hS.pullback_snd hg).comp e.isProperMap
