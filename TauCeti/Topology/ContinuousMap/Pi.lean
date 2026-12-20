/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Continuous maps on products

The bundled product `ContinuousMap.piMap f` of a family of continuous maps acts as the product
map `Pi.map` of their underlying functions (`ContinuousMap.coe_piMap`). The projection `Fin.tail`
forgetting the first entry of a tuple is bundled as `ContinuousMap.finTail`. Precomposition with a
cast between equal tuple lengths preserves a continuous map up to heterogeneous equality.
-/

public section

namespace ContinuousMap

/-- The bundled product `piMap f` of a family of continuous maps is the product map of their
underlying functions. -/
@[simp]
theorem coe_piMap {I : Type*} {X Y : I → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, TopologicalSpace (Y i)] (f : ∀ i, C(X i, Y i)) : ⇑(piMap f) = Pi.map fun i ↦ f i :=
  rfl

/-- The projection `Fin.tail` forgetting the first entry of a tuple, as a continuous map. -/
@[expose] def finTail {n : ℕ} (A : Fin (n + 1) → Type*) [∀ i, TopologicalSpace (A i)] :
    C((i : Fin (n + 1)) → A i, (i : Fin n) → A i.succ) where
  toFun := Fin.tail
  continuous_toFun := continuous_id.finTail

@[simp]
theorem finTail_apply {n : ℕ} (A : Fin (n + 1) → Type*) [∀ i, TopologicalSpace (A i)]
    (w : (i : Fin (n + 1)) → A i) : finTail A w = Fin.tail w :=
  (rfl)

/-- Precomposing with the cast between equal tuple lengths preserves the continuous map
up to heterogeneous equality. -/
theorem comp_precomp_fin_cast_heq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {i j : ℕ} (f : C(Fin j → X, Y)) (e : i = j) :
    HEq (f.comp (precomp (X := fun _ ↦ X) (Fin.cast e.symm))) f := by
  subst e
  -- Casting along reflexivity acts as the identity on tuples.
  rfl

end ContinuousMap
