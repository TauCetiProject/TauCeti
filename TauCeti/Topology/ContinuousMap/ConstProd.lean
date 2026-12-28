/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Pairing a constant with a continuous map

For topological modules `P` and `E` over `R`, the map `(a, h) ↦ (t ↦ (a, h t))` is a continuous
linear map `ContinuousMap.constProdCLM R : P × C(K, E) →L[R] C(K, P × E)` for the compact-open
topology. Composition with it turns an operator on continuous maps into `P × E` into one on
continuous maps into `E` depending on a parameter in `P`.
-/

public section

namespace ContinuousMap

variable (R : Type*) {K E P : Type*} [Semiring R] [TopologicalSpace K]
  [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] [Module R E] [ContinuousConstSMul R E]
  [TopologicalSpace P] [AddCommMonoid P] [ContinuousAdd P] [Module R P] [ContinuousConstSMul R P]

/-- Pairing a constant with a continuous map, `(a, h) ↦ (t ↦ (a, h t))`, as a continuous linear
map. -/
def constProdCLM : P × C(K, E) →L[R] C(K, P × E) where
  toFun q := (const K q.1).prodMk q.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_prodMk_const

variable {R}

/-- `ContinuousMap.constProdCLM` sends `(a, h)` to `t ↦ (a, h t)`. -/
@[simp]
theorem constProdCLM_apply (q : P × C(K, E)) (t : K) : constProdCLM R q t = (q.1, q.2 t) :=
  (rfl)

end ContinuousMap
