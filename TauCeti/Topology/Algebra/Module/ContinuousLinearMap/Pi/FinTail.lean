/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Dropping the first entry of a tuple as a continuous linear map

Mathlib's `Fin.tail` drops the first entry of a tuple `z : ∀ i : Fin (k + 1), φ i`. When every
`φ i` is a topological `R`-module, it is the continuous linear map
`ContinuousLinearMap.finTail R φ : (∀ i, φ i) →L[R] ∀ i : Fin k, φ i.succ`. The bundled form is
what derivatives of maps `z ↦ ψ (Fin.tail z)` are expressed with.

## Main definitions

* `ContinuousLinearMap.finTail`: `Fin.tail` as a continuous linear map.
-/

public section

namespace ContinuousLinearMap

variable (R : Type*) [Semiring R] {k : ℕ} (φ : Fin (k + 1) → Type*)
  [∀ i, TopologicalSpace (φ i)] [∀ i, AddCommMonoid (φ i)] [∀ i, Module R (φ i)]

/-- `Fin.tail` as a continuous linear map `(∀ i, φ i) →L[R] ∀ i : Fin k, φ i.succ`. -/
def finTail : (∀ i, φ i) →L[R] ∀ i : Fin k, φ i.succ :=
  pi fun i ↦ proj i.succ

variable {R φ}

/-- `ContinuousLinearMap.finTail` drops the first entry of a tuple. -/
@[simp]
theorem finTail_apply (z : ∀ i, φ i) : finTail R φ z = Fin.tail z :=
  (rfl)

end ContinuousLinearMap
