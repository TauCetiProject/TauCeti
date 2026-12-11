/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix

/-!
# Dense families of vectors under invertible matrices

If `g : E → A` has dense range in a topological semiring `A`, then the coordinate vectors `g ∘ γ`,
`γ : ι → E`, are dense in `ι → A`, and so are their images `P *ᵥ (g ∘ γ)` under any invertible
matrix `P`, since `v ↦ P *ᵥ v` is a continuous surjection.

## Main results

* `DenseRange.mulVec_comp`: `γ ↦ P *ᵥ (g ∘ γ)` has dense range for `P : GL ι A`.
-/

public section

open Matrix

/-- Applying an invertible matrix to a dense family of coordinate vectors keeps it dense. -/
theorem DenseRange.mulVec_comp {E A ι : Type*} [Fintype ι] [DecidableEq ι] [Semiring A]
    [TopologicalSpace A] [IsTopologicalSemiring A] {g : E → A} (hg : DenseRange g) (P : GL ι A) :
    DenseRange fun γ : ι → E ↦ (P : Matrix ι ι A) *ᵥ (g ∘ γ) := by
  have hsurj : Function.Surjective fun v : ι → A ↦ (P : Matrix ι ι A) *ᵥ v :=
    fun v ↦ ⟨(↑P⁻¹ : Matrix ι ι A) *ᵥ v, by simp [mulVec_mulVec]⟩
  exact hsurj.denseRange.comp (DenseRange.piMap fun _ ↦ hg) (by fun_prop)
