/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.Matrix

/-!
# The contragredient of a continuous matrix representation

For a continuous matrix representation `ρ : Γ →ₜ* Matrix ι ι R` of a topological division monoid
`Γ` (for instance a topological group) with continuous inversion, the contragredient
`γ ↦ ρ(γ⁻¹)ᵀ` is again a continuous matrix representation. It is the matrix form of the dual
representation on `(R^ι)^*` with respect to the dual basis.

## Main definitions

* `ContinuousMonoidHom.contragredient`: the contragredient `γ ↦ ρ(γ⁻¹)ᵀ` of `ρ`.
-/

public section

open scoped Matrix

namespace ContinuousMonoidHom

variable {R : Type*} [CommSemiring R] [TopologicalSpace R] {Γ : Type*} [DivisionMonoid Γ]
  [TopologicalSpace Γ] [ContinuousInv Γ] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The contragredient** `γ ↦ ρ(γ⁻¹)ᵀ` of a continuous matrix representation
`ρ : Γ →ₜ* Matrix ι ι R`. -/
def contragredient (ρ : Γ →ₜ* Matrix ι ι R) : Γ →ₜ* Matrix ι ι R where
  toFun γ := (ρ γ⁻¹)ᵀ
  map_one' := by simp
  map_mul' γ δ := by simp [Matrix.transpose_mul]
  continuous_toFun := (ρ.continuous.comp continuous_inv).matrix_transpose

@[simp]
theorem contragredient_apply (ρ : Γ →ₜ* Matrix ι ι R) (γ : Γ) :
    ρ.contragredient γ = (ρ γ⁻¹)ᵀ :=
  (rfl)

end ContinuousMonoidHom
