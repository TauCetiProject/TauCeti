/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.LinearAlgebra.Dual.Codimension

/-!
# Rank one continuous linear maps

A continuous linear map `A` which vanishes on the kernel of a continuous functional `ζ` has the form
`w ↦ ζ w • y` for some vector `y`, that is, `A = ζ.smulRight y`
(`ContinuousLinearMap.exists_eq_smulRight`). This is the case of one functional of
`Module.Dual.exists_eq_sum_smulRight_of_iInf_ker_le_ker`, for continuous maps.

For a linear map `R` on the space of continuous linear maps, it follows that two maps `A`, `A'` with
`R A = R A'` which agree on the kernel of `ζ` differ by `ζ.smulRight y` for some `y` with
`R (ζ.smulRight y) = 0` (`ContinuousLinearMap.exists_sub_eq_smulRight_of_map_eq`). For a first-order
differential operator `R`, the map `y ↦ R (ζ.smulRight y)` is its symbol at `ζ`.

Scalars move out of the vector of a rank one map, `c.smulRight (a • f) = a • c.smulRight f`
(`ContinuousLinearMap.smulRight_smul`).
-/

public section

namespace ContinuousLinearMap

section SMul

variable {R S T M M₂ : Type*} [Semiring R] [Semiring S] [Semiring T] [Module R S]
  [TopologicalSpace S] [TopologicalSpace M] [AddCommMonoid M] [Module R M]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [ContinuousAdd M₂] [Module R M₂] [Module S M₂]
  [Module T M₂] [IsScalarTower R S M₂] [ContinuousSMul S M₂] [ContinuousConstSMul T M₂]
  [SMulCommClass R T M₂] [SMulCommClass S T M₂]

/-- A scalar can be taken out of the vector of a rank one map. This is the linearity of
`ContinuousLinearMap.smulRightₗ`, stated for `ContinuousLinearMap.smulRight`. -/
theorem smulRight_smul (c : M →L[R] S) (a : T) (f : M₂) :
    c.smulRight (a • f) = a • c.smulRight f :=
  map_smul (c.smulRightₗ (T := T)) a f

end SMul

variable {𝕜 V F : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
  [TopologicalSpace V] [AddCommGroup V] [Module 𝕜 V]
  [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F] [ContinuousSMul 𝕜 F]

/-- A continuous linear map which vanishes on the kernel of a continuous functional `ζ` is
`ζ.smulRight y` for some vector `y`. -/
theorem exists_eq_smulRight {ζ : V →L[𝕜] 𝕜} {A : V →L[𝕜] F}
    (h : ∀ w, ζ w = 0 → A w = 0) : ∃ y, A = ζ.smulRight y := by
  obtain ⟨y, hy⟩ := Module.Dual.exists_eq_sum_smulRight_of_iInf_ker_le_ker (ι := Unit)
    (L := fun _ ↦ (ζ : V →ₗ[𝕜] 𝕜)) (f := (A : V →ₗ[𝕜] F))
    fun w hw ↦ h w ((Submodule.mem_iInf _).1 hw ())
  refine ⟨y (), ContinuousLinearMap.coe_injective ?_⟩
  rw [hy, Fintype.sum_unique, coe_smulRight]

/-- Let `R` be a linear map on the space of continuous linear maps `V →L[𝕜] F`. If `R A = R A'` and
`A`, `A'` agree on the kernel of a continuous functional `ζ`, then `A - A' = ζ.smulRight y` for some
`y` with `R (ζ.smulRight y) = 0`. -/
theorem exists_sub_eq_smulRight_of_map_eq [IsTopologicalAddGroup F] {G : Type*} [AddCommGroup G]
    [Module 𝕜 G] (R : (V →L[𝕜] F) →ₗ[𝕜] G) {ζ : V →L[𝕜] 𝕜} {A A' : V →L[𝕜] F} (hR : R A = R A')
    (h : ∀ w, ζ w = 0 → A w = A' w) :
    ∃ y, R (ζ.smulRight y) = 0 ∧ A - A' = ζ.smulRight y := by
  obtain ⟨y, hy⟩ := exists_eq_smulRight (ζ := ζ) (A := A - A') fun w hw ↦ sub_eq_zero.2 (h w hw)
  exact ⟨y, by rw [← hy, map_sub, hR, sub_self], hy⟩

end ContinuousLinearMap
