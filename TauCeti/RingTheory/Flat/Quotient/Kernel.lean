/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Smooth.Quotient
import TauCeti.LinearAlgebra.Quotient.MapQ
import TauCeti.RingTheory.QuotSMulTop

/-!
# The kernel of a surjection onto a module with a flat reduction

Let `π : F → M` be a surjective linear map of modules over a commutative ring `A`. If `M` is flat,
then `ker π ∩ J F = J (ker π)` for every ideal `J`, by
`LinearMap.ker_inf_smul_top_eq_smul_of_flat`. If only the reduction `M ⧸ J' M` modulo an ideal `J'`
is flat over `A ⧸ J'`, the same holds up to `J' F`.

## Main results

* `LinearMap.ker_inf_smul_top_le_sup`: `ker π ∩ J F ⊆ J (ker π) + J' F` if `M ⧸ J' M` is flat over
  `A ⧸ J'`.
-/

public section

open Module

namespace LinearMap

variable {A : Type*} [CommRing A] {F M : Type*} [AddCommGroup F] [Module A F] [AddCommGroup M]
  [Module A M] {π : F →ₗ[A] M}

/-- If `M ⧸ J' M` is flat over `A ⧸ J'`, then `ker π ∩ J F` lies in `J (ker π) + J' F`. This is
`LinearMap.ker_inf_smul_top_eq_smul_of_flat` for the reduction of `π` modulo `J'`. -/
theorem ker_inf_smul_top_le_sup (hπ : Function.Surjective π) (J J' : Ideal A)
    [Flat (A ⧸ J') (M ⧸ J' • (⊤ : Submodule A M))] :
    ker π ⊓ J • ⊤ ≤ J • ker π ⊔ J' • ⊤ := by
  let q := (J' • (⊤ : Submodule A F)).mkQ
  have hmap : (J' • (⊤ : Submodule A F)).map π = J' • ⊤ := by
    rw [Submodule.map_smul'', Submodule.map_top, range_eq_top.mpr hπ]
  have hker : (ker (J'.mapQSMulTop π)).restrictScalars A = (ker π).map q := by
    rw [← Submodule.ker_mapQ_of_map_eq hmap]
    ext y
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    exact iff_of_eq (congrArg (· = 0) (J'.mapQSMulTop_mk π y))
  have h := congrArg (Submodule.restrictScalars A) (ker_inf_smul_top_eq_smul_of_flat
    (J.map (algebraMap A (A ⧸ J'))) _ (J'.mapQSMulTop_surjective hπ))
  rw [Submodule.restrictScalars_inf, Ideal.smul_restrictScalars, Ideal.smul_restrictScalars, hker,
    Submodule.restrictScalars_top, ← Submodule.map_smul''] at h
  intro x hx
  have hx' : q x ∈ (J • ker π).map q := h ▸
    ⟨Submodule.mem_map_of_mem hx.1, Submodule.smul_top_le_comap_smul_top J q hx.2⟩
  rwa [← Submodule.mem_comap, Submodule.comap_map_mkQ, sup_comm] at hx'

end LinearMap
