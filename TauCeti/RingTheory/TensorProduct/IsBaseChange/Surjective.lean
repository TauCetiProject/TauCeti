/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Base change along a surjection of rings

If `A → B` is surjective with kernel `J`, a map `φ : M → N` that exhibits the `B`-module `N` as the
base change of the `A`-module `M` is surjective with kernel `J • M`. For `B = A ⧸ J` this is
`IsBaseChange.quotient_iff`; here `B` is any ring with a surjection from `A`.

## Main results

* `IsBaseChange.surjective_of_algebraMap_surjective`
* `IsBaseChange.ker_eq_smul_top_of_algebraMap_surjective`
-/

public section

open TensorProduct

namespace IsBaseChange

variable {A B M N : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] {φ : M →ₗ[A] N}

/-- A base change map along a surjection of rings is surjective. -/
theorem surjective_of_algebraMap_surjective (hφ : IsBaseChange B φ)
    (hB : Function.Surjective (algebraMap A B)) : Function.Surjective φ := by
  intro n
  obtain ⟨t, rfl⟩ := hφ.equiv.surjective n
  obtain ⟨m, rfl⟩ := TensorProduct.mk_surjective A M B hB t
  exact ⟨m, by simp [IsBaseChange.equiv_tmul]⟩

/-- The kernel of a base change map along a surjection of rings `A → B` with kernel `J` is
`J • M`. -/
theorem ker_eq_smul_top_of_algebraMap_surjective (hφ : IsBaseChange B φ)
    (hB : Function.Surjective (algebraMap A B)) :
    LinearMap.ker φ = RingHom.ker (algebraMap A B) • (⊤ : Submodule A M) := by
  refine le_antisymm (fun m hm ↦ ?_) (Submodule.smul_le.mpr fun a ha m _ ↦ ?_)
  · let J := RingHom.ker (algebraMap A B)
    let e : (A ⧸ J) ≃ₐ[A] B :=
      Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A B) hB
    have h1 : (1 : B) ⊗ₜ[A] m = 0 :=
      hφ.equiv.injective (by simp [IsBaseChange.equiv_tmul, LinearMap.mem_ker.mp hm])
    have h2 := congrArg (TensorProduct.quotTensorEquivQuotSMul M J)
      (congrArg (LinearMap.rTensor M e.symm.toLinearMap) h1)
    rw [LinearMap.rTensor_tmul, AlgEquiv.toLinearMap_apply, map_one,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero, map_zero] at h2
    exact (Submodule.Quotient.mk_eq_zero _).mp h2
  · rw [LinearMap.mem_ker, map_smul, ← algebraMap_smul B, RingHom.mem_ker.mp ha, zero_smul]

end IsBaseChange
