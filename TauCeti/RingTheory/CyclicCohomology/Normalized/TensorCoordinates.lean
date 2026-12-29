/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.Chains
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.LinearAlgebra.PiTensorProduct.Fin
import TauCeti.LinearAlgebra.PiTensorProduct.Map
import TauCeti.LinearAlgebra.PiTensorProduct.Quotient

/-!
# Tensor coordinates for normalized Hochschild chains

The quotient by degenerate tensors is canonically `A ⊗ (A / R1)^{⊗n}`. The equivalence
`normalizedHochschildChains.tensorEquiv` sends a chain to its zeroth entry tensored with
the quotient classes of all remaining entries. In every degree the zeroth factor is retained;
only the noninitial factors are divided by the span of the unit.

These are the tensor coordinates of normalized universal differential forms for a unital
algebra. The identification needs only a module with a distinguished element, not a
multiplication. It identifies the existing normalized mixed-chain model with these coordinates;
it does not construct a multiplication or differential on the coordinate space separately.

## References

* J.-L. Loday, *Cyclic Homology*, §1.1 (normalization and noncommutative forms).
* A. Connes, *Noncommutative Geometry*, Chapter III, §1.
-/

public section

noncomputable section

namespace TauCeti.normalizedHochschildChains

open _root_.PiTensorProduct
open scoped TensorProduct

variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] [One A]

/-- The map `A^{⊗(n+1)} → A ⊗ (A / R1)^{⊗n}` that keeps the zeroth entry and takes the classes of
the others. -/
private def toCoordinates (n : ℕ) : (⨂[R] (_ : Fin (n + 1)), A) →ₗ[R]
    A ⊗[R] (⨂[R] (_ : Fin n), A ⧸ Submodule.span R {(1 : A)}) :=
  (map fun _ ↦ (Submodule.span R {(1 : A)}).mkQ).lTensor A ∘ₗ
    (finConsEquiv R fun _ : Fin (n + 1) ↦ A).symm.toLinearMap

private theorem toCoordinates_tprod {n : ℕ} (a : Fin (n + 1) → A) :
    toCoordinates R A n (tprod R a) = a 0 ⊗ₜ[R]
      tprod R (fun i : Fin n ↦ (Submodule.span R {(1 : A)}).mkQ (a i.succ)) := by
  rw [toCoordinates, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, finConsEquiv_symm_tprod,
    LinearMap.lTensor_tmul, map_tprod]
  simp only [Fin.tail_def]

private theorem toCoordinates_surjective (n : ℕ) : Function.Surjective (toCoordinates R A n) :=
  (LinearMap.lTensor_surjective A <| TauCeti.PiTensorProduct.map_surjective fun _ ↦
    Submodule.mkQ_surjective _).comp (LinearEquiv.surjective _)

private theorem degenerateHochschildChains_eq_ker (n : ℕ) :
    degenerateHochschildChains R A n = LinearMap.ker (toCoordinates R A n) := by
  refine le_antisymm ((degenerateHochschildChains_le_ker_iff R A _).2 ?_) ?_
  · rw [mem_normalizedHochschildCochains_iff]
    intro a i hi ha
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
    have h : (Submodule.span R {(1 : A)}).mkQ (a j.succ) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (ha ▸ Submodule.mem_span_singleton_self _)
    rw [LinearMap.compMultilinearMap_apply, toCoordinates_tprod, (tprod R).map_coord_zero j h,
      TensorProduct.tmul_zero]
  · rw [toCoordinates, LinearMap.ker_comp,
      TauCeti.PiTensorProduct.ker_lTensor_map_mkQ_span A fun _ : Fin n ↦ {(1 : A)},
      Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm, Submodule.map_le_iff_le_comap,
      Submodule.span_le]
    rintro _ ⟨x, a, i, h, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_toLinearMap, finConsEquiv_tmul]
    exact tprod_mem_degenerateHochschildChains _ i.succ i.succ_ne_zero (by simpa using h)

/-- Normalized Hochschild chains are tensors with the noninitial factors divided by the
span of the unit. The zeroth factor is not divided out. -/
def tensorEquiv (n : ℕ) : normalizedHochschildChains R A n ≃ₗ[R]
    A ⊗[R] (⨂[R] (_ : Fin n), A ⧸ Submodule.span R {(1 : A)}) :=
  Submodule.quotEquivOfEq _ _ (degenerateHochschildChains_eq_ker R A n) ≪≫ₗ
    (toCoordinates R A n).quotKerEquivOfSurjective (toCoordinates_surjective R A n)

/-- The tensor-coordinate equivalence keeps the initial entry and quotients all other entries. -/
@[simp]
theorem tensorEquiv_tensor {n : ℕ} (a : Fin (n + 1) → A) :
    tensorEquiv R A n (tensor R A n a) = a 0 ⊗ₜ[R]
      tprod R (fun i : Fin n ↦ (Submodule.span R {(1 : A)}).mkQ (a i.succ)) := by
  rw [tensorEquiv, tensor_apply, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, toCoordinates_tprod]

/-- The inverse coordinate map forms the normalized chain from any representatives of the
noninitial quotient classes. -/
@[simp]
theorem tensorEquiv_symm_tmul {n : ℕ} (a : A) (m : Fin n → A) :
    (tensorEquiv R A n).symm
      (a ⊗ₜ[R] tprod R (fun i ↦ Submodule.Quotient.mk (m i))) =
        tensor R A n (Fin.cons a m) := by
  apply (tensorEquiv R A n).injective
  simp

end TauCeti.normalizedHochschildChains
