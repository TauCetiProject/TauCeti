/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowerAlgebra.DirectSum
public import TauCeti.RingTheory.DividedPowerAlgebra.Shuffle

/-!
# Multigrading of symmetric tensors

For a finite direct sum of projective modules, the invariant tensors in degree `d` split
according to how many slots come from each summand. The component indexed by `p` is the
tensor product of the degree-`p i` invariant tensors of the summands. On a diagonal tensor
the component is again diagonal in each factor, with coefficient one. The inverse takes
a pure tensor in one multidegree to the shuffle product of its factors.

This is the multigrading used in Kings and Sprang, *Eisenstein–Kronecker classes,
integrality of critical values of Hecke L-functions and p-adic interpolation*, §1,
Definition 1.6. We transport the decomposition of divided powers along Roby's comparison
`DividedPowerAlgebra.symmetricTensorEquiv`. This avoids any need for a global basis or
invertible factorials.
-/

public noncomputable section

open scoped DirectSum TensorProduct
open PiTensorProduct DividedPowerAlgebra

namespace TensorPower

variable (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [∀ i, Module.Projective R (M i)]

/-- Invariant tensors on a finite direct sum of projective modules, decomposed by the
degrees of the summands. -/
def symmetricTensorsDirectSumEquiv (d : ℕ) :
    symmetricTensors R (⨁ i, M i) d ≃ₗ[R]
      ⨁ p : {p : ι → ℕ // ∑ i, p i = d}, ⨂[R] i, symmetricTensors R (M i) (p.val i) :=
  (symmetricTensorEquiv R (⨁ i, M i) d).symm.trans
    ((homogeneousDirectSumEquiv R M d).trans
      (DirectSum.congrLinearEquiv fun p ↦ PiTensorProduct.congr fun i ↦
        symmetricTensorEquiv R (M i) (p.val i)))

variable {R M}

/-- Roby's comparison commutes with passage to each multidegree. -/
@[simp]
theorem symmetricTensorsDirectSumEquiv_symmetricTensorMap (d : ℕ)
    (x : homogeneousSubmodule (R := R) (M := ⨁ i, M i) d)
    (p : {p : ι → ℕ // ∑ i, p i = d}) :
    symmetricTensorsDirectSumEquiv R M d (symmetricTensorMap R _ d x) p =
      PiTensorProduct.map (fun i ↦ symmetricTensorMap R (M i) (p.val i))
        (homogeneousDirectSumEquiv R M d x p) := by
  rw [← symmetricTensorEquiv_apply, symmetricTensorsDirectSumEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_apply, LinearEquiv.coe_toLinearMap]
  simp only [PiTensorProduct.congr, LinearEquiv.coe_ofLinearMap, toLinearMap_symmetricTensorEquiv]

/-- The multidegree-`p` component of a diagonal tensor is the tensor product of the
diagonal tensors of degrees `p i` of the components of the vector. -/
@[simp]
theorem symmetricTensorsDirectSumEquiv_tprod_const (d : ℕ) (x : ⨁ i, M i)
    (p : {p : ι → ℕ // ∑ i, p i = d}) :
    symmetricTensorsDirectSumEquiv R M d
        ⟨tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors x⟩ p =
      ⨂ₜ[R] i, (⟨tprod R (fun _ ↦ x i), tprod_const_mem_symmetricTensors (x i)⟩ :
        symmetricTensors R (M i) (p.val i)) := by
  rw [← symmetricTensorMap_dp, symmetricTensorsDirectSumEquiv_symmetricTensorMap,
    homogeneousDirectSumEquiv_dp, PiTensorProduct.map_tprod]
  simp only [symmetricTensorMap_dp]

/-- Reassembly on one multidegree is the shuffle product in the graded algebra, after
mapping each factor along its summand inclusion. -/
@[simp]
theorem of_symmetricTensorsDirectSumEquiv_symm_lof_tprod (d : ℕ)
    (p : {p : ι → ℕ // ∑ i, p i = d}) (x : ∀ i, symmetricTensors R (M i) (p.val i)) :
    DirectSum.of (fun n ↦ symmetricTensors R (⨁ i, M i) n) d
        ((symmetricTensorsDirectSumEquiv R M d).symm (DirectSum.lof R _ _ p (tprod R x))) =
      ∏ i, DirectSum.of (fun n ↦ symmetricTensors R (⨁ i, M i) n) (p.val i)
        (mapSymmetricTensors (DirectSum.lof R ι M i) _ (x i)) := by
  let y := fun i ↦ (symmetricTensorEquiv R (M i) (p.val i)).symm (x i)
  let z := (homogeneousDirectSumEquiv R M d).symm (DirectSum.lof R _ _ p (tprod R y))
  have hz : (symmetricTensorsDirectSumEquiv R M d).symm (DirectSum.lof R _ _ p (tprod R x)) =
      symmetricTensorEquiv R _ d z := by
    apply (symmetricTensorsDirectSumEquiv R M d).symm_apply_eq.mpr
    rw [symmetricTensorsDirectSumEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, DirectSum.coe_congrLinearEquiv,
      DirectSum.lmap_lof, LinearEquiv.coe_toLinearMap, congr_tprod]
    simp only [y, LinearEquiv.apply_symm_apply]
  rw [hz, symmetricTensorEquiv_apply, ← symmetricTensorAlgHom_of_mem z.property]
  unfold z
  rw [coe_homogeneousDirectSumEquiv_symm_lof_tprod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← coe_mapHomogeneousSubmodule_apply, symmetricTensorAlgHom_of_mem (Subtype.property _)]
  have h : x i = symmetricTensorMap R (M i) (p.val i) (y i) := by
    rw [← symmetricTensorEquiv_apply, LinearEquiv.apply_symm_apply]
  conv_rhs => rw [h, mapSymmetricTensors_symmetricTensorMap]

variable {N : ι → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
  [∀ i, Module.Projective R (N i)]

/-- Multigrading is natural in all the summands. -/
@[simp]
theorem symmetricTensorsDirectSumEquiv_mapSymmetricTensors (f : ∀ i, M i →ₗ[R] N i)
    (d : ℕ) (x : symmetricTensors R (⨁ i, M i) d) (p : {p : ι → ℕ // ∑ i, p i = d}) :
    symmetricTensorsDirectSumEquiv R N d (mapSymmetricTensors (DirectSum.lmap f) d x) p =
      PiTensorProduct.map (fun i ↦ mapSymmetricTensors (f i) (p.val i))
        (symmetricTensorsDirectSumEquiv R M d x p) := by
  obtain ⟨z, rfl⟩ := (symmetricTensorMap_bijective d).surjective x
  rw [mapSymmetricTensors_symmetricTensorMap, symmetricTensorsDirectSumEquiv_symmetricTensorMap,
    homogeneousDirectSumEquiv_mapHomogeneousSubmodule,
    symmetricTensorsDirectSumEquiv_symmetricTensorMap]
  simp only [← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
    symmetricTensorMap_comp_mapHomogeneousSubmodule]

end TensorPower
