/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.DividedPowerAlgebra.Grading
public import TauCeti.RingTheory.DividedPowerAlgebra.SymmetricTensor
import TauCeti.Algebra.Bialgebra.NatAntidiagonal
import TauCeti.RingTheory.DividedPowerAlgebra.Exp
import TauCeti.RingTheory.PowerSeries.DividedPowerSequence

/-!
# The coproduct of divided powers and symmetric tensors

The diagonal coproduct on the divided-power algebra sends `γₙ(x)` to
`∑_{a+b=n} γₐ(x) ⊗ γᵦ(x)`. Its bidegree-`(a,b)` component induces the splitting of symmetric
tensors used in the Clebsch–Gordan map of Kings, Loeffler and Zerbes,
*Rankin–Eisenstein classes for modular forms*, §5.1 (arXiv:1501.03289v2).

The construction uses Mathlib's presentation of the divided-power algebra and transports the
homogeneous map through `DividedPowerAlgebra.symmetricTensorEquiv`. The formula on diagonal
tensors is integral and has coefficient one.

## References

* [N. Roby, *Lois polynômes et lois formelles en théorie des modules* (1963), III §9,
  Théorème III.4](https://www.numdam.org/item/ASENS_1963_3_80_3_213_0/). The coproduct is induced by
  the diagonal under Roby's identification of the divided powers of a product with the tensor
  product of the two divided-power algebras.
* The ambient `DividedPowerAlgebra` and its universal property `lift'` are the Mathlib
  formalization by Antoine Chambert-Loir and María Inés de Frutos-Fernández.
-/

public section

noncomputable section

open TensorProduct Finset

namespace DividedPowerAlgebra

variable (R : Type*) [CommSemiring R] (M : Type*) [AddCommMonoid M] [Module R M]

local notation "Γ" => DividedPowerAlgebra R M

section PowerSeries

open PowerSeries

/-- The product of the divided-power exponentials in the two tensor factors. -/
private def coproductSeries (x : M) : (Γ ⊗[R] Γ)⟦X⟧ :=
  PowerSeries.map (Algebra.TensorProduct.comm R Γ Γ).toAlgHom.toRingHom
      (exp ((1 : Γ) ⊗ₜ[R] x)) *
    exp ((1 : Γ) ⊗ₜ[R] x)

private theorem coeff_coproductSeries (x : M) (n : ℕ) :
    coeff n (coproductSeries R M x) =
      ∑ p ∈ antidiagonal n, dp R p.1 x ⊗ₜ[R] dp R p.2 x := by
  simp [coproductSeries, coeff_mul, Algebra.TensorProduct.tmul_mul_tmul]

private theorem coeff_coproductSeries_mul (x : M) (m n : ℕ) :
    coeff m (coproductSeries R M x) * coeff n (coproductSeries R M x) =
      (m + n).choose m • coeff (m + n) (coproductSeries R M x) := by
  refine coeff_mul_coeff_mul_eq_choose_nsmul (fun a b ↦ ?_)
    (coeff_exp_mul_coeff_exp ((1 : Γ) ⊗ₜ[R] x)) (fun _ _ ↦ ?_) m n
  · simp only [coeff_map, ← map_mul, coeff_exp_mul_coeff_exp, map_nsmul]
  · exact @mul_comm (Γ ⊗[R] Γ) _ _ _

private theorem coproductSeries_add (x y : M) :
    coproductSeries R M (x + y) = coproductSeries R M x * coproductSeries R M y := by
  simp only [coproductSeries, tmul_add, exp_add, map_mul]
  exact @mul_mul_mul_comm ((Γ ⊗[R] Γ)⟦X⟧) _ _ _ _ _

end PowerSeries

open PowerSeries in
/-- The diagonal coproduct on the divided-power algebra, with the convolution of divided powers
as its value on the generators. -/
def coproduct : Γ →ₐ[R] Γ ⊗[R] Γ :=
  lift' (f := fun p ↦ coeff p.1 (coproductSeries R M p.2))
    (fun x ↦ by simp [coeff_coproductSeries, dp_zero, Algebra.TensorProduct.one_def])
    (fun r n x ↦ by
      simp only [coeff_coproductSeries, dp_smul, smul_tmul', tmul_smul, smul_smul,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← pow_add, add_comm p.2 p.1, mem_antidiagonal.mp hp])
    (fun m n x ↦ coeff_coproductSeries_mul R M x m n)
    (fun n x y ↦ by rw [coproductSeries_add, coeff_mul])

/-- The coproduct has coefficient one in every bidegree of a divided-power generator. -/
@[simp]
theorem coproduct_dp (n : ℕ) (x : M) :
    coproduct R M (dp R n x) =
      ∑ p ∈ antidiagonal n, dp R p.1 x ⊗ₜ[R] dp R p.2 x := by
  rw [coproduct, lift'_apply_dp, coeff_coproductSeries]

variable {R M} in
/-- The diagonal coproduct commutes with the maps induced by linear maps on the generators. -/
theorem coproduct_comp_map {N : Type*} [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) :
    (coproduct R N).comp (map R f) =
      (Algebra.TensorProduct.map (map R f) (map R f)).comp (coproduct R M) := by
  apply algHom_ext (R := R) (M := M)
    (A := DividedPowerAlgebra R N ⊗[R] DividedPowerAlgebra R N)
  intro n x
  simp [map_apply_dp, Algebra.TensorProduct.map_tmul]

/-- The diagonal coproduct is coassociative. -/
theorem coproduct_coassoc :
    ((Algebra.TensorProduct.assoc R R R Γ Γ Γ).toAlgHom.comp
        (Algebra.TensorProduct.map (coproduct R M) (AlgHom.id R Γ))).comp (coproduct R M) =
      (Algebra.TensorProduct.map (AlgHom.id R Γ) (coproduct R M)).comp (coproduct R M) := by
  -- Supply the inner instance before searching for the iterated tensor product semiring.
  let : CommSemiring (Γ ⊗[R] Γ) := Algebra.TensorProduct.instCommSemiring
  apply algHom_ext (R := R) (M := M) (A := Γ ⊗[R] (Γ ⊗[R] Γ))
  intro n x
  exact TauCeti.Bialgebra.coassoc_apply_of_comul_eq_sum_antidiagonal
    (a := fun n ↦ dp R n x) (coproduct_dp R M · x) n

/-- Interchanging the two tensor factors fixes the diagonal coproduct. -/
theorem coproduct_cocomm :
    (Algebra.TensorProduct.comm R Γ Γ).toAlgHom.comp (coproduct R M) = coproduct R M := by
  apply algHom_ext (R := R) (M := M) (A := Γ ⊗[R] Γ)
  intro n x
  exact TauCeti.Bialgebra.comm_comul_apply_of_eq_sum_antidiagonal
    (a := fun n ↦ dp R n x) (coproduct_dp R M · x) n

/-- Augmenting the first factor of the diagonal coproduct recovers the second factor. -/
theorem lid_comp_augmentation_coproduct :
    ((Algebra.TensorProduct.lid R Γ).toAlgHom.comp
      (Algebra.TensorProduct.map (augmentation R M) (AlgHom.id R Γ))).comp (coproduct R M) =
        AlgHom.id R Γ := by
  apply algHom_ext (R := R) (M := M) (A := Γ)
  intro n x
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.id_apply]
  rw [TauCeti.Bialgebra.rTensor_counit_comul_apply_of_eq_sum_antidiagonal
    (a := fun n ↦ dp R n x) (coproduct_dp R M · x) (augmentation_dp · x) n,
    Algebra.TensorProduct.lid_tmul, one_smul]

/-- Augmenting the second factor of the diagonal coproduct recovers the first factor. -/
theorem rid_comp_augmentation_coproduct :
    ((Algebra.TensorProduct.rid R R Γ).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id R Γ) (augmentation R M))).comp (coproduct R M) =
        AlgHom.id R Γ := by
  apply algHom_ext (R := R) (M := M) (A := Γ)
  intro n x
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.id_apply]
  rw [TauCeti.Bialgebra.lTensor_counit_comul_apply_of_eq_sum_antidiagonal
    (a := fun n ↦ dp R n x) (coproduct_dp R M · x) (augmentation_dp · x) n,
    Algebra.TensorProduct.rid_tmul, one_smul]

local notation "Γₙ" => homogeneousSubmodule (R := R) (M := M)

open TauCeti in
/-- The bidegree-`(a,b)` component of the coproduct on degree `a+b`. -/
def homogeneousCoproduct (a b : ℕ) : Γₙ (a + b) →ₗ[R] Γₙ a ⊗[R] Γₙ b :=
  TensorProduct.map (homogeneousProj Γₙ a) (homogeneousProj Γₙ b) ∘ₗ
    (coproduct R M).toLinearMap ∘ₗ (Γₙ (a + b)).subtype

open TauCeti in
/-- The coproduct in bidegree `(a,b)` is obtained by projecting each tensor factor. -/
theorem homogeneousCoproduct_apply (a b : ℕ) (z : Γₙ (a + b)) :
    homogeneousCoproduct R M a b z =
      TensorProduct.map (homogeneousProj Γₙ a) (homogeneousProj Γₙ b) (coproduct R M z) := by
  rfl

open TauCeti in
/-- Splitting a single divided power into degrees `a,b` gives the corresponding pure tensor. -/
@[simp]
theorem homogeneousCoproduct_dp (a b : ℕ) (x : M) :
    homogeneousCoproduct R M a b ⟨dp R (a + b) x, dp_mem_homogeneousSubmodule _ _⟩ =
      ⟨dp R a x, dp_mem_homogeneousSubmodule _ _⟩ ⊗ₜ[R]
        ⟨dp R b x, dp_mem_homogeneousSubmodule _ _⟩ := by
  simp only [homogeneousCoproduct_apply, coproduct_dp, map_sum, TensorProduct.map_tmul]
  have hab : (a, b) ∈ antidiagonal (a + b) := mem_antidiagonal.mpr rfl
  rw [Finset.sum_eq_single_of_mem (a, b) hab]
  · simp [homogeneousProj_apply_of_mem _ (dp_mem_homogeneousSubmodule _ _)]
  · intro p hp hne
    have ha : p.1 ≠ a := fun h ↦ hne ((HasAntidiagonal.antidiagonal_congr hp hab).mpr h)
    simp [homogeneousProj_apply_of_mem_ne _ (dp_mem_homogeneousSubmodule _ _) ha]

section Naturality

open TauCeti

variable {R M} {N : Type*} [AddCommMonoid N] [Module R N]

/-- Splitting homogeneous divided powers commutes with a linear map on the underlying modules. -/
theorem homogeneousCoproduct_comp_map (a b : ℕ) (f : M →ₗ[R] N) :
    homogeneousCoproduct R N a b ∘ₗ mapHomogeneousSubmodule f (a + b) =
      TensorProduct.map (mapHomogeneousSubmodule f a) (mapHomogeneousSubmodule f b) ∘ₗ
        homogeneousCoproduct R M a b := by
  refine LinearMap.ext fun x ↦ ?_
  have h := AlgHom.congr_fun (coproduct_comp_map f) (x : DividedPowerAlgebra R M)
  simp only [AlgHom.comp_apply, ← AlgHom.toLinearMap_apply (Algebra.TensorProduct.map _ _),
    Algebra.TensorProduct.toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq] at h
  simp only [LinearMap.comp_apply, homogeneousCoproduct_apply, coe_mapHomogeneousSubmodule_apply,
    h, TensorProduct.map_map, homogeneousProj_comp_map]

end Naturality

end DividedPowerAlgebra

namespace TensorPower

open DividedPowerAlgebra

variable (R : Type*) [CommSemiring R] (M : Type*) [AddCommMonoid M] [Module R M]
  [Module.Free R M]

/-- Split a symmetric tensor of degree `a+b` into symmetric tensors of degrees `a` and `b`,
using the homogeneous divided-power coproduct. -/
def symmetricTensorsCoproduct (a b : ℕ) :
    symmetricTensors R M (a + b) →ₗ[R] symmetricTensors R M a ⊗[R] symmetricTensors R M b :=
  LinearEquiv.arrowCongr (symmetricTensorEquiv R M (a + b))
    (TensorProduct.congr (symmetricTensorEquiv R M a) (symmetricTensorEquiv R M b))
    (homogeneousCoproduct R M a b)

/-- The free-module comparison intertwines the coproduct with its symmetric-tensor realization. -/
theorem symmetricTensorsCoproduct_symmetricTensorEquiv (a b : ℕ)
    (z : homogeneousSubmodule (R := R) (M := M) (a + b)) :
    symmetricTensorsCoproduct R M a b (symmetricTensorEquiv R M (a + b) z) =
      TensorProduct.map (symmetricTensorEquiv R M a).toLinearMap
        (symmetricTensorEquiv R M b).toLinearMap (homogeneousCoproduct R M a b z) := by
  rw [symmetricTensorsCoproduct, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun (TensorProduct.toLinearMap_congr _ _) _

/-- On a diagonal tensor, splitting the tensor factors has coefficient one. -/
@[simp]
theorem symmetricTensorsCoproduct_tprod_const (a b : ℕ) (x : M) :
    symmetricTensorsCoproduct R M a b
        ⟨PiTensorProduct.tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors (n := a + b) x⟩ =
      ⟨PiTensorProduct.tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors (n := a) x⟩ ⊗ₜ[R]
        ⟨PiTensorProduct.tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors (n := b) x⟩ := by
  have h : symmetricTensorEquiv R M (a + b)
      ⟨dp R (a + b) x, dp_mem_homogeneousSubmodule _ _⟩ =
      ⟨PiTensorProduct.tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors x⟩ := by
    simpa only [symmetricTensorEquiv_apply] using symmetricTensorMap_dp (R := R) (a + b) x
  rw [← h, symmetricTensorsCoproduct_symmetricTensorEquiv]
  simp only [homogeneousCoproduct_dp, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
    symmetricTensorEquiv_apply, symmetricTensorMap_dp]

variable {R M} in
/-- Splitting symmetric tensors of free modules is natural in the coefficient module. -/
theorem symmetricTensorsCoproduct_comp_map {N : Type*} [AddCommMonoid N] [Module R N]
    [Module.Free R N] (a b : ℕ) (f : M →ₗ[R] N) :
    symmetricTensorsCoproduct R N a b ∘ₗ mapSymmetricTensors f (a + b) =
      TensorProduct.map (mapSymmetricTensors f a) (mapSymmetricTensors f b) ∘ₗ
        symmetricTensorsCoproduct R M a b := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := (symmetricTensorEquiv R M (a + b)).surjective x
  have h : symmetricTensorEquiv R N (a + b) (mapHomogeneousSubmodule f (a + b) z) =
      mapSymmetricTensors f (a + b) (symmetricTensorEquiv R M (a + b) z) := by
    simpa only [LinearMap.comp_apply, symmetricTensorEquiv_apply] using
      LinearMap.congr_fun (symmetricTensorMap_comp_mapHomogeneousSubmodule (a + b) f) z
  have hcop := LinearMap.congr_fun (homogeneousCoproduct_comp_map a b f) z
  simp only [LinearMap.comp_apply] at hcop
  simp only [LinearMap.comp_apply, ← h, symmetricTensorsCoproduct_symmetricTensorEquiv, hcop,
    TensorProduct.map_map]
  congr 2 <;> refine LinearMap.ext fun x ↦ ?_ <;>
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, symmetricTensorEquiv_apply]
      using LinearMap.congr_fun (symmetricTensorMap_comp_mapHomogeneousSubmodule _ f) x

end TensorPower
