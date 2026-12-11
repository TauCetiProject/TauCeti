/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.DividedPowerAlgebra.Grading
public import TauCeti.RingTheory.DividedPowerAlgebra.SymmetricTensor
import TauCeti.Algebra.BigOperators.NatAntidiagonal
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
-/

public section

noncomputable section

open TensorProduct Finset

namespace DividedPowerAlgebra

variable (R : Type*) [CommSemiring R] (M : Type*) [AddCommMonoid M] [Module R M]

local notation "Γ" => DividedPowerAlgebra R M

section PowerSeries

open PowerSeries

/-- The divided powers of one element as coefficients of a power series. -/
private def dpSeries (x : M) : Γ⟦X⟧ :=
  PowerSeries.mk (fun n ↦ dp R n x)

private theorem dpSeries_add (x y : M) :
    dpSeries R M (x + y) = dpSeries R M x * dpSeries R M y := by
  ext n
  simp [dpSeries, coeff_mul, dp_add]

/-- The series whose degree-`n` coefficient is the coproduct of `dp R n x`. -/
private def coproductSeries (x : M) : (Γ ⊗[R] Γ)⟦X⟧ :=
  PowerSeries.map (Algebra.TensorProduct.includeLeft : Γ →ₐ[R] Γ ⊗[R] Γ).toRingHom
      (dpSeries R M x) *
    PowerSeries.map (Algebra.TensorProduct.includeRight : Γ →ₐ[R] Γ ⊗[R] Γ).toRingHom
      (dpSeries R M x)

private theorem coeff_coproductSeries (x : M) (n : ℕ) :
    coeff n (coproductSeries R M x) =
      ∑ p ∈ antidiagonal n, dp R p.1 x ⊗ₜ[R] dp R p.2 x := by
  simp [coproductSeries, coeff_mul, dpSeries, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul]

private theorem coeff_coproductSeries_mul (x : M) (m n : ℕ) :
    coeff m (coproductSeries R M x) * coeff n (coproductSeries R M x) =
      (m + n).choose m • coeff (m + n) (coproductSeries R M x) := by
  refine coeff_mul_coeff_mul_eq_choose_nsmul (fun a b ↦ ?_) (fun a b ↦ ?_) (fun i j ↦ ?_) m n
  · simp only [coeff_map, dpSeries, coeff_mk, ← map_mul, dp_mul, map_nsmul]
  · simp only [coeff_map, dpSeries, coeff_mk, ← map_mul, dp_mul, map_nsmul]
  · simp only [coeff_map, dpSeries, coeff_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply, Commute,
      SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem coproductSeries_add (x y : M) :
    coproductSeries R M (x + y) = coproductSeries R M x * coproductSeries R M y := by
  simp only [coproductSeries, dpSeries_add, map_mul]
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
  simp only [AlgHom.comp_apply, coproduct_dp, map_sum, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, sum_tmul, tmul_sum, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_tmul]
  exact Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n fun a b c ↦
    dp R a x ⊗ₜ[R] (dp R b x ⊗ₜ[R] dp R c x)

/-- Interchanging the two tensor factors fixes the diagonal coproduct. -/
theorem coproduct_cocomm :
    (Algebra.TensorProduct.comm R Γ Γ).toAlgHom.comp (coproduct R M) = coproduct R M := by
  apply algHom_ext (R := R) (M := M) (A := Γ ⊗[R] Γ)
  intro n x
  simpa only [AlgHom.comp_apply, coproduct_dp, map_sum, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.comm_tmul, Prod.fst_swap, Prod.snd_swap] using
    (Finset.Nat.sum_antidiagonal_swap (n := n) (f := fun p ↦ dp R p.1 x ⊗ₜ[R] dp R p.2 x))

/-- Augmenting the first factor of the diagonal coproduct recovers the second factor. -/
theorem lid_comp_augmentation_coproduct :
    ((Algebra.TensorProduct.lid R Γ).toAlgHom.comp
      (Algebra.TensorProduct.map (augmentation R M) (AlgHom.id R Γ))).comp (coproduct R M) =
        AlgHom.id R Γ := by
  apply algHom_ext (R := R) (M := M) (A := Γ)
  intro n x
  simp only [AlgHom.comp_apply, coproduct_dp, map_sum, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.lid_tmul, augmentation_dp]
  rw [Finset.sum_eq_single_of_mem (0, n) (by simp)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have ha : a ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hab)
    simp [ha]

/-- Augmenting the second factor of the diagonal coproduct recovers the first factor. -/
theorem rid_comp_augmentation_coproduct :
    ((Algebra.TensorProduct.rid R R Γ).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id R Γ) (augmentation R M))).comp (coproduct R M) =
        AlgHom.id R Γ := by
  apply algHom_ext (R := R) (M := M) (A := Γ)
  intro n x
  simp only [AlgHom.comp_apply, coproduct_dp, map_sum, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.rid_tmul, augmentation_dp]
  rw [Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have hb : b ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hab)
    simp [hb]

local notation "Γₙ" => homogeneousSubmodule (R := R) (M := M)

open TauCeti in
/-- The bidegree-`(a,b)` component of the coproduct on degree `a+b`. -/
def homogeneousCoproduct (a b : ℕ) : Γₙ (a + b) →ₗ[R] Γₙ a ⊗[R] Γₙ b :=
  TensorProduct.map (homogeneousProj Γₙ a) (homogeneousProj Γₙ b) ∘ₗ
    (coproduct R M).toLinearMap ∘ₗ (Γₙ (a + b)).subtype

open TauCeti in
/-- Splitting a single divided power into degrees `a,b` gives the corresponding pure tensor. -/
@[simp]
theorem homogeneousCoproduct_dp (a b : ℕ) (x : M) :
    homogeneousCoproduct R M a b ⟨dp R (a + b) x, dp_mem_homogeneousSubmodule _ _⟩ =
      ⟨dp R a x, dp_mem_homogeneousSubmodule _ _⟩ ⊗ₜ[R]
        ⟨dp R b x, dp_mem_homogeneousSubmodule _ _⟩ := by
  simp only [homogeneousCoproduct, LinearMap.comp_apply, Submodule.subtype_apply,
    AlgHom.toLinearMap_apply, coproduct_dp, map_sum, TensorProduct.map_tmul]
  rw [Finset.sum_eq_single (a, b)]
  · simp [homogeneousProj_apply_of_mem _ (dp_mem_homogeneousSubmodule _ _)]
  · intro p _ hp
    obtain ⟨i, j⟩ := p
    by_cases hi : i = a
    · subst i
      have hj : j ≠ b := fun h ↦ hp (by simp [h])
      simp [homogeneousProj_apply_of_mem_ne _ (dp_mem_homogeneousSubmodule _ _) hj]
    · simp [homogeneousProj_apply_of_mem_ne _ (dp_mem_homogeneousSubmodule _ _) hi]
  · simp

section Naturality

open TauCeti

variable {R M} {N : Type*} [AddCommMonoid N] [Module R N]

/-- Splitting homogeneous divided powers commutes with a linear map on the underlying modules. -/
theorem homogeneousCoproduct_comp_map (a b : ℕ) (f : M →ₗ[R] N) :
    homogeneousCoproduct R N a b ∘ₗ mapHomogeneousSubmodule f (a + b) =
      TensorProduct.map (mapHomogeneousSubmodule f a) (mapHomogeneousSubmodule f b) ∘ₗ
        homogeneousCoproduct R M a b := by
  have hproj (d : ℕ) :
      homogeneousProj (homogeneousSubmodule (R := R) (M := N)) d ∘ₗ (map R f).toLinearMap =
        mapHomogeneousSubmodule f d ∘ₗ
          homogeneousProj (homogeneousSubmodule (R := R) (M := M)) d := by
    ext x
    simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, coe_mapHomogeneousSubmodule_apply,
      homogeneousProj_apply] using coe_decompose_map f x d
  ext x
  simp only [LinearMap.comp_apply, homogeneousCoproduct, Submodule.subtype_apply,
    AlgHom.toLinearMap_apply, coe_mapHomogeneousSubmodule_apply]
  rw [← AlgHom.comp_apply, coproduct_comp_map, AlgHom.comp_apply,
    ← AlgHom.toLinearMap_apply (Algebra.TensorProduct.map _ _),
    Algebra.TensorProduct.toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq,
    TensorProduct.map_map, TensorProduct.map_map, hproj, hproj]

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
  TensorProduct.map (symmetricTensorEquiv R M a).toLinearMap
    (symmetricTensorEquiv R M b).toLinearMap ∘ₗ homogeneousCoproduct R M a b ∘ₗ
      (symmetricTensorEquiv R M (a + b)).symm.toLinearMap

/-- The free-module comparison intertwines the coproduct with its symmetric-tensor realization. -/
theorem symmetricTensorsCoproduct_symmetricTensorEquiv (a b : ℕ)
    (z : homogeneousSubmodule (R := R) (M := M) (a + b)) :
    symmetricTensorsCoproduct R M a b (symmetricTensorEquiv R M (a + b) z) =
      TensorProduct.map (symmetricTensorEquiv R M a).toLinearMap
        (symmetricTensorEquiv R M b).toLinearMap (homogeneousCoproduct R M a b z) := by
  simp only [symmetricTensorsCoproduct, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]

/-- On a diagonal tensor, splitting the tensor factors has coefficient one. -/
@[simp]
theorem symmetricTensorsCoproduct_tprod_const (a b : ℕ) (x : M) :
    symmetricTensorsCoproduct R M a b
        ⟨PiTensorProduct.tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors (n := a + b) x⟩ =
      ⟨PiTensorProduct.tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors (n := a) x⟩ ⊗ₜ[R]
        ⟨PiTensorProduct.tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors (n := b) x⟩ := by
  have h (d : ℕ) :
      symmetricTensorEquiv R M d ⟨dp R d x, dp_mem_homogeneousSubmodule d x⟩ =
        ⟨PiTensorProduct.tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors (n := d) x⟩ :=
    Subtype.ext (by simp [toTensorPower_dp])
  rw [← h (a + b), symmetricTensorsCoproduct_symmetricTensorEquiv, homogeneousCoproduct_dp,
    TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, h, h]

variable {R M} in
/-- Splitting symmetric tensors of free modules is natural in the coefficient module. -/
theorem symmetricTensorsCoproduct_comp_map {N : Type*} [AddCommMonoid N] [Module R N]
    [Module.Free R N] (a b : ℕ) (f : M →ₗ[R] N) :
    symmetricTensorsCoproduct R N a b ∘ₗ mapSymmetricTensors f (a + b) =
      TensorProduct.map (mapSymmetricTensors f a) (mapSymmetricTensors f b) ∘ₗ
        symmetricTensorsCoproduct R M a b := by
  have h (d : ℕ) :
      (symmetricTensorEquiv R N d).toLinearMap ∘ₗ mapHomogeneousSubmodule f d =
        mapSymmetricTensors f d ∘ₗ (symmetricTensorEquiv R M d).toLinearMap :=
    LinearMap.ext fun z ↦ by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, symmetricTensorEquiv_apply]
        using LinearMap.congr_fun (symmetricTensorMap_comp_mapHomogeneousSubmodule d f) z
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := (symmetricTensorEquiv R M (a + b)).surjective x
  have hz := LinearMap.congr_fun (h (a + b)) z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hz
  simp only [LinearMap.comp_apply]
  rw [← hz, symmetricTensorsCoproduct_symmetricTensorEquiv,
    ← LinearMap.comp_apply (homogeneousCoproduct R N a b), homogeneousCoproduct_comp_map,
    LinearMap.comp_apply, symmetricTensorsCoproduct_symmetricTensorEquiv,
    TensorProduct.map_map, TensorProduct.map_map, h, h]

end TensorPower
