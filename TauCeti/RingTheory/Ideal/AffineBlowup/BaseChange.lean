/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.Ideal.AffineBlowup.Basic
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Base change of an affine blowup chart

The map from the tensor product of an affine blowup algebra to the affine blowup algebra of the
extended ideal is an isomorphism whenever the chart denominator is still regular in the tensor
product. Flat base change preserves this regularity.

If `A` is an algebra over `O` and `ϖ ∈ O`, the file also compares `K ⊗[O] A` with `K ⊗[O] A[I/ϖ]`
for an `O`-algebra `K`: they are isomorphic if `ϖ` is invertible in `K`
(`Ideal.baseChange_affineBlowup_bijective`), and the elements of `I` vanish in `K ⊗[O] A[I/ϖ]` if
`ϖ` is zero in `K` (`Ideal.one_tmul_algebraMap_affineBlowup_eq_zero`).

## References

* AxiomMath/MMP, revision `53e5ba1a99cff54a19cae10b910942ef991710e2`,
  `MMP/AlgebraicGeometry/Resolution/BlowupChartCoordinates.lean`, lines 144–200,
  for the base-change argument. Here the comparison uses the universal property of the
  affine blowup algebra.
-/

public noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct TauCeti.Localization

namespace Ideal

section

variable {R A S T : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring S] [CommSemiring T]
  [Algebra R A] [Algebra R S] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
  (I : Ideal R) (a : R) [IsLocalization.Away a S] [IsLocalization.Away (algebraMap R A a) T]

local notation "B" => (affineBlowup I a S)
local notation "J" => (I.map (algebraMap R A))
local notation "C" => (affineBlowup J (algebraMap R A a) T)

private theorem map_affineBlowup_le_span :
    I.map (algebraMap R C) ≤ span {algebraMap R C a} := by
  rw [Ideal.map_le_iff_le_comap]
  intro r hr
  have hr' := mem_map_of_mem (algebraMap R A) hr
  refine mem_span_singleton'.mpr ⟨⟨divBy (algebraMap R A r) (algebraMap R A a),
    divBy_mem_affineBlowup hr'⟩, ?_⟩
  rw [IsScalarTower.algebraMap_apply R A C, IsScalarTower.algebraMap_apply R A C]
  rw [mul_comm]
  exact algebraMap_mul_algHom_divBy (AlgHom.id A C) hr'

/-- The canonical map between blowup charts induced by an extension of the base ring. -/
def affineBlowupMap : B →ₐ[R] C :=
  affineBlowupLift I a S (map_affineBlowup_le_span (A := A) (T := T) I a)
    (by simpa only [IsScalarTower.algebraMap_apply R A C] using
      (isRegular_algebraMap_affineBlowup (I := J) (a := algebraMap R A a) (S := T)).left)

@[simp]
theorem affineBlowupMap_divBy {r : R} (hr : r ∈ I) :
    affineBlowupMap (A := A) (S := S) (T := T) I a
      (⟨divBy r a, divBy_mem_affineBlowup hr⟩ : B) =
    ⟨divBy (algebraMap R A r) (algebraMap R A a), divBy_mem_affineBlowup
      (Ideal.mem_map_of_mem (algebraMap R A) hr)⟩ := by
  have hm := algebraMap_mul_algHom_divBy
    (affineBlowupMap (A := A) (S := S) (T := T) I a) hr
  rw [IsScalarTower.algebraMap_apply R A C, IsScalarTower.algebraMap_apply R A C] at hm
  apply (isRegular_algebraMap_affineBlowup (I := J) (a := algebraMap R A a) (S := T)).left
  exact hm.trans (algebraMap_mul_algHom_divBy (AlgHom.id A C)
    (Ideal.mem_map_of_mem (algebraMap R A) hr)).symm

/-- The natural comparison from the base-changed ring of a blowup chart to the corresponding
chart of the base-changed centre. -/
def affineBlowupTensorHom : A ⊗[R] B →ₐ[A] C :=
  productLeftAlgHom (Algebra.ofId A C) (affineBlowupMap (A := A) (S := S) (T := T) I a)

@[simp]
theorem affineBlowupTensorHom_tmul (x : A) (b : B) :
    affineBlowupTensorHom (A := A) (S := S) (T := T) I a (x ⊗ₜ[R] b) =
      algebraMap A C x * affineBlowupMap (A := A) (S := S) (T := T) I a b :=
  lift_tmul _ _ (fun _ _ => Commute.all _ _) _ _

private theorem map_tensor_le_span :
    Ideal.map (algebraMap A (A ⊗[R] B)) J ≤ span {algebraMap A (A ⊗[R] B) (algebraMap R A a)} := by
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R A (A ⊗[R] B), Ideal.map_le_iff_le_comap]
  intro r hr
  have hm := algebraMap_mul_algHom_divBy (includeRight : B →ₐ[R] A ⊗[R] B) hr
  rw [IsScalarTower.algebraMap_apply R A (A ⊗[R] B)] at hm
  apply Ideal.mem_span_singleton'.mpr
  exact ⟨_, (mul_comm _ _).trans (hm.trans (IsScalarTower.algebraMap_apply R A _ r))⟩

/-- The comparison is invertible when the chart denominator acts injectively in the tensor
product. -/
def affineBlowupTensorEquiv
    (hreg : IsLeftRegular (algebraMap A (A ⊗[R] B) (algebraMap R A a))) :
    A ⊗[R] B ≃ₐ[A] C := by
  let g : C →ₐ[A] A ⊗[R] B := affineBlowupLift J (algebraMap R A a) T
    (map_tensor_le_span (A := A) (S := S) I a) hreg
  refine AlgEquiv.ofAlgHom (affineBlowupTensorHom I a) g ?_ ?_
  · exact affineBlowup_algHom_ext isRegular_algebraMap_affineBlowup.left
  · have hg : (g.restrictScalars R).comp (affineBlowupMap (A := A) (S := S) (T := T) I a) =
        (includeRight : B →ₐ[R] A ⊗[R] B) :=
      affineBlowup_algHom_ext (by simpa only [IsScalarTower.algebraMap_apply R A (A ⊗[R] B)]
        using hreg)
    refine Algebra.TensorProduct.ext' fun x b => ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply, affineBlowupTensorHom_tmul,
      map_mul, g.commutes]
    have hb : g (affineBlowupMap (T := T) I a b) = (1 : A) ⊗ₜ[R] b := by
      simpa only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, includeRight_apply] using
        DFunLike.congr_fun hg b
    simp [hb, tmul_mul_tmul]

@[simp]
theorem affineBlowupTensorEquiv_apply
    (hreg : IsLeftRegular (algebraMap A (A ⊗[R] B) (algebraMap R A a))) (x : A ⊗[R] B) :
    affineBlowupTensorEquiv (A := A) (S := S) (T := T) I a hreg x =
      affineBlowupTensorHom (A := A) (S := S) (T := T) I a x := by
  simp only [affineBlowupTensorEquiv, AlgEquiv.ofAlgHom_apply]

/-- The inverse base-change comparison sends the fraction of an extended generator to the
original chart fraction included in the tensor product. -/
@[simp]
theorem affineBlowupTensorEquiv_symm_divBy
    (hreg : IsLeftRegular (algebraMap A (A ⊗[R] B) (algebraMap R A a)))
    {r : R} (hr : r ∈ I) :
    (affineBlowupTensorEquiv (A := A) (S := S) (T := T) I a hreg).symm
      ⟨divBy (algebraMap R A r) (algebraMap R A a),
        divBy_mem_affineBlowup (Ideal.mem_map_of_mem (algebraMap R A) hr)⟩ =
      (1 : A) ⊗ₜ[R] (⟨divBy r a, divBy_mem_affineBlowup hr⟩ : B) := by
  rw [AlgEquiv.symm_apply_eq]
  simp [hr]

/-- Under flat base change the chart denominator remains regular in the tensor product of the
affine blowup algebra. -/
theorem isLeftRegular_algebraMap_tensorProduct_affineBlowup [Module.Flat R A] :
    IsLeftRegular (algebraMap A (A ⊗[R] B) (algebraMap R A a)) := by
  rw [isLeftRegular_iff, isSMulRegular_algebraMap_iff]
  have hreg : IsSMulRegular B a := (isSMulRegular_algebraMap_iff B).mp
    isRegular_algebraMap_affineBlowup.left.isSMulRegular
  exact hreg.of_flat_of_isBaseChange (TensorProduct.isBaseChange R B A)

end

section Base

variable {O A S : Type*} [CommRing O] {ϖ : O} [CommRing A] [Algebra O A] {I : Ideal A}
  [CommRing S] [Algebra A S] [Algebra O S] [IsScalarTower O A S]
  [IsLocalization.Away (algebraMap O A ϖ) S]

/-- **Inverting `ϖ` undoes the blowup.** If `ϖ` is an element of a base ring `O` of `A` and is
invertible in an `O`-algebra `K`, the base change of `A → A[I/ϖ]` to `K` is an isomorphism. -/
theorem baseChange_affineBlowup_bijective (K : Type*) [CommRing K] [Algebra O K]
    (hϖ : algebraMap O A ϖ ∈ I) (hK : IsUnit (algebraMap O K ϖ)) :
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id K K)
      (IsScalarTower.toAlgHom O A (I.affineBlowup (algebraMap O A ϖ) S))) := by
  refine ⟨?_, fun y ↦ ?_⟩
  · -- `ϖ` is invertible in `K ⊗ A`, so `A → K ⊗ A` extends to `A[I/ϖ]`; this gives a left inverse.
    let _ : Algebra A (K ⊗[O] A) := Algebra.TensorProduct.rightAlgebra
    have : IsScalarTower O A (K ⊗[O] A) :=
      .of_algebraMap_eq fun r ↦ ((includeRight : A →ₐ[O] K ⊗[O] A).commutes r).symm
    have hu : IsUnit (algebraMap A (K ⊗[O] A) (algebraMap O A ϖ)) := by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply O K (K ⊗[O] A)]
      exact hK.map _
    let l : I.affineBlowup (algebraMap O A ϖ) S →ₐ[A] K ⊗[O] A :=
      affineBlowupLift I _ S (by rw [span_singleton_eq_top.mpr hu]; exact le_top) hu.isRegular.left
    refine Function.LeftInverse.injective
      (g := productLeftAlgHom (Algebra.ofId K (K ⊗[O] A)) (l.restrictScalars O)) fun z ↦ ?_
    induction z with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul k x =>
      have hl : l (algebraMap A _ x) = 1 ⊗ₜ x := l.commutes x
      simp [hl, Algebra.ofId_apply]
  · induction y with
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ _ _⟩
    | tmul k b =>
      obtain ⟨n, x, -, hx⟩ := exists_pow_smul_eq_algebraMap_affineBlowup hϖ b
      obtain ⟨u, hu⟩ := hK.pow n
      refine ⟨(↑u⁻¹ * k) ⊗ₜ x, ?_⟩
      have hk : k = ϖ ^ n • (↑u⁻¹ * k) := by
        rw [Algebra.smul_def, map_pow, ← hu, Units.mul_inv_cancel_left]
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.toAlgHom_apply, ← hx,
        ← TensorProduct.smul_tmul, ← hk]

/-- The elements of `I` vanish in the base change of `A[I/ϖ]` to an `O`-algebra in which `ϖ` is
zero. -/
theorem one_tmul_algebraMap_affineBlowup_eq_zero {κ : Type*} [CommRing κ] [Algebra O κ]
    (h0 : algebraMap O κ ϖ = 0) {x : A}
    (hx : x ∈ I) :
    (1 : κ) ⊗ₜ[O] algebraMap A (I.affineBlowup (algebraMap O A ϖ) S) x = 0 := by
  obtain ⟨y, hy⟩ := exists_smul_eq_algebraMap_affineBlowup (ϖ := ϖ) (S := S) hx
  rw [← hy]
  exact TensorProduct.one_tmul_smul_eq_zero_of_algebraMap_eq_zero κ h0 y

end Base

end Ideal
