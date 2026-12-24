/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ideal.Reduction
public import TauCeti.RingTheory.WittVector.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.ReductionMod

/-!
# Reduction of tensor products with Witt ideals

Let `B` and `A` be rings of characteristic `p` with surjective Frobenius (for instance perfect
rings), `I` a radical ideal of `B`, and suppose that `W(A)` is a `W(B)`-algebra. For a
`W(B)`-algebra `Λ`, the zeroth coordinates on both factors give a `Λ`-linear map
`(Λ ⊗ W(I)) ⊗ W(A) → (Λ ⊗ I) ⊗ A`. Both coordinates are reductions modulo `p`, so by
`TauCeti.IsSMulReductionMod.tensorMap` it is a reduction modulo `p` as well. The primitive period
comparison uses it to reduce period coefficients built from Witt ideals to coefficients over the
residue rings.

* `WittVector.idealTensorConstantCoeff`: the simultaneous zeroth coordinates.
* `WittVector.idealTensorConstantCoeff_tmul`: its value on pure tensors.
* `WittVector.isSMulReductionMod_idealTensorConstantCoeff`: it is a reduction modulo `p`.

## Provenance

Adapted from `New.Variety.exists_isReductionMod_tensor_wittOfMaxIdeal` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

open TensorProduct LinearMap

namespace WittVector

open TauCeti

variable {p : ℕ} [Fact p.Prime]
  {B A Λ : Type*} [CommRing B] [CommRing A] [CommRing Λ]

local notation "W" => WittVector p B

variable [Algebra (WittVector p B) B] [Algebra (WittVector p B) A]
  [Algebra (WittVector p B) Λ] [Algebra (WittVector p B) (WittVector p A)]

open TensorProduct.AlgebraTensorModule in
/-- Simultaneous zeroth-coordinate reduction on a Witt ideal tensored with Witt vectors. -/
noncomputable def idealTensorConstantCoeff (I : Ideal B)
    (hB : algebraMap W B = constantCoeff)
    (hA : ∀ (a : W) (x : WittVector p A), (a • x).coeff 0 = a • x.coeff 0) :
    (Λ ⊗[W] ideal p I) ⊗[W] WittVector p A →ₗ[Λ] (Λ ⊗[W] I) ⊗[W] A :=
  AlgebraTensorModule.rTensor W A ((idealConstantCoeffLinearMap p I hB).baseChange Λ) ∘ₗ
    AlgebraTensorModule.lTensor Λ (Λ ⊗[W] ideal p I) (constantCoeffLinearMap p hA)

/-- On a tensor of a Witt-ideal coefficient and a Witt vector, reduce each factor. -/
@[simp]
theorem idealTensorConstantCoeff_tmul (I : Ideal B) (hB : algebraMap W B = constantCoeff)
    (hA : ∀ (a : W) (x : WittVector p A), (a • x).coeff 0 = a • x.coeff 0)
    (v : Λ ⊗[W] ideal p I) (x : WittVector p A) :
    idealTensorConstantCoeff I hB hA (v ⊗ₜ[W] x) =
      ((idealConstantCoeffLinearMap p I hB).baseChange Λ) v ⊗ₜ[W] x.coeff 0 := by
  rw [idealTensorConstantCoeff, LinearMap.comp_apply, AlgebraTensorModule.lTensor_tmul,
    AlgebraTensorModule.rTensor_tmul, constantCoeffLinearMap_apply]

/-- Let `B` and `A` have characteristic `p` and surjective Frobenius (for instance, be perfect).
For a radical ideal `I` of `B`, the simultaneous zeroth coordinates are a reduction modulo `p`. -/
theorem isSMulReductionMod_idealTensorConstantCoeff [CharP B p] [CharP A p]
    (hfrobB : Function.Surjective (_root_.frobenius B p))
    (hfrobA : Function.Surjective (_root_.frobenius A p)) (I : Ideal B)
    (hI : I.IsRadical) (hB : algebraMap W B = constantCoeff)
    (hA : ∀ (a : W) (x : WittVector p A), (a • x).coeff 0 = a • x.coeff 0) :
    IsSMulReductionMod (p : Λ) (idealTensorConstantCoeff (Λ := Λ) I hB hA) := by
  have h :=
    ((isSMulReductionMod_idealConstantCoeffLinearMap p hfrobB hI hB).lTensor (N := Λ)).tensorMap
      (isSMulReductionMod_constantCoeffLinearMap p hA hfrobA)
  have hf : ⇑(idealTensorConstantCoeff (Λ := Λ) I hB hA) =
      TensorProduct.map ((idealConstantCoeffLinearMap p I hB).lTensor Λ)
        (constantCoeffLinearMap p hA) := by
    -- `idealTensorConstantCoeff` is the composite of the two coordinate maps, with `baseChange`
    -- the left tensor product as underlying linear map.
    rw [← LinearMap.rTensor_comp_lTensor]
    rfl
  rw [hf]
  simpa only [isSMulReductionMod_iff, Nat.cast_smul_eq_nsmul] using h

end WittVector
