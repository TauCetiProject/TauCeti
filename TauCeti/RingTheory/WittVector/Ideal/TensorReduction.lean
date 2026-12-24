/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ideal.Regular
public import TauCeti.LinearAlgebra.TensorProduct.ReductionMod

/-!
# Reduction of tensor products with Witt ideals

Let `B` be a perfect ring of characteristic `p`, `I` a radical ideal of `B`, and `A` a perfect
ring of characteristic `p` whose Witt vectors are a `W(B)`-algebra. For a `W(B)`-algebra `Λ`, the
zeroth coordinates on both factors give a `Λ`-linear map
`(Λ ⊗ W(I)) ⊗ W(A) → (Λ ⊗ I) ⊗ A`, and it is a reduction modulo `p`. The primitive period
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
  {B A Λ : Type*} [CommRing B] [CommRing A] [CommRing Λ] [CharP B p] [PerfectRing B p]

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

omit [CharP B p] [PerfectRing B p] in
/-- On a tensor of a Witt-ideal coefficient and a Witt vector, reduce each factor. -/
theorem idealTensorConstantCoeff_tmul (I : Ideal B) (hB : algebraMap W B = constantCoeff)
    (hA : ∀ (a : W) (x : WittVector p A), (a • x).coeff 0 = a • x.coeff 0)
    (v : Λ ⊗[W] ideal p I) (x : WittVector p A) :
    idealTensorConstantCoeff I hB hA (v ⊗ₜ[W] x) =
      ((idealConstantCoeffLinearMap p I hB).baseChange Λ) v ⊗ₜ[W] x.coeff 0 := by
  rw [idealTensorConstantCoeff, LinearMap.comp_apply, AlgebraTensorModule.lTensor_tmul,
    AlgebraTensorModule.rTensor_tmul, constantCoeffLinearMap_apply]

/-- If the residue algebra is perfect, the simultaneous zeroth coordinates give a reduction
modulo the prime. -/
theorem isSMulReductionMod_idealTensorConstantCoeff [CharP A p] [PerfectRing A p] (I : Ideal B)
    (hI : I.IsRadical) (hB : algebraMap W B = constantCoeff)
    (hA : ∀ (a : W) (x : WittVector p A), (a • x).coeff 0 = a • x.coeff 0) :
    IsSMulReductionMod (p : Λ) (idealTensorConstantCoeff (Λ := Λ) I hB hA) := by
  have hc := isSMulReductionMod_idealConstantCoeffLinearMap p hI hB
  have hn (x : A) : (p : W) • x = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul A, CharP.cast_eq_zero A p, zero_smul]
  have hb := (hc.lTensor (N := Λ)).rTensor_bijective hn
  have hs := lTensor_constantCoeff_surjective p hA (Λ ⊗[W] ideal p I)
  have he := lTensor_constantCoeff_exact p hA (surjective_frobenius A p) (Λ ⊗[W] ideal p I)
  refine (isSMulReductionMod_iff (p : Λ) _).2 ⟨hb.surjective.comp hs, fun x ↦ ?_⟩
  have hx : idealTensorConstantCoeff (Λ := Λ) I hB hA x = 0 ↔
      (constantCoeffLinearMap p hA).lTensor (Λ ⊗[W] ideal p I) x = 0 := by
    -- `idealTensorConstantCoeff` is the composite of the two coordinate maps, with `baseChange`
    -- the left tensor product as underlying linear map.
    change ((idealConstantCoeffLinearMap p I hB).lTensor Λ).rTensor A
      ((constantCoeffLinearMap p hA).lTensor (Λ ⊗[W] ideal p I) x) = 0 ↔ _
    exact ⟨(injective_iff_map_eq_zero _).1 hb.injective _, fun h ↦ by rw [h, map_zero]⟩
  exact hx.trans (by simpa only [Nat.cast_smul_eq_nsmul, Set.mem_range] using he x)

end WittVector
