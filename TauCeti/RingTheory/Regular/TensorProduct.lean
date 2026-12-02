/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.LocalRing.Module

/-!
# Regularity on tensor products from flatness modulo a scalar

Let `R` be a commutative ring and `r : R`. A surjective `R`-linear map `f : M →ₗ[R] M'` with
kernel `r • M` (i.e. `Function.Exact (r • ·) f`) presents `M'` as the reduction of `M` modulo `r`.
By right exactness of the tensor product, tensoring `f` with any `R`-module `L` preserves this
exactness (`LinearMap.exact_smul_lTensor`, `LinearMap.exact_smul_rTensor`), and when `r`
annihilates `L` the tensored map is bijective (`LinearMap.bijective_lTensor_of_exact_smul`,
`LinearMap.bijective_rTensor_of_exact_smul`).

The main result `IsSMulRegular.tensorProduct_of_flat_quotient` is a `Tor₁`-balancing criterion
requiring no Noetherian, local, or finiteness hypotheses: if `O` is the quotient of `R` by `(r)`,
`M'` is the reduction of `M` modulo `r` and is flat over `O`, and both `M` and `L` have no
`r`-torsion, then `L ⊗[R] M` has no `r`-torsion.

## Main results

* `LinearMap.exact_smul_lTensor`, `LinearMap.exact_smul_rTensor`: tensoring preserves exactness of
  `(r • ·)` followed by a surjective linear map.
* `LinearMap.bijective_lTensor_of_exact_smul`, `LinearMap.bijective_rTensor_of_exact_smul`: a
  reduction modulo `r` becomes bijective after tensoring with a module killed by `r`.
* `IsSMulRegular.tensorProduct_of_flat_quotient`: if `M / r M` is flat over `R / r R` and `r` is
  regular on `M` and `L`, then `r` is regular on `L ⊗[R] M`.
* `IsSMulRegular.tensorProduct_of_flat_quotSMulTop`: the specialization to `R ⧸ Ideal.span {r}`
  and `QuotSMulTop r M`.

## Attribution

Adapted from `New.Variety.IsReductionMod.lTensor`, `New.Variety.IsReductionMod.bijective_rTensor`,
and `New.Variety.isSMulRegular_tensor_of_flat_mod` in
`src/Lib/PadicComparison/Descent/TestCategory.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open TensorProduct
open scoped Pointwise

section ReductionMod

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {r : R}

/-- If `f : M →ₗ[R] M'` is surjective with kernel `r • M`, then `f.lTensor L` has kernel
`r • (L ⊗[R] M)`. -/
theorem LinearMap.exact_smul_lTensor (L : Type*) [AddCommGroup L] [Module R L]
    {f : M →ₗ[R] M'} (hf_exact : Function.Exact (r • ·) f) (hf_surj : Function.Surjective f) :
    Function.Exact (r • · : L ⊗[R] M → L ⊗[R] M) (f.lTensor L) := by
  have h := lTensor_exact L (f := DistribSMul.toLinearMap R M r) hf_exact hf_surj
  rwa [LinearMap.lTensor_smul_action] at h

/-- If `f : M →ₗ[R] M'` is surjective with kernel `r • M`, then `f.rTensor L` has kernel
`r • (M ⊗[R] L)`. -/
theorem LinearMap.exact_smul_rTensor (L : Type*) [AddCommGroup L] [Module R L]
    {f : M →ₗ[R] M'} (hf_exact : Function.Exact (r • ·) f) (hf_surj : Function.Surjective f) :
    Function.Exact (r • · : M ⊗[R] L → M ⊗[R] L) (f.rTensor L) := by
  have h := rTensor_exact L (f := DistribSMul.toLinearMap R M r) hf_exact hf_surj
  rwa [LinearMap.rTensor_smul_action] at h

/-- If `f : M →ₗ[R] M'` is surjective with kernel `r • M` and `r` kills `L`, then `f.lTensor L` is
bijective. -/
theorem LinearMap.bijective_lTensor_of_exact_smul {L : Type*} [AddCommGroup L] [Module R L]
    {f : M →ₗ[R] M'} (hf_exact : Function.Exact (r • ·) f) (hf_surj : Function.Surjective f)
    (hL : ∀ y : L, r • y = 0) : Function.Bijective (f.lTensor L) := by
  have h_exact := f.exact_smul_lTensor L hf_exact hf_surj
  have h_zero : (DistribSMul.toLinearMap R (L ⊗[R] M) r) = 0 :=
    TensorProduct.ext' fun x y ↦ by simp [TensorProduct.smul_tmul', hL]
  exact ⟨(LinearMap.injective_iff_eq_zero_of_exact h_exact).mpr h_zero,
    LinearMap.lTensor_surjective L hf_surj⟩

/-- If `f : M →ₗ[R] M'` is surjective with kernel `r • M` and `r` kills `L`, then `f.rTensor L` is
bijective. -/
theorem LinearMap.bijective_rTensor_of_exact_smul {L : Type*} [AddCommGroup L] [Module R L]
    {f : M →ₗ[R] M'} (hf_exact : Function.Exact (r • ·) f) (hf_surj : Function.Surjective f)
    (hL : ∀ y : L, r • y = 0) : Function.Bijective (f.rTensor L) := by
  have h_exact := f.exact_smul_rTensor L hf_exact hf_surj
  have h_zero : (DistribSMul.toLinearMap R (M ⊗[R] L) r) = 0 :=
    TensorProduct.ext' fun x y ↦ by
      simp [TensorProduct.smul_tmul', TensorProduct.smul_tmul, hL]
  exact ⟨(LinearMap.injective_iff_eq_zero_of_exact h_exact).mpr h_zero,
    LinearMap.rTensor_surjective L hf_surj⟩

end ReductionMod

section FlatModRegular

universe u

variable {R M L : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L]

/-- **Regularity on tensor products from flatness modulo a scalar.** Let `O` be the quotient of `R`
by `(r)` and `M'` the reduction of `M` modulo `r`, with `M'` flat over `O`. If `r` is regular on
both `M` and `L`, then `r` is regular on `L ⊗[R] M`. -/
theorem IsSMulRegular.tensorProduct_of_flat_quotient {O M' : Type u} [CommRing O] [Algebra R O]
    [AddCommGroup M'] [Module R M'] [Module O M'] [IsScalarTower R O M'] [Module.Flat O M']
    {r : R} {f : M →ₗ[R] M'}
    (hO_exact : Function.Exact (r • · : R → R) (algebraMap R O))
    (hO_surj : Function.Surjective (algebraMap R O))
    (hf_exact : Function.Exact (r • ·) f) (hf_surj : Function.Surjective f)
    (hM : IsSMulRegular M r) (hL : IsSMulRegular L r) :
    IsSMulRegular (L ⊗[R] M) r := by
  -- Present `L` as a quotient of a flat (in fact free) module `F` and balance `Tor₁`.
  suffices ∀ {F : Type u} [AddCommGroup F] [Module R F] [Module.Flat R F]
      (π : F →ₗ[R] L), Function.Surjective π → IsSMulRegular (L ⊗[R] M) r from
    this (Finsupp.linearCombination R id) (Finsupp.linearCombination_id_surjective R L)
  intro F _ _ _ π hπ
  let ι : LinearMap.ker π →ₗ[R] F := (LinearMap.ker π).subtype
  have h_exact : Function.Exact ι π := LinearMap.exact_subtype_ker_map π
  -- Since `O = R / r R` and `L` has no `r`-torsion, `Tor₁(O, L) = 0`.
  have hO_exact' : Function.Exact (DistribSMul.toLinearMap R R r) (Algebra.linearMap R O) :=
    hO_exact
  have hL_reg : Function.Injective ((DistribSMul.toLinearMap R R r).rTensor L) := by
    rw [LinearMap.rTensor_smul_action]
    exact hL.lTensor R
  have hO_inj : Function.Injective (ι.lTensor O) :=
    lTensor_injective_of_exact_of_exact_of_rTensor_injective hO_exact' hO_surj h_exact hπ hL_reg
      (Module.Flat.lTensor_preserves_injective_linearMap ι (LinearMap.ker π).injective_subtype)
  -- Since `M' ⊗[R] – ≃ M' ⊗[O] (O ⊗[R] –)` and `M'` is flat over `O`, `Tor₁(M', L) = 0`.
  have hM'_inj : Function.Injective (ι.lTensor M') := by
    have h_comp : Function.Injective
        ((AlgebraTensorModule.cancelBaseChange R O O M' _).toLinearMap ∘ₗ
          AlgebraTensorModule.lTensor O M' (AlgebraTensorModule.lTensor O O ι)) :=
      (AlgebraTensorModule.cancelBaseChange R O O M' _).injective.comp
        (Module.Flat.lTensor_preserves_injective_linearMap (ι.baseChange O) hO_inj)
    rwa [← AlgebraTensorModule.lTensor_comp_cancelBaseChange, LinearMap.coe_comp,
      LinearEquiv.coe_coe, EquivLike.injective_comp] at h_comp
  -- Balance `Tor₁(M', L) = 0` against `0 → M → M → M' → 0` and the flat presentation of `L`.
  have h_smul_inj : Function.Injective ((DistribSMul.toLinearMap R M r).lTensor L) :=
    lTensor_injective_of_exact_of_exact_of_rTensor_injective h_exact hπ hf_exact hf_surj
      ((LinearMap.lTensor_inj_iff_rTensor_inj M' ι).mp hM'_inj)
      (Module.Flat.lTensor_preserves_injective_linearMap _ hM)
  rwa [LinearMap.lTensor_smul_action] at h_smul_inj

/-- Specialization of `IsSMulRegular.tensorProduct_of_flat_quotient` to `R ⧸ Ideal.span {r}` and
`QuotSMulTop r M`. -/
theorem IsSMulRegular.tensorProduct_of_flat_quotSMulTop {r : R}
    [Module.Flat (R ⧸ Ideal.span {r}) (QuotSMulTop r M)]
    (hM : IsSMulRegular M r) (hL : IsSMulRegular L r) :
    IsSMulRegular (L ⊗[R] M) r := by
  have hO_exact : Function.Exact (r • · : R → R) (algebraMap R (R ⧸ Ideal.span {r})) := by
    intro x
    rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      dvd_def]
    simp [eq_comm]
  have hf_exact : Function.Exact (r • · : M → M) (r • ⊤ : Submodule R M).mkQ := by
    intro x
    simp [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
  exact hM.tensorProduct_of_flat_quotient (O := R ⧸ Ideal.span {r})
    hO_exact Ideal.Quotient.mk_surjective hf_exact (Submodule.mkQ_surjective _) hL

end FlatModRegular
