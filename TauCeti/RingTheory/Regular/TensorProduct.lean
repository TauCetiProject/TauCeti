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
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Regularity on tensor products from flatness modulo a scalar

The main result `IsSMulRegular.tensorProduct_of_flat_quotient` is a `Tor₁`-balancing criterion
requiring no Noetherian, local, or finiteness hypotheses: if `O` is the quotient of `R` by `(r)`,
`M'` is the reduction of `M` modulo `r` and is flat over `O`, and both `M` and `L` have no
`r`-torsion, then `L ⊗[R] M` has no `r`-torsion.

## Main results

* `IsSMulRegular.tensorProduct_of_flat_quotient`: if `M / r M` is flat over `R / r R` and `r` is
  regular on `M` and `L`, then `r` is regular on `L ⊗[R] M`.
* `IsSMulRegular.tensorProduct_of_flat_quotSMulTop`: the specialization to `R ⧸ Ideal.span {r}`
  and `QuotSMulTop r M`.

## Attribution

Adapted from `New.Variety.isSMulRegular_tensor_of_flat_mod` in
`src/Lib/PadicComparison/Descent/TestCategory.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open TensorProduct
open scoped Pointwise

section FlatModRegular

variable {R M L : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L]

/-- **Regularity on tensor products from flatness modulo a scalar.** Let `O` be the quotient of `R`
by `(r)` and `M'` the reduction of `M` modulo `r`, with `M'` flat over `O`. If `r` is regular on
both `M` and `L`, then `r` is regular on `L ⊗[R] M`. -/
theorem IsSMulRegular.tensorProduct_of_flat_quotient {O M' : Type*} [CommRing O] [Algebra R O]
    [AddCommGroup M'] [Module R M'] [Module O M'] [IsScalarTower R O M'] [Module.Flat O M']
    {r : R} {f : M →ₗ[R] M'}
    (hO_exact : Function.Exact (r • · : R → R) (algebraMap R O))
    (hO_surj : Function.Surjective (algebraMap R O))
    (hf_exact : Function.Exact (r • ·) f) (hf_surj : Function.Surjective f)
    (hM : IsSMulRegular M r) (hL : IsSMulRegular L r) :
    IsSMulRegular (L ⊗[R] M) r := by
  -- Present `L` as a quotient of a flat (in fact free) module `F` and balance `Tor₁`.
  suffices ∀ {F : Type _} [AddCommGroup F] [Module R F] [Module.Flat R F]
      (π : F →ₗ[R] L), Function.Surjective π → IsSMulRegular (L ⊗[R] M) r from
    this (Finsupp.linearCombination R id) (Finsupp.linearCombination_id_surjective R L)
  intro F _ _ _ π hπ
  let ι : LinearMap.ker π →ₗ[R] F := (LinearMap.ker π).subtype
  have h_exact : Function.Exact ι π := LinearMap.exact_subtype_ker_map π
  -- Since `O = R / r R` and `L` has no `r`-torsion, `Tor₁(O, L) = 0`.
  have hO_exact' : Function.Exact (DistribSMul.toLinearMap R R r) (Algebra.linearMap R O) :=
    fun x ↦ by simpa [Set.mem_range, Algebra.coe_linearMap, DistribSMul.toLinearMap_apply]
      using hO_exact x
  have hO_surj' : Function.Surjective (Algebra.linearMap R O) := by
    simpa [Algebra.coe_linearMap] using hO_surj
  have hf_exact' : Function.Exact (DistribSMul.toLinearMap R M r) f :=
    fun x ↦ by simpa [Set.mem_range, DistribSMul.toLinearMap_apply] using hf_exact x
  have hL_reg : Function.Injective ((DistribSMul.toLinearMap R R r).rTensor L) := by
    rw [LinearMap.rTensor_smul_action]
    exact hL.lTensor R
  have hO_inj : Function.Injective (ι.lTensor O) :=
    lTensor_injective_of_exact_of_exact_of_rTensor_injective hO_exact' hO_surj' h_exact hπ hL_reg
      (Module.Flat.lTensor_preserves_injective_linearMap ι (LinearMap.ker π).injective_subtype)
  -- Since `M' ⊗[R] – ≃ M' ⊗[O] (O ⊗[R] –)` and `M'` is flat over `O`, `Tor₁(M', L) = 0`.
  have hM'_inj : Function.Injective (ι.lTensor M') :=
    (ι.injective_lTensor_baseChange_iff O M').mp
      (Module.Flat.lTensor_preserves_injective_linearMap (ι.baseChange O) hO_inj)
  -- Balance `Tor₁(M', L) = 0` against `0 → M → M → M' → 0` and the flat presentation of `L`.
  have h_smul_inj : Function.Injective ((DistribSMul.toLinearMap R M r).lTensor L) :=
    lTensor_injective_of_exact_of_exact_of_rTensor_injective h_exact hπ hf_exact' hf_surj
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
