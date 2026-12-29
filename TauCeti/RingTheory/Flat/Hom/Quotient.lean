/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Quotient.SMulTop
import TauCeti.RingTheory.Flat.Hom

/-!
# Lifting linear maps into the reductions of a flat tensor product

Let `M` be a finitely presented module over a commutative ring `R`, `X` an `R`-module and
`J ≤ I` ideals of `R`. Suppose that for every linear map `φ : M → X ⧸ J X` the reduction of `φ`
modulo `I` lifts to a linear map `M → X`. Then the same holds with `X` replaced by `P ⊗[R] X`, for
every flat `R`-module `P` (`TensorProduct.exists_mkQ_comp_eq_factor_comp`). Indeed a linear map
`M → P ⊗[R] (X ⧸ J X)` is a finite sum of maps `m ↦ p ⊗ f m`
(`TensorProduct.lTensorHomToHomLTensor_bijective`).
-/

public section

open Submodule

namespace TensorProduct

variable {R : Type*} [CommRing R] {M P X : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] [AddCommGroup X] [Module R X]

/-- If the reductions modulo `I` of linear maps `M → X ⧸ J X` lift to `X`, then so do those of
linear maps `M → (P ⊗ X) ⧸ J (P ⊗ X)` to `P ⊗ X`, for `P` flat and `M` finitely presented. -/
theorem exists_mkQ_comp_eq_factor_comp [Module.FinitePresentation R M] [Module.Flat R P]
    {I J : Ideal R} (h : J ≤ I)
    (hX : ∀ φ : M →ₗ[R] X ⧸ (J • ⊤ : Submodule R X),
      ∃ ψ : M →ₗ[R] X, mkQ _ ∘ₗ ψ = factor (smul_mono_left h) ∘ₗ φ)
    (φ : M →ₗ[R] (P ⊗[R] X) ⧸ (J • ⊤ : Submodule R (P ⊗[R] X))) :
    ∃ ψ : M →ₗ[R] P ⊗[R] X, mkQ (I • ⊤) ∘ₗ ψ = factor (smul_mono_left h) ∘ₗ φ := by
  -- By flatness, `φ` comes from an element `t` of `P ⊗ Hom(M, X ⧸ J X)`.
  obtain ⟨t, ht⟩ := (lTensorHomToHomLTensor_bijective M P (X ⧸ (J • ⊤ : Submodule R X))).2
    ((tensorQuotSMulTopEquiv P X J).symm.toLinearMap ∘ₗ φ)
  have hφ : φ = (tensorQuotSMulTopEquiv P X J).toLinearMap ∘ₗ
      lTensorHomToHomLTensor (RingHom.id R) M P _ t := by
    rw [ht]
    exact LinearMap.ext fun m ↦ by simp
  subst hφ
  clear ht
  induction t with
  | tmul p f =>
    obtain ⟨g, hg⟩ := hX f
    refine ⟨TensorProduct.mk R P X p ∘ₗ g, LinearMap.ext fun m ↦ ?_⟩
    have hm := (factor_tensorQuotSMulTopEquiv h (p ⊗ₜ[R] f m)).symm
    rw [LinearMap.lTensor_tmul] at hm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, lTensorHomToHomLTensor_apply,
      TensorProduct.mk_apply, mkQ_apply]
    rw [← tensorQuotSMulTopEquiv_tmul_mk]
    exact (congrArg (fun y ↦ tensorQuotSMulTopEquiv P X I (p ⊗ₜ y))
      (LinearMap.congr_fun hg m)).trans hm
  | add s t hs ht =>
    obtain ⟨f, hf⟩ := hs
    obtain ⟨g, hg⟩ := ht
    exact ⟨f + g, by simp only [LinearMap.comp_add, map_add, hf, hg]⟩

end TensorProduct
