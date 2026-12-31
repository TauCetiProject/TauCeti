/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Filtration.ReesModule
public import TauCeti.Algebra.Polynomial.Module.TensorProduct

/-!
# Tensor presentation of the adic Rees module

The inclusion of the Rees algebra into the polynomial ring need not stay injective after
tensoring with a module. Its image in polynomial coordinates is exactly the Rees module of
the adic filtration. This computes the affine comparison used to construct the Rees sheaf
in the proof of formal functions (Stacks Project, Lemma 30.20.1, Tag 02O8).

We use Mathlib's degree bound for generators of a stable filtration
`Ideal.Filtration.submodule_eq_span_le_iff_stable_ge` at degree zero.
-/

public section

open Polynomial PolynomialModule TensorProduct

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]

/-- The constant vectors generate the adic Rees module over the Rees algebra. -/
theorem submodule_stableFiltration_top_eq_span :
    (I.stableFiltration (⊤ : Submodule R M)).submodule =
      Submodule.span (reesAlgebra I) (Set.range (single R 0 : M → PolynomialModule R M)) := by
  have h := ((I.stableFiltration (⊤ : Submodule R M)).submodule_eq_span_le_iff_stable_ge 0).mpr
    (fun n _ ↦ by rw [stableFiltration_N, stableFiltration_N, ← Submodule.mul_smul, pow_succ'])
  simpa [stableFiltration_N] using h

/-- Tensoring the inclusion of the Rees algebra with `M` has image `⨁ n, Iⁿ M` in
polynomial coordinates, without a flatness assumption on `M`. -/
theorem map_range_rTensor_reesAlgebra_val :
    (LinearMap.range ((reesAlgebra I).val.toLinearMap.rTensor M)).map
      ((polynomialTensorProductLEquivPolynomialModule R M).restrictScalars R).toLinearMap =
      (I.stableFiltration (⊤ : Submodule R M)).submodule.restrictScalars R := by
  have h : ((polynomialTensorProductLEquivPolynomialModule R M).restrictScalars R).toLinearMap ∘ₗ
      (reesAlgebra I).val.toLinearMap.rTensor M =
      ((lsingle R (M := M) 0).liftBaseChange (reesAlgebra I)).restrictScalars R := by
    ext p m : 3
    simp [Subalgebra.smul_def, coe_lsingle]
  rw [← LinearMap.range_comp, h, LinearMap.range_restrictScalars, LinearMap.range_liftBaseChange,
    submodule_stableFiltration_top_eq_span, LinearMap.coe_range, coe_lsingle]

end Ideal
