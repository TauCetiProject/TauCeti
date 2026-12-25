/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.TensorProduct
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
import TauCeti.Algebra.CharP.LinearMaps
import TauCeti.RingTheory.Derivation.Leibniz

/-!
# `p`-curvature of tensor product connections

For Kähler-valued connections `c₁ : ModuleConnection (KaehlerDifferential.D R A) M` and
`c₂ : ModuleConnection (KaehlerDifferential.D R A) N`, this file proves Katz's tensor-product
`p`-curvature formula:
`(c₁.tensor c₂).pCurvature p D = (c₁.pCurvature p D).rTensor N + (c₂.pCurvature p D).lTensor M`.
It follows from `TauCeti.ModuleConnection.evalDerivation_tensor_tmul` and the characteristic-`p`
Leibniz rule `Module.End.pow_apply_of_leibniz_of_nsmul_eq_zero`.

## Main results

* `TauCeti.ModuleConnection.pCurvature_tensor_tmul`, `TauCeti.ModuleConnection.pCurvature_tensor`:
  Katz's tensor-product `p`-curvature law ([Kat72, Remark 6.0.1]):
  `ψ_{p, M ⊗ N}(D) = ψ_{p, M}(D) ⊗ id_N + id_M ⊗ ψ_{p, N}(D)`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), Remark 6.0.1.
-/

public section

open TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- **Katz's tensor-product `p`-curvature formula** ([Kat72, Remark 6.0.1]) on pure tensors:
`ψ_{p, M ⊗ N}(D)(m ⊗ n) = ψ_{p, M}(D)(m) ⊗ n + m ⊗ ψ_{p, N}(D)(n)`. -/
theorem pCurvature_tensor_tmul (c₁ : ModuleConnection (KaehlerDifferential.D R A) M)
    (c₂ : ModuleConnection (KaehlerDifferential.D R A) N) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) (m : M) (n : N) :
    (c₁.tensor c₂).pCurvature p D (m ⊗ₜ[A] n) =
      c₁.pCurvature p D m ⊗ₜ[A] n + m ⊗ₜ[A] c₂.pCurvature p D n := by
  obtain _ | ⟨hp⟩ := ‹ExpChar A p›
  · simp
  · have : CharP A p := (expChar_prime_iff A hp).mp ‹ExpChar A p›
    have : Fact p.Prime := ⟨hp⟩
    have hpow := Module.End.pow_apply_of_leibniz_of_nsmul_eq_zero (B := (· ⊗ₜ[A] ·))
      (evalDerivation_tensor_tmul c₁ c₂ D)
      (fun _ ↦ Module.nsmul_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero A p) _) m n
    rw [pCurvature_apply, hpow, evalDerivation_tensor_tmul,
      pCurvature_apply, pCurvature_apply, sub_tmul, tmul_sub]
    abel

/-- **Katz's tensor-product `p`-curvature formula** ([Kat72, Remark 6.0.1]) as an `A`-linear
endomorphism identity: `ψ_{p, M ⊗ N}(D) = ψ_{p, M}(D) ⊗ id_N + id_M ⊗ ψ_{p, N}(D)`. -/
@[simp]
theorem pCurvature_tensor (c₁ : ModuleConnection (KaehlerDifferential.D R A) M)
    (c₂ : ModuleConnection (KaehlerDifferential.D R A) N) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) :
    (c₁.tensor c₂).pCurvature p D =
      (c₁.pCurvature p D).rTensor N + (c₂.pCurvature p D).lTensor M := by
  refine TensorProduct.ext' fun m n ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    pCurvature_tensor_tmul]

end TauCeti.ModuleConnection
