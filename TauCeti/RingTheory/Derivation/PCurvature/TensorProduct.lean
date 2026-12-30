/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.TensorProduct
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
import TauCeti.RingTheory.Derivation.Leibniz

/-!
# The `p`-curvature of tensor product connections

The `p`-curvature is compatible with tensor products of modules with connection: for connections
`∇` on `M` and `∇'` on `N`, and a derivation `D`, the `p`-curvature of the tensor product is
`ψ(D) = ψ_M(D) ⊗ 1 + 1 ⊗ ψ_N(D)` (`TauCeti.ModuleConnection.pCurvature_tensor`).

The covariant derivative of the tensor product satisfies the Leibniz rule
`∇_D (m ⊗ n) = ∇_D m ⊗ n + m ⊗ ∇'_D n` (`TauCeti.ModuleConnection.evalDerivation_tensor_tmul`),
so its `p`-th power expands binomially, and in characteristic `p` only the two extreme terms
survive.

The `p`-curvatures of Hom and dual connections are in
`TauCeti.RingTheory.Derivation.PCurvature.Hom`.

## Main results

* `TauCeti.ModuleConnection.pCurvature_tensor_tmul`, `TauCeti.ModuleConnection.pCurvature_tensor`:
  the `p`-curvature of a tensor product.
* `TauCeti.ModuleConnection.pCurvature_tensor_eq_rTensor_of_eq_zero`,
  `TauCeti.ModuleConnection.pCurvature_tensor_eq_lTensor_of_eq_zero`,
  `TauCeti.ModuleConnection.pCurvature_tensor_eq_zero`: simplification when one or both factors
  have vanishing `p`-curvature.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS 39 (1970),
  §5 and (1.1). <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- **The `p`-curvature of a tensor product** on pure tensors:
`ψ(D)(m ⊗ n) = ψ_M(D) m ⊗ n + m ⊗ ψ_N(D) n`. -/
theorem pCurvature_tensor_tmul (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (c' : ModuleConnection (KaehlerDifferential.D R A) N) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) (m : M) (n : N) :
    (c.tensor c').pCurvature p D (m ⊗ₜ n) =
      c.pCurvature p D m ⊗ₜ n + m ⊗ₜ c'.pCurvature p D n := by
  have hpow : ((c.tensor c').evalDerivation D ^ p) (m ⊗ₜ n) =
      (c.evalDerivation D ^ p) m ⊗ₜ n + m ⊗ₜ (c'.evalDerivation D ^ p) n := by
    rcases expChar_is_prime_or_one A p with hp | rfl
    · have : Fact p.Prime := ⟨hp⟩
      have : CharP A p := (expChar_prime_iff A hp).mp ‹ExpChar A p›
      -- In characteristic `p` only the extreme terms of the binomial expansion survive.
      exact Module.End.pow_apply_of_leibniz_of_nsmul_eq_zero (B := (· ⊗ₜ ·))
        (evalDerivation_tensor_tmul c c' D)
        (Module.nsmul_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero A p)) m n
    · simp
  rw [pCurvature_apply, hpow, evalDerivation_tensor_tmul, pCurvature_apply, pCurvature_apply,
    sub_tmul, tmul_sub]
  abel

/-- **The `p`-curvature of a tensor product** is `ψ_M(D) ⊗ 1 + 1 ⊗ ψ_N(D)`. -/
@[simp]
theorem pCurvature_tensor (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (c' : ModuleConnection (KaehlerDifferential.D R A) N) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) :
    (c.tensor c').pCurvature p D =
      (c.pCurvature p D).rTensor N + (c'.pCurvature p D).lTensor M := by
  refine TensorProduct.ext' fun m n ↦ ?_
  rw [pCurvature_tensor_tmul, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]

/-- When `c'.pCurvature p D = 0`, the `p`-curvature of `c.tensor c'` along `D` reduces to
`(c.pCurvature p D).rTensor N`. -/
theorem pCurvature_tensor_eq_rTensor_of_eq_zero
    (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (c' : ModuleConnection (KaehlerDifferential.D R A) N) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) (hc' : c'.pCurvature p D = 0) :
    (c.tensor c').pCurvature p D = (c.pCurvature p D).rTensor N := by
  rw [pCurvature_tensor, hc', LinearMap.lTensor_zero, add_zero]

/-- When `c.pCurvature p D = 0`, the `p`-curvature of `c.tensor c'` along `D` reduces to
`(c'.pCurvature p D).lTensor M`. -/
theorem pCurvature_tensor_eq_lTensor_of_eq_zero
    (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (c' : ModuleConnection (KaehlerDifferential.D R A) N) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) (hc : c.pCurvature p D = 0) :
    (c.tensor c').pCurvature p D = (c'.pCurvature p D).lTensor M := by
  rw [pCurvature_tensor, hc, LinearMap.rTensor_zero, zero_add]

/-- If both `c` and `c'` have vanishing `p`-curvature along `D`, then so does `c.tensor c'`. -/
theorem pCurvature_tensor_eq_zero
    (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (c' : ModuleConnection (KaehlerDifferential.D R A) N) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) (hc : c.pCurvature p D = 0) (hc' : c'.pCurvature p D = 0) :
    (c.tensor c').pCurvature p D = 0 := by
  rw [pCurvature_tensor, hc, hc', LinearMap.rTensor_zero, LinearMap.lTensor_zero, add_zero]

end TauCeti.ModuleConnection
