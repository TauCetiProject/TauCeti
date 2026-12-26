/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Hom
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
import TauCeti.RingTheory.Derivation.Leibniz

/-!
# The `p`-curvature of tensor products, Hom and dual connections

The `p`-curvature is compatible with the tensor operations on modules with connection: for
connections `∇` on `M` and `∇'` on `N`, and a derivation `D`,

* on the tensor product, `ψ(D) = ψ_M(D) ⊗ 1 + 1 ⊗ ψ_N(D)`
  (`TauCeti.ModuleConnection.pCurvature_tensor`);
* on `Hom_A(M, N)`, for `M` finitely generated projective,
  `ψ(D)(φ) = ψ_N(D) ∘ φ - φ ∘ ψ_M(D)` (`TauCeti.ModuleConnection.pCurvature_hom_apply`);
* on the dual `Module.Dual A M`, `ψ(D)(f) = -(f ∘ ψ_M(D))`
  (`TauCeti.ModuleConnection.pCurvature_dual_apply`).

The covariant derivative of the tensor product satisfies the Leibniz rule
`∇_D (m ⊗ n) = ∇_D m ⊗ n + m ⊗ ∇'_D n`, so its `p`-th power expands binomially, and in
characteristic `p` only the two extreme terms survive. The formula for `Hom_A(M, N)` follows
because evaluation `Hom_A(M, N) ⊗ M → N` is horizontal, so intertwines the `p`-curvatures; the
dual is the case `N = A` with the connection `d`, whose `p`-curvature vanishes.

## Main results

* `TauCeti.ModuleConnection.evalDerivation_tensor_tmul`: the Leibniz rule for the covariant
  derivative of a tensor product.
* `TauCeti.ModuleConnection.pCurvature_tensor_tmul`, `TauCeti.ModuleConnection.pCurvature_tensor`:
  the `p`-curvature of a tensor product.
* `TauCeti.ModuleConnection.pCurvature_hom_apply`, `TauCeti.ModuleConnection.pCurvature_hom`:
  the `p`-curvature of the Hom connection.
* `TauCeti.ModuleConnection.pCurvature_dual_apply`, `TauCeti.ModuleConnection.pCurvature_dual`:
  the `p`-curvature of the dual connection.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS 39 (1970),
  §5 and (1.1). <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]

section AddCommMonoid

variable [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- The covariant derivative of the tensor product connection along `D` obeys the Leibniz rule:
`∇_D (m ⊗ n) = ∇_D m ⊗ n + m ⊗ ∇'_D n`. -/
@[simp]
theorem evalDerivation_tensor_tmul (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (c' : ModuleConnection (KaehlerDifferential.D R A) N) (D : Derivation R A A) (m : M)
    (n : N) :
    (c.tensor c').evalDerivation D (m ⊗ₜ n) =
      c.evalDerivation D m ⊗ₜ n + m ⊗ₜ c'.evalDerivation D n := by
  simp only [evalDerivation_eq_contract, contract_tensor_tmul]

end AddCommMonoid

variable [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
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
      exact Module.End.pow_apply_bilinear_of_leibniz_of_nsmul_eq_zero
        (LinearMap.toAddMonoidHom'.comp (TensorProduct.mk A M N).toAddMonoidHom)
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

section Hom

variable [Module.Projective A M] [Module.Finite A M]

/-- **The `p`-curvature of the Hom connection**: `ψ(D)(φ) = ψ_N(D) ∘ φ - φ ∘ ψ_M(D)`. -/
theorem pCurvature_hom_apply (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (c' : ModuleConnection (KaehlerDifferential.D R A) N) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) (φ : M →ₗ[A] N) :
    (c.hom c').pCurvature p D φ = c'.pCurvature p D ∘ₗ φ - φ ∘ₗ c.pCurvature p D := by
  -- Evaluation `Hom_A(M, N) ⊗ M → N` is horizontal, so it intertwines the `p`-curvatures.
  ext m
  have h := (isHorizontal_lift_id c c').pCurvature p D (φ ⊗ₜ m)
  simp only [lift.tmul, LinearMap.id_apply, pCurvature_tensor_tmul, map_add] at h
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, h, add_sub_cancel_right]

/-- **The `p`-curvature of the Hom connection** is `φ ↦ ψ_N(D) ∘ φ - φ ∘ ψ_M(D)`. -/
@[simp]
theorem pCurvature_hom (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (c' : ModuleConnection (KaehlerDifferential.D R A) N) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) :
    (c.hom c').pCurvature p D =
      LinearMap.llcomp A M N N (c'.pCurvature p D) - LinearMap.lcomp A N (c.pCurvature p D) :=
  LinearMap.ext fun φ ↦ pCurvature_hom_apply c c' p D φ

/-- **The `p`-curvature of the dual connection**: `ψ(D)(f) = -(f ∘ ψ_M(D))`. -/
theorem pCurvature_dual_apply (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ)
    [ExpChar A p] (D : Derivation R A A) (f : Module.Dual A M) :
    c.dual.pCurvature p D f = -(f ∘ₗ c.pCurvature p D) := by
  rw [dual_def, pCurvature_hom_apply, pCurvature_moduleConnection, LinearMap.zero_comp, zero_sub]

/-- **The `p`-curvature of the dual connection** is minus the transpose of `ψ_M(D)`. -/
@[simp]
theorem pCurvature_dual (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ)
    [ExpChar A p] (D : Derivation R A A) :
    c.dual.pCurvature p D = -(c.pCurvature p D).dualMap :=
  LinearMap.ext fun f ↦ pCurvature_dual_apply c p D f

end Hom

end TauCeti.ModuleConnection
