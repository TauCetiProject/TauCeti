/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearMap.BaseChange
public import TauCeti.RingTheory.Connection.BaseChange.Basic
public import TauCeti.RingTheory.Connection.TensorProduct

/-!
# Pullback of a tensor product of connections

The pullback of `∇ ⊗ 1 + 1 ⊗ ∇'` along `A → B` is the tensor product of the pullbacks, under
`B ⊗ (M ⊗ N) ≃ (B ⊗ M) ⊗ (B ⊗ N)`. A horizontal bilinear pairing remains
horizontal after base change (`IsHorizontal.lift_baseChange₂`).
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

variable {R A Ω S B Ω' M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [CommSemiring S] [CommSemiring B] [Algebra S B] [Algebra A B] [AddCommMonoid Ω] [Module A Ω]
  [Module R Ω] [AddCommMonoid Ω'] [Module B Ω'] [Module S Ω'] [AddCommMonoid M] [Module A M]
  [AddCommMonoid N] [Module A N] {d : Derivation R A Ω}

/-- **Pullback of connections commutes with tensor products**, under the isomorphism
`B ⊗ (M ⊗ N) ≃ (B ⊗ M) ⊗ (B ⊗ N)`. -/
theorem isHorizontal_distribBaseChange (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (d' : Derivation S B Ω') (φ : B ⊗[A] Ω →ₗ[B] Ω')
    (hφ : ∀ a, φ ((1 : B) ⊗ₜ[A] d a) = d' (algebraMap A B a)) :
    ((c.tensor c').baseChange d' φ hφ).IsHorizontal
      ((c.baseChange d' φ hφ).tensor (c'.baseChange d' φ hφ))
      (AlgebraTensorModule.distribBaseChange A B M N).toLinearMap := by
  refine (isHorizontal_iff_one_tmul ..).2 fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul m n =>
    simp only [LinearEquiv.coe_toLinearMap, AlgebraTensorModule.distribBaseChange_tmul, tensor_tmul,
      baseChange_tmul, Derivation.map_one_eq_zero, tmul_zero, add_zero, tmul_add, map_add]
    congr 1
    · induction c m using TensorProduct.inductionOn with
      | tmul x ω => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    · induction c' n using TensorProduct.inductionOn with
      | tmul x ω => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]

variable {P : Type*} [AddCommMonoid P] [Module A P]

/-- Base change preserves a horizontal bilinear pairing. -/
theorem IsHorizontal.lift_baseChange₂ {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {c'' : ModuleConnection d P} {p : M →ₗ[A] N →ₗ[A] P}
    (h : (c.tensor c').IsHorizontal c'' (TensorProduct.lift p))
    (d' : Derivation S B Ω') (φ : B ⊗[A] Ω →ₗ[B] Ω')
    (hφ : ∀ a, φ ((1 : B) ⊗ₜ[A] d a) = d' (algebraMap A B a)) :
    ((c.baseChange d' φ hφ).tensor (c'.baseChange d' φ hφ)).IsHorizontal
      (c''.baseChange d' φ hφ) (TensorProduct.lift (p.baseChange₂ B)) := by
  have heq : TensorProduct.lift (p.baseChange₂ B) =
      ((TensorProduct.lift p).baseChange B).comp
        (AlgebraTensorModule.distribBaseChange A B M N).symm.toLinearMap := by
    ext m n
    simp
  rw [heq]
  exact (h.baseChange d' φ hφ).comp (isHorizontal_distribBaseChange c c' d' φ hφ).symm

end TauCeti.ModuleConnection
