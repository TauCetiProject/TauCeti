/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.RingTheory.Connection.BaseChange
public import TauCeti.RingTheory.Connection.Hom
import TauCeti.LinearAlgebra.TensorProduct.Map
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Pullback of Hom and dual connections

For connections on `A`-modules `M` and `N` with `M` finite projective, the canonical comparison map
`LinearMap.tensorProduct A B M N : B ⊗ Hom_A(M, N) → Hom_B(B ⊗ M, B ⊗ N)` is horizontal from the
pullback of the Hom connection to the Hom of the pullbacks. Specializing to `N = A` and composing
with `B ⊗ A ≃ B` shows that the canonical dual comparison map
`TauCeti.Module.Dual.baseChangeEvaluation` is horizontal from the pullback of the dual connection
to the dual of the pullback.
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

section Hom

variable {R A Ω S B Ω' M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [CommSemiring S] [CommRing B] [Algebra S B] [Algebra A B] [AddCommMonoid Ω] [Module A Ω]
  [Module R Ω] [AddCommMonoid Ω'] [Module B Ω'] [Module S Ω'] [AddCommMonoid M] [Module A M]
  [AddCommGroup N] [Module A N] {d : Derivation R A Ω}

/-- **Pullback of connections commutes with Hom**: the canonical comparison map
`LinearMap.tensorProduct A B M N : B ⊗ Hom_A(M, N) → Hom_B(B ⊗ M, B ⊗ N)` is horizontal. -/
theorem isHorizontal_hom_baseChange [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (d' : Derivation S B Ω') (φ : B ⊗[A] Ω →ₗ[B] Ω')
    (hφ : ∀ a, φ ((1 : B) ⊗ₜ[A] d a) = d' (algebraMap A B a)) :
    ((c.hom c').baseChange d' φ hφ).IsHorizontal
      ((c.baseChange d' φ hφ).hom (c'.baseChange d' φ hφ))
      (LinearMap.tensorProduct A B M N) := by
  refine (isHorizontal_iff_one_tmul ..).2 fun f ↦ ?_
  refine (rTensorHomEquivHomRTensor B (B ⊗[A] M) (B ⊗[A] N) Ω').injective
    (AlgebraTensorModule.curry_injective (LinearMap.ext_ring (LinearMap.ext fun m ↦ ?_)))
  simp only [AlgebraTensorModule.curry_apply, curry_apply, LinearMap.coe_restrictScalars,
    rTensorHomEquivHomRTensor_apply, rTensorHomToHomRTensor_hom, baseChange_tmul,
    Derivation.map_one_eq_zero, tmul_zero, add_zero, rTensorHomToHomRTensor_baseChangeHom,
    map_sub, tmul_sub, LinearMap.tensorProduct_apply, TensorProduct.liftAux_tmul,
    LinearMap.coe_restrictScalars, LinearMap.coe_mk, AddHom.coe_mk, one_smul,
    LinearMap.baseChangeHom_apply,
    LinearMap.baseChange_tmul, baseChange_rTensor_lTensor_distribBaseChange]

end Hom

section Dual

variable {R A Ω S B Ω' M : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [CommSemiring S] [CommRing B] [Algebra S B] [Algebra A B] [AddCommMonoid Ω] [Module A Ω]
  [Module R Ω] [AddCommMonoid Ω'] [Module B Ω'] [Module S Ω'] [AddCommMonoid M] [Module A M]
  {d : Derivation R A Ω}

/-- **Pullback of connections commutes with duals**: the canonical comparison map
`TauCeti.Module.Dual.baseChangeEvaluation : B ⊗ Hom_A(M, A) → Hom_B(B ⊗ M, B)` is horizontal. -/
theorem isHorizontal_dual_baseChange [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection d M)
    (d' : Derivation S B Ω') (φ : B ⊗[A] Ω →ₗ[B] Ω')
    (hφ : ∀ a, φ ((1 : B) ⊗ₜ[A] d a) = d' (algebraMap A B a)) :
    (c.dual.baseChange d' φ hφ).IsHorizontal (c.baseChange d' φ hφ).dual
      (TauCeti.Module.Dual.baseChangeEvaluation (R := A) (M := M) (A := B)) := by
  have hcomp :
      TauCeti.Module.Dual.baseChangeEvaluation (R := A) (M := M) (A := B) =
        LinearMap.llcomp B (B ⊗[A] M) (B ⊗[A] A) B (AlgebraTensorModule.rid A B B).toLinearMap ∘ₗ
          LinearMap.tensorProduct A B M A := by
    ext f m
    simp [TauCeti.Module.Dual.baseChangeEvaluation_one_tmul, LinearMap.tensorProduct_apply,
      TensorProduct.liftAux_tmul]
  rw [hcomp, dual_def, dual_def]
  exact ((isHorizontal_rid d' φ hφ).hom_llcomp (c.baseChange d' φ hφ)).comp
    (isHorizontal_hom_baseChange c d.moduleConnection d' φ hφ)

end Dual

end TauCeti.ModuleConnection
