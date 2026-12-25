/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.RingTheory.Connection.BaseChange
public import TauCeti.RingTheory.Connection.Hom

/-!
# Pullback of the dual connection

For a connection on a finite projective `A`-module `M`, the comparison map
`B ⊗ Hom_A(M, A) → Hom_B(B ⊗ M, B)` is horizontal from the pullback of the dual connection to the
dual of the pullback.
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

variable {R A Ω S B Ω' M : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing S]
  [CommRing B] [Algebra S B] [Algebra A B] [AddCommGroup Ω] [Module A Ω] [Module R Ω]
  [AddCommGroup Ω'] [Module B Ω'] [Module S Ω'] [AddCommGroup M] [Module A M]
  {d : Derivation R A Ω}

/-- Evaluation at `1 ⊗ m` commutes with the pullback of functionals with values in one-forms. -/
private theorem rTensorHomToHomRTensor_baseChange (φ : B ⊗[A] Ω →ₗ[B] Ω')
    (t : Module.Dual A M ⊗[A] Ω) (m : M) :
    rTensorHomToHomRTensor (.id B) (B ⊗[A] M) B Ω'
        (((Module.Dual.baseChange (R := A) (V := M) B).liftBaseChange B).rTensor Ω'
          (φ.lTensor _ (AlgebraTensorModule.distribBaseChange A B (Module.Dual A M) Ω (1 ⊗ₜ t))))
        (1 ⊗ₜ m) =
      1 ⊗ₜ φ (1 ⊗ₜ TensorProduct.lid A Ω (rTensorHomToHomRTensor (.id A) M A Ω t m)) := by
  induction t using TensorProduct.inductionOn with
  | tmul g ω =>
    simp only [AlgebraTensorModule.distribBaseChange_tmul, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul, rTensorHomToHomRTensor_apply, LinearMap.liftBaseChange_tmul, one_smul,
      Module.Dual.baseChange_apply_tmul, lid_tmul, tmul_smul]
    rw [← algebraMap_smul B (g m) (1 : B), smul_tmul, ← map_smul, algebraMap_smul]
  | add x y hx hy => simp only [tmul_add, map_add, LinearMap.add_apply, hx, hy]

/-- **Pullback of connections commutes with duals**: the comparison map `b ⊗ f ↦ b • f_B` is
horizontal. -/
theorem isHorizontal_dual_baseChange [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection d M)
    (d' : Derivation S B Ω') (φ : B ⊗[A] Ω →ₗ[B] Ω')
    (hφ : ∀ a, φ ((1 : B) ⊗ₜ[A] d a) = d' (algebraMap A B a)) :
    (c.dual.baseChange d' φ hφ).IsHorizontal (c.baseChange d' φ hφ).dual
      ((Module.Dual.baseChange (R := A) (V := M) B).liftBaseChange B) := by
  refine (isHorizontal_iff_one_tmul ..).2 fun f ↦ ?_
  refine (rTensorHomEquivHomRTensor B (B ⊗[A] M) B Ω').injective
    (AlgebraTensorModule.curry_injective (LinearMap.ext_ring (LinearMap.ext fun m ↦ ?_)))
  simp only [AlgebraTensorModule.curry_apply, curry_apply, LinearMap.coe_restrictScalars,
    rTensorHomEquivHomRTensor_apply, rTensorHomToHomRTensor_dual, baseChange_tmul,
    Derivation.map_one_eq_zero, tmul_zero, add_zero, rTensorHomToHomRTensor_baseChange,
    map_sub, tmul_sub, lid_tmul, one_smul, hφ, LinearMap.liftBaseChange_tmul,
    Module.Dual.baseChange_apply_tmul]
  congr 1
  · simp [Algebra.smul_def]
  · induction c m using TensorProduct.inductionOn with
    | tmul x ω =>
      simp only [AlgebraTensorModule.distribBaseChange_tmul, LinearMap.lTensor_tmul,
        LinearMap.rTensor_tmul, Module.Dual.baseChange_apply_tmul, lid_tmul, tmul_smul]
      rw [← algebraMap_smul B (f x) (1 : B), smul_tmul, ← map_smul, algebraMap_smul]
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]

end TauCeti.ModuleConnection
