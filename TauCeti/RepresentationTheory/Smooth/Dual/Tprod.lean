/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Intertwining.Tprod
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
import TauCeti.RepresentationTheory.LinHom.Basic

/-!
# Invariant tensor functionals and the smooth dual

An invariant linear functional on the tensor product of two representations curries
to an intertwiner from the first representation to the algebraic dual of the second.
If the first representation is smooth, the image of this intertwiner consists of
smooth linear forms, giving an equivalence with intertwiners into the smooth dual.
-/

public section

open TensorProduct

namespace Representation.IntertwiningMap

variable {k G V W : Type*} [CommSemiring k] [Group G]
  [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
  (ρ : Representation k G V) (σ : Representation k G W) [IsSmooth ρ]

/-- Invariant linear functionals on the diagonal tensor product correspond to intertwiners
from the smooth first factor to the smooth dual of the second, by evaluation on pure tensors. -/
noncomputable def currySmoothDualEquiv :
    IntertwiningMap (ρ.tprod σ) (trivial k G k) ≃ₗ[k] IntertwiningMap ρ σ.smoothDual :=
  curryEquiv ρ σ (trivial k G k) ≪≫ₗ
    (Equiv.refl ρ).intertwiningMapCongr (Equiv.ofEq σ.linHom_trivial_eq_dual) ≪≫ₗ
    intertwiningMapSmoothDualEquiv.symm

/-- The value of the curried smooth linear form is the value on the corresponding pure tensor. -/
@[simp]
theorem currySmoothDualEquiv_apply_apply
    (l : IntertwiningMap (ρ.tprod σ) (trivial k G k)) (v : V) (w : W) :
    (currySmoothDualEquiv ρ σ l v : Module.Dual k W) w = l (v ⊗ₜ w) := by
  simp [currySmoothDualEquiv]

/-- Uncurrying a smooth-dual intertwiner evaluates its linear form on the second tensor factor. -/
@[simp]
theorem currySmoothDualEquiv_symm_apply_tmul
    (f : IntertwiningMap ρ σ.smoothDual) (v : V) (w : W) :
    (currySmoothDualEquiv ρ σ).symm f (v ⊗ₜ w) = (f v : Module.Dual k W) w := by
  rw [← currySmoothDualEquiv_apply_apply, LinearEquiv.apply_symm_apply]

end Representation.IntertwiningMap
