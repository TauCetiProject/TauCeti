/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# Exponential twists of a representation

Let `ρ` be a representation of a monoid `W` and let `N` be a nilpotent operator such that
`ρ w * N = χ w • N * ρ w` for scalars `χ w`. A function `σ` with `σ (w * w') = σ w + χ w * σ w'`
gives a new representation `w ↦ exp (σ w • N) * ρ w`. This is the passage between a Weil–Deligne
parameter and the corresponding `ℓ`-adic representation.

## Main definitions

* `Representation.expTwist`: the twisted representation.
-/

public section

namespace Representation

open IsNilpotent

variable {E W V : Type*} [CommRing E] [Monoid W] [AddCommGroup V] [Module E V] [Module ℚ V]
  {ρ : Representation E W V} {N : Module.End E V} {χ σ : W → E}

/-- The twist `w ↦ exp (σ w • N) * ρ w` of a representation `ρ` by the exponential of a nilpotent
operator `N`. The operators `ρ w` scale `N` by `χ w`, and `σ` is a cocycle for `χ`. -/
noncomputable def expTwist (hN : IsNilpotent N)
    (h : ∀ w, ρ w * N = (χ w • N) * ρ w) (hσ : ∀ w w', σ (w * w') = σ w + χ w * σ w') :
    Representation E W V where
  toFun w := exp (σ w • N) * ρ w
  map_one' := by
    -- `hσ 1 1` gives `χ 1 * σ 1 = 0`, and `h 1` gives `N = χ 1 • N`.
    have hσ1 : χ 1 * σ 1 = 0 := by simpa using hσ 1 1
    have hN1 : N = χ 1 • N := by simpa using h 1
    have h0 : σ 1 • N = 0 := by rw [hN1, smul_smul, mul_comm, hσ1, zero_smul]
    rw [h0, exp_zero, map_one, one_mul]
  map_mul' w w' := by
    have hadd (a b : E) : exp ((a + b) • N) = exp (a • N) * exp (b • N) := by
      simpa only [Units.val_mul, TauCeti.coe_expSMulHom, toAdd_mul, toAdd_ofAdd] using
        congrArg Units.val ((TauCeti.expSMulHom E hN).map_mul (.ofAdd a) (.ofAdd b))
    have hcomm : exp ((χ w * σ w') • N) * ρ w = ρ w * exp (σ w' • N) := by
      refine Module.End.commute_exp_left_of_commute (hN.smul _) (hN.smul _) (Eq.symm ?_)
      rw [LinearMap.comp_smul, mul_comm, mul_smul, LinearMap.smul_comp (σ w')]
      exact congrArg (σ w' • ·) (h w)
    calc exp (σ (w * w') • N) * ρ (w * w')
        = exp (σ w • N) * (exp ((χ w * σ w') • N) * ρ w) * ρ w' := by
          simp only [hσ, hadd, map_mul, mul_assoc]
      _ = exp (σ w • N) * ρ w * (exp (σ w' • N) * ρ w') := by simp only [hcomm, mul_assoc]

/-- The operators of the twisted representation. -/
@[simp]
theorem expTwist_apply (hN : IsNilpotent N)
    (h : ∀ w, ρ w * N = (χ w • N) * ρ w) (hσ : ∀ w w', σ (w * w') = σ w + χ w * σ w') (w : W) :
    expTwist hN h hσ w = exp (σ w • N) * ρ w :=
  (rfl)

end Representation
