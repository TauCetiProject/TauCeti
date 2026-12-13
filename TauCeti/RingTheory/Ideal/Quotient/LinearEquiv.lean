/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.RingTheory.Ideal.Quotient.Defs

/-!
# Quotients of a ring that are linearly isomorphic to the ring

For a left ideal `I` of a Dedekind-finite ring `R`, the quotient `R ⧸ I` is isomorphic to `R` as
a left `R`-module exactly when `I = ⊥`: any linear isomorphism `R ⧸ I ≃ₗ[R] R` sends the class of
`1` to a left-invertible element, hence a unit by Dedekind-finiteness, which forces every element of
`I` to be `0`. For instance `R ⧸ 2R` is not isomorphic to `R` unless `2 = 0` in `R`.

## Main statements

* `Ideal.nonempty_quotient_linearEquiv_self_iff`: `Nonempty ((R ⧸ I) ≃ₗ[R] R) ↔ I = ⊥`.
-/

public section

namespace Ideal

variable {R : Type*} [Ring R] [IsDedekindFiniteMonoid R] {I : Ideal R}

/-- **A quotient of a ring is isomorphic to the ring as a module only for the zero ideal.** For a
left ideal `I` of a Dedekind-finite ring `R`, `R ⧸ I ≃ₗ[R] R` exactly when `I = ⊥`: an isomorphism
maps the class of `1` to an element with a left inverse, which is a unit by Dedekind-finiteness and
therefore cannot be killed by any nonzero element of `I`. -/
theorem nonempty_quotient_linearEquiv_self_iff : Nonempty ((R ⧸ I) ≃ₗ[R] R) ↔ I = ⊥ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hI ↦ ⟨Submodule.quotEquivOfEqBot I hI⟩⟩
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective I (e.symm 1)
  have hmk (x : R) : e (Submodule.Quotient.mk x) = x * e (Submodule.Quotient.mk 1) :=
    e.toLinearMap.apply_quotient_mk_eq_smul_apply_one x
  have hba : b * e (Submodule.Quotient.mk 1) = 1 := by
    have := congrArg e hb
    rwa [hmk, e.apply_symm_apply] at this
  have hu : IsUnit (e (Submodule.Quotient.mk 1)) := IsUnit.of_mul_eq_one_right b hba
  rw [eq_bot_iff]
  intro x hx
  have hxa : x * e (Submodule.Quotient.mk 1) = 0 := by
    rw [← hmk, (Submodule.Quotient.mk_eq_zero I).mpr hx, map_zero]
  exact (Submodule.mem_bot R).mpr (hu.mul_left_eq_zero.mp hxa)

end Ideal
