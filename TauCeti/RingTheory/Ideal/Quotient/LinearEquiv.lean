/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Algebra.Module.Equiv.SpanSingleton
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

/-- For a left ideal `I` of a Dedekind-finite ring `R`, the quotient `R ⧸ I` is isomorphic
to `R` as a left `R`-module exactly when `I = ⊥`. -/
theorem nonempty_quotient_linearEquiv_self_iff : Nonempty ((R ⧸ I) ≃ₗ[R] R) ↔ I = ⊥ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hI ↦ ⟨Submodule.quotEquivOfEqBot I hI⟩⟩
  have hu : IsUnit (e (Submodule.Quotient.mk 1)) := by
    apply e.span_singleton_eq_top_iff_isUnit.mp
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I y
    exact Submodule.mem_span_singleton.mpr ⟨x, by rw [← Submodule.Quotient.mk_smul, smul_eq_mul,
      mul_one]⟩
  rw [eq_bot_iff]
  intro x hx
  have hxa : x * e (Submodule.Quotient.mk 1) = 0 := by
    rw [← smul_eq_mul, ← TauCeti.map_quotient_mk_eq_smul_map_mk_one,
       (Submodule.Quotient.mk_eq_zero I).mpr hx, map_zero]
  exact (Submodule.mem_bot R).mpr (hu.mul_left_eq_zero.mp hxa)

end Ideal
