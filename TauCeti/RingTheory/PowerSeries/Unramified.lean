/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Unramified.Basic
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# Unramified algebras and power series

Let `T` be a formally unramified `S`-algebra and `R` a commutative ring. A ring homomorphism
`g : T → R⟦X⟧` that takes constant values on `S` takes constant values on `T`: the homomorphisms
`g` and `t ↦ C (g t).constantCoeff` agree on `S` and modulo `X`, so they are equal, because
`R⟦X⟧` is separated for the `X`-adic topology.

## Main results

* `RingHom.eq_C_constantCoeff_of_formallyUnramified`: the statement above.
-/

public section

open scoped PowerSeries

namespace RingHom

variable {S T R : Type*} [CommRing S] [CommRing T] [Algebra S T] [CommRing R]

/-- Let `T` be a formally unramified `S`-algebra. A ring homomorphism from `T` to power series that
takes constant values on `S` takes constant values on `T`. -/
theorem eq_C_constantCoeff_of_formallyUnramified [Algebra.FormallyUnramified S T] (g : T →+* R⟦X⟧)
    (hg : ∀ s, g (algebraMap S T s) = PowerSeries.C (PowerSeries.constantCoeff
      (g (algebraMap S T s)))) (t : T) :
    g t = PowerSeries.C (PowerSeries.constantCoeff (g t)) := by
  let _ : Algebra S R⟦X⟧ := (g.comp (algebraMap S T)).toAlgebra
  let g₁ : T →ₐ[S] R⟦X⟧ := { g with commutes' := fun _ ↦ rfl }
  let g₂ : T →ₐ[S] R⟦X⟧ :=
    { PowerSeries.C.comp (PowerSeries.constantCoeff.comp g) with commutes' := fun s ↦ (hg s).symm }
  have h : g₁ = g₂ := Algebra.FormallyUnramified.ext_of_iInf (Ideal.span {(PowerSeries.X : R⟦X⟧)})
    (by simpa only [Ideal.span_singleton_pow] using PowerSeries.iInf_span_X_pow_eq_bot)
    fun t ↦ by
      rw [Ideal.Quotient.eq, ← PowerSeries.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero]
      simp [g₁, g₂]
  exact AlgHom.congr_fun h t

end RingHom
