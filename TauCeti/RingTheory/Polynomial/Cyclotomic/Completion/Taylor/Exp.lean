/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# The exponential-coordinate Taylor expansion

Let `ζ` be a root of `Φ_n`, `n ∈ S`, in a commutative `R`-algebra `B` that is also a `ℚ`-algebra.
Besides the additive coordinate `X = q - ζ` of `TauCeti.CycloCompletion.taylorAt`, the expansion of
`R[q]^S` at `ζ` may be written in an exponential coordinate `t`, with `q = ζ exp (-t)`.
`TauCeti.CycloCompletion.expTaylorAt` substitutes `X = ζ (exp (-t) - 1)`, a series with constant
coefficient zero, into the additive expansion. A polynomial `p` goes to `p (ζ exp (-t))`.

The exponential series divides by factorials, so this coordinate needs the `ℚ`-algebra structure.
The additive expansion uses Hasse derivatives and exists over every coefficient algebra.

## Main definitions

* `TauCeti.CycloCompletion.expTaylorAt`: the exponential-coordinate Taylor expansion
  `R[q]^S →ₐ[R] B⟦X⟧` at a root of `Φ_n`, `n ∈ S`.

## Main results

* `TauCeti.CycloCompletion.expTaylorAt_apply`: the substitution equation.
* `TauCeti.CycloCompletion.expTaylorAt_fromPoly`: on polynomials, `q = ζ exp (-t)`.
* `TauCeti.CycloCompletion.constantCoeff_expTaylorAt`: the constant coefficient is the value at
  `ζ`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §1.
-/

public section

open Polynomial
open scoped PowerSeries

namespace TauCeti

namespace CycloCompletion

variable {R : Type*} [CommRing R] {S : Set ℕ} {n : ℕ} {B : Type*} [CommRing B] [Algebra R B]
  [Algebra ℚ B]

/-- `ζ (exp (-t) - 1)` has constant coefficient zero. -/
private theorem constantCoeff_expShift (ζ : B) :
    PowerSeries.constantCoeff
      (PowerSeries.C ζ * (PowerSeries.rescale (-1) (PowerSeries.exp B) - 1)) = 0 := by
  simp

/-- `ζ (exp (-t) - 1)` may be substituted into power series. -/
private theorem hasSubst_expShift (ζ : B) :
    PowerSeries.HasSubst
      (PowerSeries.C ζ * (PowerSeries.rescale (-1) (PowerSeries.exp B) - 1)) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_expShift ζ)

/-- The exponential-coordinate Taylor expansion of `R[q]^S` at a root `ζ` of `Φ_n`, `n ∈ S`, in a
commutative `R`-algebra `B` that is a `ℚ`-algebra. It is the additive expansion
`TauCeti.CycloCompletion.taylorAt` in `X = q - ζ` with `X = ζ (exp (-t) - 1)` substituted, so that
`q = ζ exp (-t)`. -/
noncomputable def expTaylorAt (hn : n ∈ S) (ζ : B) (hζ : aeval ζ (cyclotomic n R) = 0) :
    CycloCompletion R S →ₐ[R] B⟦X⟧ :=
  ((PowerSeries.substAlgHom (hasSubst_expShift ζ)).restrictScalars R).comp (taylorAt hn ζ hζ)

variable (hn : n ∈ S) (ζ : B) (hζ : aeval ζ (cyclotomic n R) = 0)

/-- **The substitution equation.** The exponential-coordinate expansion is the additive expansion
with `ζ (exp (-t) - 1)` substituted for `X = q - ζ`. -/
theorem expTaylorAt_apply (x : CycloCompletion R S) :
    expTaylorAt hn ζ hζ x =
      (taylorAt hn ζ hζ x).subst
        (PowerSeries.C ζ * (PowerSeries.rescale (-1) (PowerSeries.exp B) - 1)) := by
  rw [expTaylorAt, AlgHom.comp_apply, AlgHom.restrictScalars_apply, PowerSeries.coe_substAlgHom]

/-- On polynomials the exponential coordinate is `q = ζ exp (-t)`: a polynomial `p` goes to
`p (ζ exp (-t))`. -/
@[simp]
theorem expTaylorAt_fromPoly (p : R[X]) :
    expTaylorAt hn ζ hζ (fromPoly R S p) =
      aeval (PowerSeries.C ζ * PowerSeries.rescale (-1) (PowerSeries.exp B)) p := by
  have h : aeval (PowerSeries.C ζ * (PowerSeries.rescale (-1) (PowerSeries.exp B) - 1))
      (X + C ζ) = PowerSeries.C ζ * PowerSeries.rescale (-1) (PowerSeries.exp B) := by
    rw [map_add, aeval_X, aeval_C, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  rw [expTaylorAt_apply, taylorAt_fromPoly, PowerSeries.subst_coe (hasSubst_expShift ζ),
    taylor_apply, aeval_comp, h, aeval_map_algebraMap]

/-- The constant coefficient of the exponential-coordinate expansion at `ζ` is the value at `ζ`. -/
@[simp]
theorem constantCoeff_expTaylorAt (x : CycloCompletion R S) :
    PowerSeries.constantCoeff (expTaylorAt hn ζ hζ x) = evalRoot hn ζ hζ x := by
  rw [expTaylorAt_apply, ← constantCoeff_taylorAt hn ζ hζ x]
  exact (PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_expShift ζ) _).trans
    (Algebra.algebraMap_self_apply _)

end CycloCompletion

end TauCeti
