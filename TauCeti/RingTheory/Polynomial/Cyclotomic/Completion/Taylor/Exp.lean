/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The exponential-coordinate Taylor expansion

Let `ζ` be a root of `Φ_n`, `n ∈ S`, in a commutative `R`-algebra `B` that is also a `ℚ`-algebra.
Habiro (§1) expands `R[q]^S` at `ζ` in the additive coordinate `X = q - ζ`; this is
`TauCeti.CycloCompletion.taylorAt`. Here that expansion is written in an exponential coordinate `t`,
with `q = ζ exp (-t)`, by the change of variable `X = ζ (exp (-t) - 1)`.
`TauCeti.CycloCompletion.expTaylorAt` composes `taylorAt` with Mathlib's substitution homomorphism
`PowerSeries.substAlgHom` at this series, whose constant coefficient is zero. A polynomial `p` goes
to `p (ζ exp (-t))`.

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
* `TauCeti.CycloCompletion.isLocallyConstant_coeff_expTaylorAt`,
  `TauCeti.CycloCompletion.continuous_expTaylorAt`: each coefficient is locally constant, so the
  expansion is continuous for the coefficientwise topology.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §1, for the additive Taylor expansion at a root of unity.
-/

public section

open Polynomial
open scoped PowerSeries

namespace TauCeti

namespace CycloCompletion

variable {R : Type*} [CommRing R] {S : Set ℕ} {n : ℕ} {B : Type*} [CommRing B] [Algebra R B]
  [Algebra ℚ B]

/-- The exponential-coordinate Taylor expansion of `R[q]^S` at a root `ζ` of `Φ_n`, `n ∈ S`, in a
commutative `R`-algebra `B` that is a `ℚ`-algebra. It is the additive expansion
`TauCeti.CycloCompletion.taylorAt` in `X = q - ζ` followed by Mathlib's `PowerSeries.substAlgHom`
for the change of variable `X = ζ (exp (-t) - 1)`, so that `q = ζ exp (-t)`. -/
noncomputable def expTaylorAt (hn : n ∈ S) (ζ : B) (hζ : aeval ζ (cyclotomic n R) = 0) :
    CycloCompletion R S →ₐ[R] B⟦X⟧ :=
  ((PowerSeries.substAlgHom
    (a := PowerSeries.C ζ * (PowerSeries.rescale (-1) (PowerSeries.exp B) - 1))
    (.of_constantCoeff_zero' (by simp))).restrictScalars R).comp (taylorAt hn ζ hζ)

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
    simp [mul_sub]
  rw [expTaylorAt_apply, taylorAt_fromPoly,
    PowerSeries.subst_coe (.of_constantCoeff_zero' (by simp))]
  simp [taylor_apply, aeval_comp, h]

/-- The constant coefficient of the exponential-coordinate expansion at `ζ` is the value at `ζ`.
It is a pre-simp lemma, so that it applies before `expTaylorAt_fromPoly` rewrites the expansion of
a polynomial. -/
@[simp↓]
theorem constantCoeff_expTaylorAt (x : CycloCompletion R S) :
    PowerSeries.constantCoeff (expTaylorAt hn ζ hζ x) = evalRoot hn ζ hζ x := by
  rw [expTaylorAt_apply, ← constantCoeff_taylorAt hn ζ hζ x]
  exact (PowerSeries.constantCoeff_subst_of_constantCoeff_zero' (by simp) _).trans
    (Algebra.algebraMap_self_apply _)

/-- Each coefficient of the exponential-coordinate expansion is locally constant: by
`PowerSeries.coeff_subst_eq_sum_range`, it is a finite combination of coefficients of the
additive expansion, which are locally constant. -/
theorem isLocallyConstant_coeff_expTaylorAt (k : ℕ) :
    IsLocallyConstant fun x : CycloCompletion R S ↦
      PowerSeries.coeff k (expTaylorAt hn ζ hζ x) := by
  have hg : PowerSeries.constantCoeff
      (PowerSeries.C ζ * (PowerSeries.rescale (-1) (PowerSeries.exp B) - 1)) = 0 := by simp
  simp_rw [expTaylorAt_apply, PowerSeries.coeff_subst_eq_sum_range _ hg k]
  generalize Finset.range (k + 1) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsLocallyConstant.const 0
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact ((isLocallyConstant_coeff_taylorAt hn ζ hζ j).comp (· • _)).add ih

open PowerSeries.WithPiTopology in
/-- The exponential-coordinate expansion is continuous for the coefficientwise topology on `B⟦X⟧`,
whatever the topology on `B`. -/
@[fun_prop, continuity]
theorem continuous_expTaylorAt [TopologicalSpace B] : Continuous (expTaylorAt hn ζ hζ) :=
  continuous_iff_continuousAt.mpr fun x ↦ (tendsto_iff_coeff_tendsto (R := B) _ _ _).mpr fun k ↦
    ((isLocallyConstant_coeff_expTaylorAt hn ζ hζ k).continuous).tendsto x

end CycloCompletion

end TauCeti
