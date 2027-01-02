/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.TateAlgebra

/-!
# Continuity and uniqueness of evaluation of restricted series

Let `R` be an ultrametric normed commutative ring, `c > 0` a radius, and `A` a complete ultrametric
normed `R`-algebra, which need not be commutative, whose structure map is bounded by `C`:
`‖algebraMap R A a‖ ≤ C * ‖a‖`. For `b : A` with `‖b‖ ≤ c`, evaluation at `b` is the ring
homomorphism `PowerSeries.IsRestricted.evalAtHomOfBound` on the series restricted at `c`. This file
equips the source with its Gauss norm and shows that evaluation is bounded by `C`, hence
continuous; that it sends constants through the structure map and a polynomial `p` to
`Polynomial.aeval b p`, so `X` to `b`; and that it is the unique continuous ring homomorphism with
these values on constants and on `X`.

Neither a bounded scalar action nor `‖1‖ = 1` is assumed in `A`. When the scalar action is bounded
the structure map is bounded by `‖1‖`, and the results specialise to
`PowerSeries.IsRestricted.evalAtHom`.

The multivariate counterpart, for commutative targets, is `RingHom.restrictedEval₂OfBound`.

## Main results

* `PowerSeries.IsRestricted.norm_evalAtHomOfBound_le` and
  `PowerSeries.IsRestricted.continuous_evalAtHomOfBound`: evaluation is bounded by `C` for the
  Gauss norm, hence continuous.
* `PowerSeries.IsRestricted.evalAtHomOfBound_algebraMap` and
  `PowerSeries.IsRestricted.evalAtHomOfBound_polynomialToRestricted`: the values on constants and
  on polynomials.
* `PowerSeries.IsRestricted.eq_evalAtHomOfBound`: uniqueness among continuous ring homomorphisms
  with the same values on constants and on `X`.
* `PowerSeries.IsRestricted.continuous_evalAtHom` and `PowerSeries.IsRestricted.eq_evalAtHom`:
  continuity and uniqueness of evaluation into an algebra with a bounded scalar action.
* `PowerSeries.IsRestricted.evalAtContinuousAlgHom`: evaluation into such an algebra as a continuous
  algebra homomorphism.

## References

* S. Bosch, U. Güntzer and R. Remmert, *Non-Archimedean Analysis*, Grundlehren 261, §5.1.3.
-/

public section

namespace PowerSeries.IsRestricted

open TauCeti.PowerSeries (polynomialToRestricted coe_polynomialToRestricted)

variable {R A : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormedRing A] [Algebra R A]
  [IsUltrametricDist A] [CompleteSpace A] {c C : ℝ} {b : A}

section Bound

variable (hφ : ∀ a : R, ‖algebraMap R A a‖ ≤ C * ‖a‖) (hb : ‖b‖ ≤ c)
include hφ hb

/-- Evaluation sends a constant series to the image of its coefficient under the structure
map. -/
theorem evalAtHomOfBound_algebraMap (a : R) :
    evalAtHomOfBound hφ hb (algebraMap R (IsRestricted.subring (R := R) c) a) =
      algebraMap R A a := by
  rw [evalAtHomOfBound_apply, TauCeti.PowerSeries.coe_algebraMap_isRestrictedSubring,
    Algebra.algebraMap_self, RingHom.id_apply, evalAt_C]

/-- Evaluation sends a polynomial `p` to `Polynomial.aeval b p`; in particular it sends `X`
to `b`. -/
theorem evalAtHomOfBound_polynomialToRestricted (p : Polynomial R) :
    evalAtHomOfBound hφ hb (polynomialToRestricted c p) = Polynomial.aeval b p := by
  rw [evalAtHomOfBound_apply, coe_polynomialToRestricted, evalAt_coe]

variable [Fact (0 < c)]

/-- **Evaluation is bounded by `C`** for the Gauss norm at the radius `c`. -/
theorem norm_evalAtHomOfBound_le (f : IsRestricted.subring (R := R) c) :
    ‖evalAtHomOfBound hφ hb f‖ ≤ C * ‖f‖ := by
  rw [evalAtHomOfBound_apply, TauCeti.PowerSeries.norm_eq_gaussNorm]
  exact norm_evalAt_le_mul_gaussNorm_of_norm_algebraMap_le
    (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted f.property) hφ hb

/-- **Evaluation is continuous** for the Gauss norm at the radius `c`. -/
@[continuity]
theorem continuous_evalAtHomOfBound : Continuous (evalAtHomOfBound hφ hb) :=
  AddMonoidHomClass.continuous_of_bound _ C (norm_evalAtHomOfBound_le hφ hb)

/-- **Uniqueness of evaluation.** A continuous ring homomorphism from the series restricted at
`c` to `A` that sends each constant through the structure map and `X` to `b` is evaluation
at `b`. -/
theorem eq_evalAtHomOfBound {ψ : IsRestricted.subring (R := R) c →+* A} (hψ : Continuous ψ)
    (hC : ∀ a, ψ (algebraMap R _ a) = algebraMap R A a)
    (hX : ψ (polynomialToRestricted c Polynomial.X) = b) :
    ψ = evalAtHomOfBound hφ hb :=
  TauCeti.PowerSeries.isRestricted_subring_ringHom_ext_of_continuous hψ
    (continuous_evalAtHomOfBound hφ hb) (fun a ↦ by rw [hC, evalAtHomOfBound_algebraMap])
    (by rw [hX, evalAtHomOfBound_polynomialToRestricted, Polynomial.aeval_X])

end Bound

section BoundedSMul

variable [IsBoundedSMul R A] [Fact (0 < c)] (hb : ‖b‖ ≤ c)
include hb

/-- **Evaluation is continuous** for the Gauss norm at the radius `c`, in an algebra with a
bounded scalar action. -/
@[continuity]
theorem continuous_evalAtHom : Continuous (evalAtHom R hb) := by
  rw [evalAtHom_eq_evalAtHomOfBound]
  exact continuous_evalAtHomOfBound _ hb

/-- **Uniqueness of evaluation** in an algebra with a bounded scalar action: a continuous ring
homomorphism from the series restricted at `c` to `A` that sends each constant through the
structure map and `X` to `b` is evaluation at `b`. -/
theorem eq_evalAtHom {ψ : IsRestricted.subring (R := R) c →+* A} (hψ : Continuous ψ)
    (hC : ∀ a, ψ (algebraMap R _ a) = algebraMap R A a)
    (hX : ψ (polynomialToRestricted c Polynomial.X) = b) :
    ψ = evalAtHom R hb := by
  rw [evalAtHom_eq_evalAtHomOfBound]
  exact eq_evalAtHomOfBound _ hb hψ hC hX

variable (R) in
/-- **Evaluation of restricted series at `b`** as a continuous algebra homomorphism from the series
restricted at `c` to an algebra with a bounded scalar action, for a point `b` with `‖b‖ ≤ c`. -/
noncomputable def evalAtContinuousAlgHom : IsRestricted.subring (R := R) c →A[R] A where
  toRingHom := evalAtHom R hb
  commutes' a := (DFunLike.congr_fun (evalAtHom_eq_evalAtHomOfBound hb) _).trans
    (evalAtHomOfBound_algebraMap _ hb a)
  cont := continuous_evalAtHom hb

/-- The continuous algebra homomorphism of evaluation at `b` sends a restricted series `f` to
`f(b)`. -/
@[simp]
theorem evalAtContinuousAlgHom_apply (f : IsRestricted.subring (R := R) c) :
    evalAtContinuousAlgHom R hb f = (f : PowerSeries R).evalAt b :=
  evalAtHom_apply hb f

end BoundedSMul

end PowerSeries.IsRestricted
