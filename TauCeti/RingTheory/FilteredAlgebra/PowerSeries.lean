/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.FilteredAlgebra.Algebra
public import TauCeti.RingTheory.FilteredAlgebra.Exp.Basic
public import TauCeti.RingTheory.PowerSeries.Jet.Basic
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Evaluation of power series in filtered completions

Let `F` be a filtration of an `R`-algebra `A` and `x` an element of the first ideal of its
completion. The projection of `x` is nilpotent in every finite quotient `A ⧸ F.ideal (k + 1)`, so a
power series `f` has a value `f(x)` in the completion: at order `k` it is the truncation of `f`
below `k + 1` evaluated at the projection of `x`. This gives the algebra homomorphism
`TauCeti.AlgFiltration.evalCompletion` from `R⟦X⟧` to the completion, the only one sending `X` to
`x`. Series without constant term take values in the first completion ideal, and over a rational
algebra the exponential of such a series is sent to the completed exponential of its value.

These values are the completed elements `f(z^n)` of coefficient algebras by which wall-crossing
automorphisms multiply monomials.

Evaluation of power series at `z^n` in the completed positive subalgebra of a quantum torus
(`TauCeti.Algebra.QuantumTorus.RayAction`) is the case of the filtration
`TauCeti.QuantumTorus.positiveFiltration`.

## Main definitions

* `TauCeti.AlgFiltration.evalCompletion`: evaluation of power series at `x` in the completion.

## Main results

* `TauCeti.AlgFiltration.projection_evalCompletion`: the finite-order values are truncations.
* `TauCeti.AlgFiltration.projection_evalCompletion_toCompletion`: the finite-order values at the
  image of an element of `A`.
* `TauCeti.AlgFiltration.eq_evalCompletion_of_apply_X`: uniqueness of the evaluation.
* `TauCeti.AlgFiltration.evalCompletion_subst_exp`: `(exp g)(x)` is the completed exponential of
  `g(x)`.
-/

public section

open PowerSeries

namespace TauCeti.AlgFiltration

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (F : AlgFiltration A)
  {x : F.completion} (hx : x ∈ F.completionIdeal 1)

-- Evaluation at the nilpotent order-`k` projection of `x`.
private noncomputable def evalQuotient (k : ℕ) : R⟦X⟧ →ₐ[R] A ⧸ F.ideal (k + 1) :=
  aevalOfPowEqZero (F.projection k x) (F.projection_pow_eq_zero hx k)

private theorem factor_evalQuotient {k l : ℕ} (h : k ≤ l) :
    (Ideal.Quotient.factorₐ R (F.antitone (Nat.add_le_add_right h 1))).comp
        (evalQuotient F hx l) = evalQuotient F hx k := by
  refine AlgHom.ext fun f ↦ ?_
  rw [AlgHom.comp_apply, evalQuotient, evalQuotient, map_aevalOfPowEqZero]
  simp only [Ideal.Quotient.factorₐ_apply, F.factor_projection h]
  rw [aevalOfPowEqZero_congr _ (F.projection_pow_eq_zero hx k)]

/-- Evaluation of power series at an element `x` of the first completion ideal. At order `k` a
series is sent to its truncation below `k + 1` evaluated at the order-`k` projection of `x`
(`TauCeti.AlgFiltration.projection_evalCompletion`). -/
noncomputable def evalCompletion : R⟦X⟧ →ₐ[R] F.completion :=
  F.liftₐ (evalQuotient F hx) fun h ↦ factor_evalQuotient F hx h

private theorem projection_evalCompletion_eq_evalQuotient (k : ℕ) (f : R⟦X⟧) :
    F.projection k (F.evalCompletion hx f) = evalQuotient F hx k f :=
  F.projection_liftₐ _ _ k f

/-- The order-`k` projection of `f(x)` is the truncation of `f` below `k + 1` evaluated at the
order-`k` projection of `x`. -/
@[simp]
theorem projection_evalCompletion (k : ℕ) (f : R⟦X⟧) :
    F.projection k (F.evalCompletion hx f) =
      Polynomial.aeval (F.projection k x) (trunc (k + 1) f) := by
  rw [projection_evalCompletion_eq_evalQuotient, evalQuotient, aevalOfPowEqZero_apply]

/-- At the image of an element `a` of `A`, the order-`k` projection of `f(a)` is the class of the
truncation of `f` below `k + 1` evaluated at `a`. -/
theorem projection_evalCompletion_toCompletion {a : A}
    (ha : F.toCompletion a ∈ F.completionIdeal 1) (k : ℕ) (f : R⟦X⟧) :
    F.projection k (F.evalCompletion ha f) =
      Ideal.Quotient.mk (F.ideal (k + 1)) (Polynomial.aeval a (trunc (k + 1) f)) := by
  rw [projection_evalCompletion, projection_toCompletion, ← Ideal.Quotient.mkₐ_eq_mk R,
    Polynomial.aeval_algHom_apply]

/-- Evaluation sends the variable to `x`. -/
@[simp]
theorem evalCompletion_X : F.evalCompletion (R := R) hx X = x := by
  refine F.completion_ext fun k ↦ ?_
  rw [projection_evalCompletion_eq_evalQuotient, evalQuotient, aevalOfPowEqZero_X]

/-- An algebra homomorphism from power series to the completion sending `X` to `x` is the
evaluation at `x`. -/
theorem eq_evalCompletion_of_apply_X {φ : R⟦X⟧ →ₐ[R] F.completion} (hφ : φ X = x) :
    φ = F.evalCompletion hx := by
  refine AlgHom.ext fun f ↦ F.completion_ext fun k ↦ ?_
  have hX : ((F.projectionₐ (R := R) k).comp φ) X = F.projection k x := by
    simp [hφ]
  rw [projection_evalCompletion_eq_evalQuotient, evalQuotient, ← projectionₐ_apply (R := R),
    ← AlgHom.comp_apply,
    eq_aevalOfPowEqZero ((F.projectionₐ k).comp φ) (hX ▸ F.projection_pow_eq_zero hx k)]
  simp only [hX]

/-- A series without constant term takes a value in the first completion ideal. -/
theorem evalCompletion_mem_completionIdeal_one {f : R⟦X⟧} (hf : constantCoeff f = 0) :
    F.evalCompletion hx f ∈ F.completionIdeal 1 := by
  obtain ⟨g, rfl⟩ := X_dvd_iff.mpr hf
  rw [map_mul, evalCompletion_X]
  exact Ideal.mul_mem_right _ _ hx

/-- Over a rational algebra, the value of the exponential `exp g` of a series without constant
term is the completed exponential of the value of `g`. -/
theorem evalCompletion_subst_exp [Algebra ℚ R] [Algebra ℚ A] {g : R⟦X⟧}
    (hg : constantCoeff g = 0) :
    F.evalCompletion hx ((exp R).subst g) =
      F.completedExp ⟨F.evalCompletion hx g, F.evalCompletion_mem_completionIdeal_one hx hg⟩ := by
  refine F.completion_ext fun k ↦ ?_
  have hpow := F.projection_pow_eq_zero (F.evalCompletion_mem_completionIdeal_one hx hg) k
  have hval : aevalOfPowEqZero (R := R) (F.projection k x) (F.projection_pow_eq_zero hx k) g =
      F.projection k (F.evalCompletion hx g) :=
    (projection_evalCompletion_eq_evalQuotient F hx k g).symm
  rw [projection_completedExp, projection_evalCompletion_eq_evalQuotient, evalQuotient,
    aevalOfPowEqZero_subst _ hg, hval, IsNilpotent.exp_eq_sum hpow, aeval_trunc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_exp, one_div, algebraMap_smul]

end TauCeti.AlgFiltration
