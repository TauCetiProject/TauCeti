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

/-!
# Evaluation of power series in filtered completions

Let `F` be a filtration of an `R`-algebra `A` and `x` an element of its first ideal. The class of
`x` is nilpotent in every finite quotient `A ⧸ F.ideal (k + 1)`, so a power series `f` has a value
`f(x)` in the completion: at order `k` it is the class of the truncation of `f` below `k + 1`
evaluated at `x`. This gives the algebra homomorphism `TauCeti.AlgFiltration.evalCompletion`
from `R⟦X⟧` to the completion, the only one sending `X` to `x`. Series without constant term take
values in the first completion ideal, and over a rational algebra the exponential of such a series
is sent to the completed exponential of its value.

These values are the completed elements `f(z^n)` of coefficient algebras by which wall-crossing
automorphisms multiply monomials.

The construction is adapted from the evaluation of power series at `z^n` in the completed positive
subalgebra of a quantum torus, which `TauCeti.Algebra.QuantumTorus.RayAction` used to define for
the single filtration `TauCeti.QuantumTorus.positiveFiltration`; that module now uses this general
evaluation.

## Main definitions

* `TauCeti.AlgFiltration.evalCompletion`: evaluation of power series at `x` in the completion.

## Main results

* `TauCeti.AlgFiltration.projection_evalCompletion`: the finite-order values are truncations.
* `TauCeti.AlgFiltration.eq_evalCompletion_of_apply_X`: uniqueness of the evaluation.
* `TauCeti.AlgFiltration.evalCompletion_mul_evalCompletion_invOfUnit`: `G(x) G⁻¹(x) = 1` for `G`
  with constant coefficient one.
* `TauCeti.AlgFiltration.evalCompletion_subst_exp`: `(exp g)(x)` is the completed exponential of
  `g(x)`.
-/

public section

open PowerSeries

namespace TauCeti.AlgFiltration

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (F : AlgFiltration A)
  {x : A} (hx : x ∈ F.ideal 1)

-- Evaluation at the nilpotent class of `x` in the order-`k` quotient.
private noncomputable def evalQuotient (k : ℕ) : R⟦X⟧ →ₐ[R] A ⧸ F.ideal (k + 1) :=
  aevalOfPowEqZero (Ideal.Quotient.mk _ x) (F.mk_pow_eq_zero_of_mem_ideal_one hx (k + 1))

private theorem factor_evalQuotient {k l : ℕ} (h : k ≤ l) :
    (Ideal.Quotient.factorₐ R (F.antitone (Nat.add_le_add_right h 1))).comp
        (evalQuotient F hx l) = evalQuotient F hx k := by
  refine AlgHom.ext fun f ↦ ?_
  rw [AlgHom.comp_apply, evalQuotient, evalQuotient, map_aevalOfPowEqZero]
  simp only [Ideal.Quotient.factorₐ_apply_mk]
  rw [aevalOfPowEqZero_congr _ (F.mk_pow_eq_zero_of_mem_ideal_one hx (k + 1))]

/-- Evaluation of power series at an element `x` of the first filtration ideal, with values in the
completion. At order `k` a series is sent to the class of its truncation below `k + 1` evaluated
at `x` (`TauCeti.AlgFiltration.projection_evalCompletion`). -/
noncomputable def evalCompletion : R⟦X⟧ →ₐ[R] F.completion :=
  F.liftₐ (evalQuotient F hx) fun h ↦ factor_evalQuotient F hx h

private theorem projection_evalCompletion_eq_evalQuotient (k : ℕ) (f : R⟦X⟧) :
    F.projection k (F.evalCompletion hx f) = evalQuotient F hx k f :=
  F.projection_liftₐ _ _ k f

/-- The order-`k` projection of `f(x)` is the class of the truncation of `f` below `k + 1`
evaluated at `x`. -/
@[simp]
theorem projection_evalCompletion (k : ℕ) (f : R⟦X⟧) :
    F.projection k (F.evalCompletion hx f) =
      Ideal.Quotient.mk (F.ideal (k + 1)) (Polynomial.aeval x (trunc (k + 1) f)) := by
  rw [projection_evalCompletion_eq_evalQuotient, evalQuotient, aevalOfPowEqZero_apply,
    ← Ideal.Quotient.mkₐ_eq_mk R, Polynomial.aeval_algHom_apply]

/-- Evaluation sends the variable to the image of `x` in the completion. -/
@[simp]
theorem evalCompletion_X : F.evalCompletion (R := R) hx X = F.toCompletion x := by
  refine F.completion_ext fun k ↦ ?_
  rw [projection_evalCompletion_eq_evalQuotient, evalQuotient, aevalOfPowEqZero_X,
    projection_toCompletion]

/-- An algebra homomorphism from power series to the completion sending `X` to the image of `x` is
the evaluation at `x`. -/
theorem eq_evalCompletion_of_apply_X {φ : R⟦X⟧ →ₐ[R] F.completion}
    (hφ : φ X = F.toCompletion x) : φ = F.evalCompletion hx := by
  refine AlgHom.ext fun f ↦ F.completion_ext fun k ↦ ?_
  have hX : ((F.projectionₐ (R := R) k).comp φ) X = Ideal.Quotient.mk _ x := by
    simp [hφ, projection_toCompletion]
  rw [projection_evalCompletion_eq_evalQuotient, evalQuotient, ← projectionₐ_apply (R := R),
    ← AlgHom.comp_apply,
    eq_aevalOfPowEqZero ((F.projectionₐ k).comp φ)
      (hX ▸ F.mk_pow_eq_zero_of_mem_ideal_one hx (k + 1))]
  simp only [hX]

/-- For `G` with constant coefficient one, `G(x) * G.invOfUnit 1 (x) = 1`. -/
theorem evalCompletion_mul_evalCompletion_invOfUnit {G : R⟦X⟧} (hG : constantCoeff G = 1) :
    F.evalCompletion hx G * F.evalCompletion hx (G.invOfUnit 1) = 1 := by
  rw [← map_mul, mul_invOfUnit G 1 hG, map_one]

/-- For `G` with constant coefficient one, `G.invOfUnit 1 (x) * G(x) = 1`. -/
theorem evalCompletion_invOfUnit_mul_evalCompletion {G : R⟦X⟧} (hG : constantCoeff G = 1) :
    F.evalCompletion hx (G.invOfUnit 1) * F.evalCompletion hx G = 1 := by
  rw [← map_mul, invOfUnit_mul G 1 hG, map_one]

/-- A series without constant term takes a value in the first completion ideal. -/
theorem evalCompletion_mem_completionIdeal_one {f : R⟦X⟧} (hf : constantCoeff f = 0) :
    F.evalCompletion hx f ∈ F.completionIdeal 1 := by
  obtain ⟨g, rfl⟩ := X_dvd_iff.mpr hf
  rw [map_mul, evalCompletion_X]
  exact Ideal.mul_mem_right _ _ ((F.toCompletion_mem_completionIdeal_iff 1 x).mpr hx)

/-- Over a rational algebra, the value of the exponential `exp g` of a series without constant
term is the completed exponential of the value of `g`. -/
theorem evalCompletion_subst_exp [Algebra ℚ R] [Algebra ℚ A] {g : R⟦X⟧}
    (hg : constantCoeff g = 0) :
    F.evalCompletion hx ((exp R).subst g) =
      F.completedExp ⟨F.evalCompletion hx g, F.evalCompletion_mem_completionIdeal_one hx hg⟩ := by
  refine F.completion_ext fun k ↦ ?_
  have hpow := F.projection_pow_eq_zero (F.evalCompletion_mem_completionIdeal_one hx hg) k
  have hval : aevalOfPowEqZero (R := R) (Ideal.Quotient.mk _ x)
      (F.mk_pow_eq_zero_of_mem_ideal_one hx (k + 1)) g = F.projection k (F.evalCompletion hx g) :=
    (projection_evalCompletion_eq_evalQuotient F hx k g).symm
  rw [projection_completedExp, projection_evalCompletion_eq_evalQuotient, evalQuotient,
    aevalOfPowEqZero_subst _ hg, hval, IsNilpotent.exp_eq_sum hpow,
    Polynomial.aeval_eq_sum_range' (natDegree_trunc_lt _ k)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [coeff_trunc, ite_eq_left (Finset.mem_range.mp hj), coeff_exp, one_div, algebraMap_smul]

end TauCeti.AlgFiltration
