/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.RingTheory.QCalculus.Framing.Laurent

/-!
# Twisted multiplication of Laurent q-forms

The one-forms constitute a square-zero bimodule with ordinary left action and
right action twisted by dilation. This gives the product in the one-variable
framed q-de Rham model of Bhatt–Morrow–Scholze, Example 7.7.
-/

public noncomputable section

open scoped LaurentPolynomial
open TrivSqZeroExt

namespace LaurentPolynomial

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- Laurent one-forms written in the basis `dlog_q T`. The parameter controls
the right module structure. -/
@[expose] def QOneForm (_q : Rˣ) := R[T;T⁻¹]

instance : AddCommGroup (QOneForm q) := inferInstanceAs (AddCommGroup R[T;T⁻¹])

instance : Module R[T;T⁻¹] (QOneForm q) := inferInstanceAs (Module R[T;T⁻¹] R[T;T⁻¹])

instance : Module R[T;T⁻¹]ᵐᵒᵖ (QOneForm q) :=
  Module.compHom R[T;T⁻¹] (RingHom.op (qDilation q).toRingEquiv.toRingHom)

instance : SMulCommClass R[T;T⁻¹] R[T;T⁻¹]ᵐᵒᵖ (QOneForm q) where
  smul_comm x y z := (mul_assoc x (show R[T;T⁻¹] from z) (qDilation q y.unop)).symm

/-- The algebra of zero-forms and one-forms with twisted product. -/
abbrev QForms := TrivSqZeroExt R[T;T⁻¹] (QOneForm q)

/-- Inclusion of a Laurent polynomial as a zero-form. -/
def qFunction (x : R[T;T⁻¹]) : QForms q := inl x

/-- A one-form with coefficient `x` in the logarithmic basis. -/
def qForm (x : R[T;T⁻¹]) : QForms q := inr (show QOneForm q from x)

/-- The logarithmic basis one-form. -/
def qDlog : QForms q := qForm q 1

@[simp]
lemma qForm_mul_qForm (x y : R[T;T⁻¹]) : qForm q x * qForm q y = 0 :=
  inr_mul_inr _ _ _

@[simp]
lemma qFunction_mul_qForm (x y : R[T;T⁻¹]) :
    qFunction q x * qForm q y = qForm q (x * y) :=
  inl_mul_inr _ _

@[simp]
lemma qForm_mul_qFunction (x y : R[T;T⁻¹]) :
    qForm q x * qFunction q y = qForm q (x * qDilation q y) :=
  inr_mul_inl _ _

/-- The commutation relation of the logarithmic basis with a function. -/
lemma qDlog_mul_qFunction (x : R[T;T⁻¹]) :
    qDlog q * qFunction q x = qFunction q (qDilation q x) * qDlog q := by
  rw [qDlog, qForm_mul_qFunction, qFunction_mul_qForm, one_mul, mul_one]

/-- When the parameter differs from one, the basis one-form does not commute
with the Laurent variable. -/
lemma not_commute_qDlog_T (h : q ≠ 1) : ¬Commute (qDlog q) (qFunction q (T 1)) := by
  intro hc
  have e := hc.eq
  rw [qDlog, qForm_mul_qFunction, qFunction_mul_qForm, one_mul, mul_one,
    qDilation_T, zpow_one, smul_eq_C_mul] at e
  have he : C (q : R) * T 1 = T 1 := inr_injective e
  apply h
  apply Units.ext
  have hh : C (q : R) = (1 : R[T;T⁻¹]) :=
    (isUnit_T 1).mul_right_cancel (he.trans (one_mul _).symm)
  have heq := congrArg (fun p : R[T;T⁻¹] ↦ p.coeff 0) hh
  change Finsupp.single (0 : ℤ) (q : R) 0 = Finsupp.single (0 : ℤ) (1 : R) 0 at heq
  simpa only [Finsupp.single_eq_same, Units.val_one] using heq

/-- The differential acts on functions by the logarithmic q-derivative
and kills all one-forms. -/
def qExteriorDerivative : QForms q →+ QForms q where
  toFun x := qForm q (qLogDerivative q x.fst)
  map_zero' := by rw [fst_zero, map_zero]; exact inr_zero _
  map_add' x y := by rw [fst_add, map_add]; exact inr_add _ _ _

@[simp]
lemma qExteriorDerivative_qFunction (x : R[T;T⁻¹]) :
    qExteriorDerivative q (qFunction q x) = qForm q (qLogDerivative q x) := (rfl)

@[simp]
lemma qExteriorDerivative_qForm (x : R[T;T⁻¹]) : qExteriorDerivative q (qForm q x) = 0 := by
  change qForm q (qLogDerivative q 0) = 0
  rw [map_zero]
  exact inr_zero _

@[simp]
lemma qExteriorDerivative_sq (x : QForms q) :
    qExteriorDerivative q (qExteriorDerivative q x) = 0 :=
  qExteriorDerivative_qForm q _

/-- The exterior differential obeys the Leibniz rule. The sign on a one-form
has no effect, since the product of two one-forms is zero. -/
lemma qExteriorDerivative_mul (x y : QForms q) :
    qExteriorDerivative q (x * y) =
      qExteriorDerivative q x * y + x * qExteriorDerivative q y := by
  refine TrivSqZeroExt.ext ?_ ?_
  · change (0 : R[T;T⁻¹]) = 0 * y.fst + x.fst * 0
    simp
  · change qLogDerivative q (x.fst * y.fst) =
      (0 * (show R[T;T⁻¹] from y.snd) + qLogDerivative q x.fst * qDilation q y.fst) +
        (x.fst * qLogDerivative q y.fst + (show R[T;T⁻¹] from x.snd) * qDilation q 0)
    rw [zero_mul, zero_add, map_zero, mul_zero, add_zero, mul_comm x.fst y.fst,
      qLogDerivative_mul, add_comm, mul_comm (qDilation q y.fst), mul_comm (qLogDerivative q y.fst)]

end LaurentPolynomial
