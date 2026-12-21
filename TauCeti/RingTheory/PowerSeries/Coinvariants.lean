/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.Free
public import TauCeti.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PowerSeries.Ideal
import TauCeti.Algebra.Module.Torsion.Finite
import TauCeti.RingTheory.PowerSeries.Jacobson

/-!
# Invariants and coinvariants of a power series module

For an Iwasawa module with generator acting by `1 + X`, the invariants are `M[X]` and
the coinvariants are `M / XM`. Both are finite over the coefficient ring when it is
noetherian and the module is finite over the power series ring.

The freeness criterion of Neukirch, Schmidt and Wingberg, *Cohomology of Number Fields*,
§5.3, (5.3.19)–(5.3.20), works over any commutative coefficient ring for finitely presented
modules. We use `Module.free_quotSMulTop_iff_free` and identify the quotient scalar action
via `PowerSeries.quotientSpanXAlgEquiv`.
-/

public section

namespace PowerSeries

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R⟦X⟧ M] [Module R M]
  [IsScalarTower R R⟦X⟧ M]

/-- Reduction modulo `X` makes the power series ring finite over its coefficients. -/
instance finite_quotient_span_X : Module.Finite R (R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧)}) :=
  Module.Finite.equiv (quotientSpanXAlgEquiv R R).symm.toLinearEquiv

/-- The coinvariants of a finite power series module are finite over the coefficients. -/
instance finite_quotSMulTop_X [Module.Finite R⟦X⟧ M] :
    Module.Finite R (QuotSMulTop (X : R⟦X⟧) M) :=
  (Module.isTorsionBy_quotient_element_smul M (X : R⟦X⟧)).finite_of_finite_quotient

/-- Over a noetherian coefficient ring the invariants are also finitely generated. -/
instance finite_torsionBy_X [IsNoetherianRing R] [Module.Finite R⟦X⟧ M] :
    Module.Finite R (Submodule.torsionBy R⟦X⟧ M X) :=
  (Submodule.torsionBy_isTorsionBy (M := M) (X : R⟦X⟧)).finite_of_finite_quotient

/-- A finitely presented power series module is free exactly when its invariants vanish
and its coinvariants are free over the coefficient ring. -/
theorem free_iff_torsionBy_X_eq_bot_and_free_quotSMulTop [Module.FinitePresentation R⟦X⟧ M] :
    Module.Free R⟦X⟧ M ↔
      Submodule.torsionBy R⟦X⟧ M X = ⊥ ∧ Module.Free R (QuotSMulTop (X : R⟦X⟧) M) := by
  let Q := R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧)}
  let e := (quotientSpanXAlgEquiv R R).symm.toRingEquiv
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.of_ringEquiv_symm e
  let E : QuotSMulTop (X : R⟦X⟧) M ≃ₛₗ[(e : R →+* Q)] QuotSMulTop (X : R⟦X⟧) M :=
    { AddEquiv.refl _ with
      map_smul' := fun a m ↦ by
        have he : (e : R →+* Q) a = Ideal.Quotient.mk _ (C a) :=
          quotientSpanXAlgEquiv_symm_apply a
        rw [he, Module.IsTorsionBy.mk_smul (Module.isTorsionBy_quotient_element_smul M (X : R⟦X⟧)),
          ← algebraMap_eq, algebraMap_smul]
        rfl }
  rw [← isSMulRegular_iff_torsionBy_eq_bot, Module.Free.iff_of_equiv E]
  have hX : (X : R⟦X⟧) ∈ Ring.jacobson R⟦X⟧ := mem_jacobson_iff.mpr (by simp)
  refine ⟨fun _ ↦ ⟨Module.Flat.isSMulRegular_of_nonZeroDivisors ?_, inferInstance⟩,
    fun ⟨h, hf⟩ ↦ (Module.free_quotSMulTop_iff_free _ _ hX h).mp hf⟩
  exact mem_nonZeroDivisors_iff_left.mpr fun _ h ↦ X_mul_cancel (h.trans (mul_zero X).symm)

end PowerSeries
