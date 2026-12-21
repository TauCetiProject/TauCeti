/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.Free
public import TauCeti.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import TauCeti.Algebra.Module.Torsion.Finite
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.RingTheory.AdicCompletion.Regular.Basis

/-!
# Invariants and coinvariants of a power series module

For an Iwasawa module with generator acting by `1 + X`, the invariants are `M[X]` and
the coinvariants are `M / XM`. Both are finite over the coefficient ring when it is
noetherian and the module is finite over the power series ring.

The freeness criterion of Neukirch, Schmidt and Wingberg, *Cohomology of Number Fields*,
§5.3, (5.3.19)–(5.3.20), works over any commutative coefficient ring for finitely generated
modules. We lift a basis modulo `X`, using `X`-adic separatedness for linear independence
and Nakayama's lemma for spanning.
-/

public section

namespace PowerSeries

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R⟦X⟧ M] [Module R M]
  [IsScalarTower R R⟦X⟧ M]

/-- The coinvariants of a finite power series module are finite over the coefficients. -/
instance finite_quotSMulTop_X [Module.Finite R⟦X⟧ M] :
    Module.Finite R (QuotSMulTop (X : R⟦X⟧) M) :=
  (Module.isTorsionBy_quotient_element_smul M (X : R⟦X⟧)).finite_of_finite_quotient

/-- The invariants of a noetherian power series module are finite over the coefficients. -/
instance finite_torsionBy_X [IsNoetherian R⟦X⟧ M] :
    Module.Finite R (Submodule.torsionBy R⟦X⟧ M X) :=
  (Submodule.torsionBy_isTorsionBy (M := M) (X : R⟦X⟧)).finite_of_finite_quotient

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- A finitely generated power series module is free exactly when its invariants vanish
and its coinvariants are free over the coefficient ring. -/
theorem free_iff_torsionBy_X_eq_bot_and_free_quotSMulTop [Module.Finite R⟦X⟧ M] :
    Module.Free R⟦X⟧ M ↔
      Submodule.torsionBy R⟦X⟧ M X = ⊥ ∧ Module.Free R (QuotSMulTop (X : R⟦X⟧) M) := by
  let I := Ideal.span {(X : R⟦X⟧)}
  rw [← isSMulRegular_iff_torsionBy_eq_bot,
    Module.Free.iff_of_equiv (quotSMulTopXSemilinearEquiv R M)]
  constructor
  · intro
    exact ⟨Module.Flat.isSMulRegular_of_nonZeroDivisors
      (MvPowerSeries.X_mem_nonZeroDivisors (i := ())), inferInstance⟩
  rintro ⟨h, hf⟩
  let b := (Module.Free.chooseBasis (R⟦X⟧ ⧸ I) (QuotSMulTop (X : R⟦X⟧) M)).map
    (QuotSMulTop.quotSpanSingletonSMulTopEquiv (X : R⟦X⟧) M).symm
  choose v hv using fun i ↦ Submodule.Quotient.mk_surjective _ (b i)
  refine Module.Free.of_basis (Module.Basis.mk (b.linearIndependent_lift v hv rfl h) ?_)
  apply Submodule.le_of_map_mkQ_le_map_mkQ_of_le_jacobson Module.Finite.fg_top
    (IsAdicComplete.le_jacobson I)
  rw [Submodule.map_mkQ_span_eq_restrictScalars_span (J := I) hv, b.span_eq]
  exact le_top

end PowerSeries
