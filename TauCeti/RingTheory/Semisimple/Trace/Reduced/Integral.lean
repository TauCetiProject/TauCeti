/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import TauCeti.RingTheory.Semisimple.Trace.Reduced
import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Algebra.CentralSimple.ReducedTrace.Integral
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.RingTheory.Semisimple.Trace.Reduced.Functorial

/-!
# Integrality of the reduced trace of a semisimple algebra

Let `F` be a field which is an algebra over a commutative ring `R`, and `B` a finite-dimensional
semisimple `F`-algebra. The reduced trace of an element of `B` integral over `R` is integral over
`R` (`TauCeti.Algebra.isIntegral_semisimpleReducedTrace`). For a simple algebra whose degree is
nonzero in `F` it is the trace from the centre of the reduced trace over the centre, which is
integral by the central simple case. If the degree is zero in `F`, then
`TauCeti.Algebra.semisimpleReducedTrace` is zero by definition. The general case follows by the
Wedderburn-Artin theorem.
-/

public section

open Module

namespace TauCeti.Algebra

variable {R F B : Type*} [CommRing R] [Field F] [Algebra R F] [Ring B] [Algebra F B] [Algebra R B]
  [IsScalarTower R F B]

/-- The case of `isIntegral_semisimpleReducedTrace` for a simple algebra which is central over a
finite extension `Z` of `F`. -/
private theorem isIntegral_semisimpleReducedTrace_of_isCentral (Z : Type*) [Field Z] [Algebra F Z]
    [Algebra Z B] [IsScalarTower F Z B] [Algebra.IsCentral Z B] [IsSimpleRing B]
    [FiniteDimensional F Z] [FiniteDimensional Z B] {b : B} (hb : IsIntegral R b) :
    IsIntegral R (semisimpleReducedTrace F B b) := by
  let : Algebra R Z := Algebra.compHom Z (algebraMap R F)
  have : IsScalarTower R F Z := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R Z B := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R F Z, ← IsScalarTower.algebraMap_apply F Z B,
      ← IsScalarTower.algebraMap_apply R F B]
  by_cases hdeg : (deg Z B : F) = 0
  · -- The definition of the reduced trace inverts the degree, and `0⁻¹ = 0` in `F`.
    rw [semisimpleReducedTrace_eq_inv_deg_mul_trace_of_isScalarTower Z, hdeg, inv_zero, zero_mul]
    exact isIntegral_zero
  · rw [semisimpleReducedTrace_eq_trace_reducedTrace_of_ne_zero Z hdeg]
    exact Algebra.isIntegral_trace (isIntegral_reducedTrace hb)

/-- **Reduced traces of integral elements are integral.** Let `F` be a field which is an algebra
over `R`, and `B` a finite-dimensional semisimple `F`-algebra. The reduced trace of an element of
`B` integral over `R` is integral over `R`. -/
theorem isIntegral_semisimpleReducedTrace [FiniteDimensional F B] [IsSemisimpleRing B] {b : B}
    (hb : IsIntegral R b) :
    IsIntegral R (semisimpleReducedTrace F B b) := by
  classical
  obtain ⟨n, D, d, _, _, _, _, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite F B
  let (i : Fin n) : Algebra R (D i) := Algebra.compHom (D i) (algebraMap R F)
  have (i : Fin n) : IsScalarTower R F (D i) := .of_algebraMap_eq fun _ ↦ rfl
  rw [← semisimpleReducedTrace_algEquiv e, semisimpleReducedTrace_pi]
  refine IsIntegral.sum _ fun i _ ↦ ?_
  have := Subalgebra.finite_centerAlgebra_of_finite (R := F) (A := D i)
  refine isIntegral_semisimpleReducedTrace_of_isCentral (Subalgebra.center F (D i)) ?_
  exact hb.map ((Pi.evalAlgHom R (fun i ↦ Matrix (Fin (d i)) (Fin (d i)) (D i)) i).comp
    (e.restrictScalars R).toAlgHom)

end TauCeti.Algebra
