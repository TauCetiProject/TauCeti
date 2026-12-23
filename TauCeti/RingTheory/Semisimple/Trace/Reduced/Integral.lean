/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import TauCeti.RingTheory.Semisimple.Trace.Reduced
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Algebra.CentralSimple.ReducedTrace.Integral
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
  [IsScalarTower R F B] [FiniteDimensional F B]

/-- The simple case of `isIntegral_semisimpleReducedTrace`, by passing to the centre. -/
private theorem isIntegral_semisimpleReducedTrace_of_isSimpleRing [IsSimpleRing B] {b : B}
    (hb : IsIntegral R b) : IsIntegral R (semisimpleReducedTrace F B b) := by
  let Z := Subring.center B
  let : Field Z := (IsSimpleRing.isField_center B).toField
  let : Algebra F Z := ((algebraMap F B).codRestrict (Subring.center B) fun x ↦
    Subring.mem_center_iff.mpr fun y ↦ (Algebra.commutes x y).symm).toAlgebra
  have : IsScalarTower F Z B := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra R Z := Algebra.compHom Z (algebraMap R F)
  have : IsScalarTower R F Z := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R Z B := .of_algebraMap_eq fun r ↦ IsScalarTower.algebraMap_apply R F B r
  have : Algebra.IsCentral Z B := ⟨fun x hx ↦ Algebra.mem_bot.mpr
    ⟨⟨x, Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hx)⟩, rfl⟩⟩
  have : FiniteDimensional F Z :=
    .of_injective (IsScalarTower.toAlgHom F Z B).toLinearMap Subtype.val_injective
  have : FiniteDimensional Z B := Module.Finite.of_restrictScalars_finite F Z B
  by_cases hdeg : (deg Z B : F) = 0
  · -- The definition of the reduced trace inverts the degree, and `0⁻¹ = 0` in `F`.
    rw [semisimpleReducedTrace_eq_inv_deg_mul_trace_of_isScalarTower Z, hdeg, inv_zero, zero_mul]
    exact isIntegral_zero
  · rw [semisimpleReducedTrace_eq_trace_reducedTrace_of_ne_zero Z hdeg]
    exact Algebra.isIntegral_trace (isIntegral_reducedTrace hb)

/-- **Reduced traces of integral elements are integral.** Let `F` be a field which is an algebra
over `R`, and `B` a finite-dimensional semisimple `F`-algebra. The reduced trace of an element of
`B` integral over `R` is integral over `R`. -/
theorem isIntegral_semisimpleReducedTrace [IsSemisimpleRing B] {b : B} (hb : IsIntegral R b) :
    IsIntegral R (semisimpleReducedTrace F B b) := by
  classical
  obtain ⟨n, D, d, _, _, _, _, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite F B
  let (i : Fin n) : Algebra R (D i) := Algebra.compHom (D i) (algebraMap R F)
  have (i : Fin n) : IsScalarTower R F (D i) := .of_algebraMap_eq fun _ ↦ rfl
  rw [← semisimpleReducedTrace_algEquiv e, semisimpleReducedTrace_pi]
  refine IsIntegral.sum _ fun i _ ↦ isIntegral_semisimpleReducedTrace_of_isSimpleRing ?_
  exact hb.map ((Pi.evalAlgHom R (fun i ↦ Matrix (Fin (d i)) (Fin (d i)) (D i)) i).comp
    (e.restrictScalars R).toAlgHom)

end TauCeti.Algebra
