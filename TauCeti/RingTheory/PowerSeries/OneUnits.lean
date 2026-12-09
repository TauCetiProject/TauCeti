/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Jet
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Constant-one units of formal power series

The kernel of the constant-coefficient map on units consists of the series in
`1 + X R⟦X⟧`. Reduction takes these units to the constant-one units of the jet algebras.
-/

public section

open scoped PowerSeries

namespace PowerSeries

section Semiring

variable {R : Type*} [Semiring R]

/-- The subgroup of units with constant coefficient one. -/
noncomputable def oneUnits (R : Type*) [Semiring R] : Subgroup R⟦X⟧ˣ :=
  (Units.map (constantCoeff (R := R)).toMonoidHom).ker

/-- Membership in the constant-one subgroup is detected by the constant coefficient. -/
@[simp] theorem mem_oneUnits_iff (u : R⟦X⟧ˣ) :
    u ∈ oneUnits R ↔ constantCoeff (u : R⟦X⟧) = 1 := by
  simp only [oneUnits, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one]
  rfl

/-- A bundled constant-one unit has constant coefficient one. -/
@[simp] theorem constantCoeff_val_oneUnits (u : oneUnits R) : constantCoeff (u.val : R⟦X⟧) = 1 :=
  (mem_oneUnits_iff u.val).mp u.property

namespace oneUnits

/-- Applying a ring homomorphism to the coefficients of a constant-one series unit. -/
noncomputable def map {S : Type*} [Semiring S] (f : R →+* S) : oneUnits R →* oneUnits S :=
  ((Units.map (PowerSeries.map f : R⟦X⟧ →* S⟦X⟧)).comp (oneUnits R).subtype).codRestrict _
    fun u ↦ by
      simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, mem_oneUnits_iff, Units.coe_map,
        MonoidHom.coe_ofClass]
      rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
        constantCoeff_val_oneUnits, map_one]

/-- Coefficientwise mapping of constant-one units acts by the ordinary series map. -/
@[simp] theorem val_map {S : Type*} [Semiring S] (f : R →+* S) (u : oneUnits R) :
    ((map f u).val : S⟦X⟧) = PowerSeries.map f (u.val : R⟦X⟧) := (rfl)

end oneUnits
end Semiring

namespace oneUnits

/-- A series with constant coefficient one, regarded as a unit. -/
noncomputable def ofSeries {R : Type*} [Ring R] (f : R⟦X⟧) (hf : constantCoeff f = 1) :
    oneUnits R :=
  let hu := isUnit_iff_constantCoeff.mpr (hf.symm ▸ isUnit_one)
  ⟨hu.unit, (mem_oneUnits_iff _).mpr (hu.unit_spec.symm ▸ hf)⟩

/-- The underlying series of `ofSeries` is the given series. -/
@[simp] theorem val_ofSeries {R : Type*} [Ring R] (f : R⟦X⟧) (hf : constantCoeff f = 1) :
    ((ofSeries f hf).val : R⟦X⟧) = f :=
  IsUnit.unit_spec _

variable {R : Type*} [CommRing R]

/-- Reduction of a constant-one unit modulo `X ^ (N + 1)`. -/
noncomputable def toJet (N : ℕ) : oneUnits R →* jetOneUnits R N :=
  ((Units.map (jet R (N + 1) : R⟦X⟧ →* _)).comp (oneUnits R).subtype).codRestrict _
    fun u ↦ by simp [jetConstantCoeff_jet]

/-- The underlying class of a reduced unit is the jet of its series. -/
@[simp] theorem val_toJet (N : ℕ) (u : oneUnits R) :
    ((toJet N u).val : AdjoinRoot (Polynomial.X ^ (N + 1) : Polynomial R)) =
      jet R (N + 1) (u.val : R⟦X⟧) := (rfl)

/-- A constant-one series unit is determined by its reductions to all finite jets. -/
theorem ext_of_toJet {u v : oneUnits R} (h : ∀ N, toJet N u = toJet N v) : u = v := by
  apply Subtype.ext
  apply Units.ext
  apply PowerSeries.ext
  intro n
  have hn := congrArg (fun z : jetOneUnits R n ↦ z.val.val) (h n)
  simp only [val_toJet] at hn
  exact jet_eq_jet_iff.mp hn n (Nat.lt_succ_self n)

end oneUnits
end PowerSeries
