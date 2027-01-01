/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Congruence subgroups of units

The units congruent to one modulo an ideal form the kernel of reduction on units.
A finite residue ring gives a finite-index congruence subgroup.
-/

public section

namespace Ideal

variable {R : Type*} [CommRing R]

/-- The subgroup of units congruent to one modulo the ideal. -/
def congruenceUnits (I : Ideal R) : Subgroup Rˣ :=
  (Units.map (Ideal.Quotient.mk I).toMonoidHom).ker

/-- A unit belongs to the congruence subgroup exactly when its difference from one
is in the ideal. -/
@[simp] theorem mem_congruenceUnits_iff (I : Ideal R) (u : Rˣ) :
    u ∈ I.congruenceUnits ↔ (u : R) - 1 ∈ I := by
  rw [congruenceUnits, MonoidHom.mem_ker, ← Units.val_inj]
  simpa only [Units.coe_map, Units.val_one, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, map_one] using (Ideal.Quotient.eq (I := I) (x := (u : R)) (y := 1))

/-- Inclusion of ideals implies inclusion of their congruence subgroups. -/
theorem congruenceUnits_mono {I J : Ideal R} (h : I ≤ J) :
    I.congruenceUnits ≤ J.congruenceUnits := by
  intro u hu
  exact (J.mem_congruenceUnits_iff u).2 (h ((I.mem_congruenceUnits_iff u).1 hu))

/-- Congruence modulo an ideal with finite residue ring imposes a finite-index condition. -/
theorem finiteIndex_congruenceUnits (I : Ideal R) [Finite (R ⧸ I)] :
    I.congruenceUnits.FiniteIndex := by
  let : Finite (R ⧸ I)ˣ := Finite.of_injective _ Units.val_injective
  rw [congruenceUnits, Subgroup.finiteIndex_iff, Subgroup.index_ker]
  exact Nat.card_pos.ne'

end Ideal
