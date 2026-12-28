/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.FiveTermCertificate
public import TauCeti.RingTheory.BlochGroup.ModifiedBloch.Exterior

/-!
# Five-term certificates on the projective line

Including the units in the projective line takes a certified relation to a relation in
the extended presentation of Calegari–Garoufalidis–Zagier. Its image also has vanishing
antisymmetric boundary. This last fact allows passage to the cycle quotients for *both*
projective conventions, even though arbitrary extended relations need not be exterior cycles.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and
  Nahm's conjecture*, arXiv:1712.04887v3, Definition 1.1, and Ann. Sci. ENS 56 (2023),
  Definition 2.1 and Lemma 2.2.
-/

public section

namespace TauCeti

open FreeAddCommGroup

variable {F : Type*} [Field F]

/-- The comparison with the extended presentation on an arbitrary sum of unit symbols,
including the generator at one. -/
theorem extendedPreBloch.ofPreBloch_mk (z : FreeAddCommGroup Fˣ) :
    extendedPreBloch.ofPreBloch F (preBloch.mk F z) =
      extendedPreBloch.mk F (FreeAddCommGroup.map (fun u : Fˣ => (u.val : OnePoint F)) z) := by
  have h : (extendedPreBloch.ofPreBloch F).comp (preBloch.mk F) =
      (extendedPreBloch.mk F).comp (FreeAddCommGroup.map fun u : Fˣ => (u.val : OnePoint F)) := by
    refine FreeAddCommGroup.lift_ext _ _ fun u => ?_
    simp [extendedPreBloch.ofPreBloch_preBlochSymbol u.ne_zero]
  exact congr($h z)

/-- Inclusion of the unit symbols respects the antisymmetric boundary on free expressions. -/
@[simp]
theorem projAntisymBoundary_map_units (z : FreeAddCommGroup Fˣ) :
    projAntisymBoundary F (FreeAddCommGroup.map (fun u : Fˣ => (u.val : OnePoint F)) z) =
      preBloch.boundary F (preBloch.mk F z) := by
  have h : (projAntisymBoundary F).comp (FreeAddCommGroup.map fun u : Fˣ =>
      (u.val : OnePoint F)) = (preBloch.boundary F).comp (preBloch.mk F) := by
    exact FreeAddCommGroup.lift_ext _ _ fun u => by simp
  exact congr($h z)

namespace FiveTermCertificate.Valid

variable {c : FiveTermCertificate F} {z : FreeAddCommGroup Fˣ}

/-- A certified relation gives an extended five-term relation. -/
theorem map_mem_projFiveTermRelations (hc : c.Valid z) :
    FreeAddCommGroup.map (fun u : Fˣ => (u.val : OnePoint F)) z ∈ projFiveTermRelations F := by
  rw [← extendedPreBloch.mk_eq_zero_iff, ← extendedPreBloch.ofPreBloch_mk, hc.mk_eq_zero, map_zero]

/-- A certified relation gives the zero cycle class in the published convention. -/
theorem modifiedBlochGroup_cycleClass_eq_zero (hc : c.Valid z) :
    modifiedBlochGroup.cycleClass F
      ⟨FreeAddCommGroup.map (fun u : Fˣ => (u.val : OnePoint F)) z,
        projFiveTermRelations_le_ker_projBoundary hc.map_mem_projFiveTermRelations⟩ = 0 :=
  modifiedBlochGroup.cycleClass_eq_zero_iff.mpr hc.map_mem_projFiveTermRelations

/-- A certified relation gives the zero cycle class in the exterior convention. -/
theorem projExteriorBlochGroup_cycleClass_eq_zero (hc : c.Valid z) :
    projExteriorBlochGroup.cycleClass F
      ⟨FreeAddCommGroup.map (fun u : Fˣ => (u.val : OnePoint F)) z, by
        rw [AddMonoidHom.mem_ker, projExteriorBoundary_apply, projAntisymBoundary_map_units,
          hc.mk_eq_zero, map_zero, map_zero]⟩ = 0 :=
  projExteriorBlochGroup.cycleClass_eq_zero_iff.mpr hc.map_mem_projFiveTermRelations

end FiveTermCertificate.Valid

end TauCeti
