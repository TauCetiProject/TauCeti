/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Morita.AlgEquiv
import TauCeti.RingTheory.Morita.Progenerator

/-!
# Morita equivalence of opposite algebras

An equivalence of left module categories also gives an equivalence of right module categories.
This allows one to transfer two-sided conditions one side at a time.

By `TauCeti.isMoritaEquivalent_iff_exists_progenerator`, the second algebra is the opposite
of the endomorphism ring of a progenerator over the first. The same module is a progenerator
over that endomorphism ring, and `TauCeti.algEquivEndEndOfIsGenerator` identifies its double
centralizer with the first algebra. This is the progenerator description of Morita equivalence
as in T. Y. Lam, *Lectures on Modules and Rings*, §18.
-/

public section

namespace IsMoritaEquivalent

open TauCeti

universe u v

variable {R : Type*} [CommSemiring R]

private theorem mulOpposite_of_same_universe {A B : Type u} [Ring A] [Ring B] [Algebra R A]
    [Algebra R B] (h : IsMoritaEquivalent R A B) : IsMoritaEquivalent R Aᵐᵒᵖ Bᵐᵒᵖ := by
  obtain ⟨P, _, _, _, _, _, _, _, ⟨e⟩⟩ := (isMoritaEquivalent_iff_exists_progenerator R A B).mp h
  let f := AlgEquiv.op (algEquivEndEndOfIsGenerator A P R)
  let g := (AlgEquiv.op e).trans (AlgEquiv.opOp R (Module.End A P)).symm
  have hP := isMoritaEquivalent_moduleEnd_mulOpposite R (A := Module.End A P) P
  exact (of_algEquiv R f).trans R ((hP.symm R).trans R (of_algEquiv R g.symm))

/-- **The opposite algebras of Morita equivalent algebras are Morita equivalent** over the
same commutative base. -/
theorem mulOpposite {A : Type u} {B : Type v} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    (h : IsMoritaEquivalent R A B) : IsMoritaEquivalent R Aᵐᵒᵖ Bᵐᵒᵖ := by
  -- The progenerator criterion uses one universe for both algebras.
  let a : ULift.{v} A ≃ₐ[R] A := ULift.algEquiv
  let b : ULift.{u} B ≃ₐ[R] B := ULift.algEquiv
  have h' := (a.isMoritaEquivalent_iff b).mpr h
  exact (a.op.isMoritaEquivalent_iff b.op).mp h'.mulOpposite_of_same_universe

end IsMoritaEquivalent
