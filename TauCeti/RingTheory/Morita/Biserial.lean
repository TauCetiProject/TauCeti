/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Biserial.Basic
public import TauCeti.RingTheory.Morita.Opposite
import TauCeti.Algebra.Category.ModuleCat.Equivalence
import TauCeti.Algebra.Category.ModuleCat.Indecomposable

/-!
# Morita invariance of biseriality

An equivalence of module categories identifies the finitely generated indecomposable projectives.
The order isomorphism `CategoryTheory.Equivalence.submoduleOrderIso` preserves the Jacobson
radical and its decomposition into two uniserial branches meeting in zero or a simple submodule.
This gives invariance of left biseriality. Applying the same argument to opposite algebras
via `IsMoritaEquivalent.mulOpposite` gives invariance of biseriality on both sides.
-/

public section

open CategoryTheory TauCeti

universe u u' v v'

namespace CategoryTheory.Equivalence

variable {A : Type u} [Ring A] {B : Type u'} [Ring B] [Small.{v} A] [Small.{v'} B]
  (e : ModuleCat.{v} A ≌ ModuleCat.{v'} B)

include e in
private theorem isLeftBiserial_of_equivalence (h : IsLeftBiserial B) : IsLeftBiserial A := by
  rw [isLeftBiserial_iff_of_small.{u, v} A]
  intro P _ _ _ _ hP
  let M := ModuleCat.of A P
  have hM : Indecomposable M := (indecomposable_iff_isIndecomposableModule M).mpr hP
  have := (e.finite_functor_obj_iff M).mpr inferInstance
  have := (e.projective_functor_obj_iff M).mpr inferInstance
  apply (e.submoduleOrderIso M).hasBiserialRadical_iff.mp
  exact h.hasBiserialRadical ((indecomposable_iff_isIndecomposableModule _).mp
    (e.indecomposable_functor_obj hM))

include e in
/-- An equivalence of left module categories preserves and reflects left biseriality, with
modules in any universes in which the respective rings are small. -/
theorem isLeftBiserial_iff : IsLeftBiserial A ↔ IsLeftBiserial B :=
  ⟨e.symm.isLeftBiserial_of_equivalence, e.isLeftBiserial_of_equivalence⟩

end CategoryTheory.Equivalence

namespace IsMoritaEquivalent

variable {R : Type*} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
  {B : Type u'} [Ring B] [Algebra R B]

/-- Morita equivalent algebras are left biserial simultaneously. -/
theorem isLeftBiserial_iff (h : IsMoritaEquivalent R A B) :
    IsLeftBiserial A ↔ IsLeftBiserial B :=
  h.cond.some.eqv.isLeftBiserial_iff

/-- **Biseriality is Morita invariant** over an arbitrary commutative base. -/
theorem isBiserial_iff (h : IsMoritaEquivalent R A B) : IsBiserial A ↔ IsBiserial B := by
  rw [TauCeti.isBiserial_iff, TauCeti.isBiserial_iff]
  exact h.isLeftBiserial_iff.and h.mulOpposite.isLeftBiserial_iff

end IsMoritaEquivalent

namespace TauCeti

/-- Passing to the opposite ring interchanges the two projective tests for biseriality. -/
@[simp]
theorem isBiserial_mulOpposite_iff {R : Type*} [Ring R] :
    IsBiserial Rᵐᵒᵖ ↔ IsBiserial R := by
  rw [isBiserial_iff, isBiserial_iff, and_comm]
  exact (IsMoritaEquivalent.of_algEquiv ℕ (AlgEquiv.opOp ℕ R)).isLeftBiserial_iff.symm.and Iff.rfl

end TauCeti
