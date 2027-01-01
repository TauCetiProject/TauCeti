/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Morita.Opposite
public import TauCeti.RingTheory.Serial.Basic
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.Algebra.Category.ModuleCat.Equivalence
import TauCeti.Algebra.Category.ModuleCat.Indecomposable

/-!
# Morita invariance of seriality

When each ring is small in its module universe, an equivalence of module categories preserves
finitely generated indecomposable projectives. The order isomorphism
`CategoryTheory.Equivalence.submoduleOrderIso` identifies the submodule lattice of each such
projective with that of its image. Thus we can test left seriality on any Morita equivalent
algebra.

As in `TauCeti.RingTheory.Morita.Biserial`, applying the left module result to the opposite
algebras gives the two-sided result, here for Nakayama rings.
-/

public section

open CategoryTheory TauCeti

universe u u' v v'

namespace CategoryTheory.Equivalence

variable {A : Type u} [Ring A] {B : Type u'} [Ring B] [Small.{v} A] [Small.{v'} B]
  (e : ModuleCat.{v} A ≌ ModuleCat.{v'} B)

include e in
private theorem isLeftSerial_of_equivalence (h : IsLeftSerial B) : IsLeftSerial A := by
  rw [TauCeti.isLeftSerial_iff]
  intro P _ _ _ _ hP
  -- Represent P in the source category, whose module universe may differ from that of A.
  have := Module.Finite.small.{v} A P
  let f := (Shrink.linearEquiv.{v} A P).symm
  let M := ModuleCat.of A (Shrink.{v} P)
  have hM : Indecomposable M := (indecomposable_iff_isIndecomposableModule M).mpr
    (hP.of_linearEquiv f)
  have := (e.finite_functor_obj_iff M).mpr inferInstance
  have := (e.projective_functor_obj_iff M).mpr inferInstance
  have hN := (indecomposable_iff_isIndecomposableModule _).mp (e.indecomposable_functor_obj hM)
  -- The left seriality test for B quantifies over modules in the universe of B.
  have := Module.Finite.small.{u'} B (e.functor.obj M)
  let g := (Shrink.linearEquiv.{u'} B (e.functor.obj M)).symm
  have := h.total (hN.of_linearEquiv g)
  exact ((Submodule.orderIsoMapComap f).trans <|
    (e.submoduleOrderIso M).trans (Submodule.orderIsoMapComap g)).toRelEmbedding.total

include e in
/-- An equivalence of left module categories preserves and reflects left seriality whenever
each ring is small in its respective module universe. -/
theorem isLeftSerial_iff : IsLeftSerial A ↔ IsLeftSerial B :=
  ⟨e.symm.isLeftSerial_of_equivalence, e.isLeftSerial_of_equivalence⟩

end CategoryTheory.Equivalence

namespace IsMoritaEquivalent

variable {R : Type*} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
  {B : Type u'} [Ring B] [Algebra R B]

/-- Morita equivalent algebras are left serial simultaneously. -/
theorem isLeftSerial_iff (h : IsMoritaEquivalent R A B) : IsLeftSerial A ↔ IsLeftSerial B :=
  h.cond.some.eqv.isLeftSerial_iff

/-- Being a Nakayama ring is invariant under Morita equivalence. -/
theorem isNakayama_iff (h : IsMoritaEquivalent R A B) : IsNakayama A ↔ IsNakayama B := by
  rw [TauCeti.isNakayama_iff, TauCeti.isNakayama_iff]
  exact h.isLeftSerial_iff.and h.mulOpposite.isLeftSerial_iff

end IsMoritaEquivalent
