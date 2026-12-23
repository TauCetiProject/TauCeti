/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.SurvivingQuiver
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Basic
import TauCeti.Combinatorics.Quiver.Prefunctor

/-!
# Admissible string presentations after deletion

If a monomial ideal kills all sufficiently long paths, its restriction to the
surviving quiver is admissible. Neither the number of incident arrows nor the
number of nonzero continuations can increase under this operation.
-/

public section

namespace TauCeti.PathAlgebra.SurvivingQuiver

universe u v w

variable {k : Type w} [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)}

private theorem outgoing_injective (i : SurvivingQuiver I) :
    Function.Injective (fun a : Σ j : SurvivingQuiver I, i ⟶ j =>
      (⟨Subtype.val a.1, Subtype.val a.2⟩ : Σ j : Q, Subtype.val i ⟶ j)) := by
  rintro ⟨⟨j, hj⟩, ⟨a, ha⟩⟩ ⟨⟨l, hl⟩, ⟨b, hb⟩⟩ h
  -- Reduce the subtype projections before eliminating the dependent pair equality.
  change (⟨j, a⟩ : Σ j : Q, Subtype.val i ⟶ j) = ⟨l, b⟩ at h
  cases h
  rfl

private theorem incoming_injective (i : SurvivingQuiver I) :
    Function.Injective (fun a : Σ j : SurvivingQuiver I, j ⟶ i =>
      (⟨Subtype.val a.1, Subtype.val a.2⟩ : Σ j : Q, j ⟶ Subtype.val i)) := by
  rintro ⟨⟨j, hj⟩, ⟨a, ha⟩⟩ ⟨⟨l, hl⟩, ⟨b, hb⟩⟩ h
  -- Reduce the subtype projections before eliminating the dependent pair equality.
  change (⟨j, a⟩ : Σ j : Q, j ⟶ Subtype.val i) = ⟨l, b⟩ at h
  cases h
  rfl

/-- Deletion preserves both incidence bounds, counting parallel arrows separately. -/
theorem hasTwoBranches (I : Ideal (pathAlgebra k Q)) (h : HasTwoBranches Q) :
    HasTwoBranches (SurvivingQuiver I) where
  outgoing i :=
    (ENat.card_le_card_of_injective (outgoing_injective i)).trans (h.outgoing (Subtype.val i))
  incoming i :=
    (ENat.card_le_card_of_injective (incoming_injective i)).trans (h.incoming (Subtype.val i))

variable [I.IsTwoSided]

/-- The two-arrow relations are exactly the original ones on surviving arrows. -/
theorem ofArrow_mul_ofArrow_mem_ideal {i j l : SurvivingQuiver I} (a : i ⟶ j) (b : j ⟶ l) :
    ofArrow b * ofArrow a ∈ ideal I ↔ ofArrow (Subtype.val b) * ofArrow (Subtype.val a) ∈ I := by
  rw [mem_ideal, push_mul, ofArrow_eq_ofPath, ofArrow_eq_ofPath, push_ofPath, push_ofPath,
    ofArrow_eq_ofPath, ofArrow_eq_ofPath]
  rfl

/-- Unique continuation descends because a surviving product also survives upstairs. -/
theorem hasUniqueContinuation (h : HasUniqueContinuation I) :
    HasUniqueContinuation (ideal I) where
  successor := by
    intro i j a
    refine ⟨fun b c => Subtype.ext (outgoing_injective j ?_)⟩
    exact congrArg Subtype.val ((h.successor (Subtype.val a)).allEq
      ⟨⟨Subtype.val b.val.1, Subtype.val b.val.2⟩, fun hb =>
        b.property ((ofArrow_mul_ofArrow_mem_ideal a b.val.2).mpr hb)⟩
      ⟨⟨Subtype.val c.val.1, Subtype.val c.val.2⟩, fun hc =>
        c.property ((ofArrow_mul_ofArrow_mem_ideal a c.val.2).mpr hc)⟩)
  predecessor := by
    intro i j a
    refine ⟨fun b c => Subtype.ext (incoming_injective i ?_)⟩
    exact congrArg Subtype.val ((h.predecessor (Subtype.val a)).allEq
      ⟨⟨Subtype.val b.val.1, Subtype.val b.val.2⟩, fun hb =>
        b.property ((ofArrow_mul_ofArrow_mem_ideal b.val.2 a).mpr hb)⟩
      ⟨⟨Subtype.val c.val.1, Subtype.val c.val.2⟩, fun hc =>
        c.property ((ofArrow_mul_ofArrow_mem_ideal c.val.2 a).mpr hc)⟩)

/-- No vertex or arrow in the smaller quiver is a relation. -/
theorem two_le_length_of_mem {p : Quiver.TotalPath (SurvivingQuiver I)}
    (hp : ofPath p ∈ ideal I) : 2 ≤ p.2.2.length := by
  rw [ofPath_mem_ideal] at hp
  obtain ⟨i, j, p⟩ := p
  cases p with
  | nil =>
    apply False.elim
    apply Subtype.property i
    rw [vertexIdempotent_eq_ofPath]
    exact hp
  | cons p a =>
    cases p with
    | nil =>
      apply False.elim
      apply Subtype.property a
      rw [ofArrow_eq_ofPath]
      exact hp
    | cons => simp [_root_.Quiver.Path.length_cons]

/-- Monomiality rules out linear relations between the remaining short paths. -/
theorem isAdmissibleIdeal (h : IsMonomialIdeal I) (hn : ∃ n : ℕ, arrowIdeal k Q ^ n ≤ I) :
    IsAdmissibleIdeal (ideal I) := by
  obtain ⟨n, hn⟩ := hn
  refine isAdmissibleIdeal_iff.mpr ⟨⟨n, ?_⟩, ?_⟩
  · intro p hp
    rw [ofPath_mem_ideal]
    apply hn
    apply mem_arrowIdeal_pow.mpr
    apply ofPath_mem_pathSpan
    exact hp.trans_eq ((inclusion I).length_mapPath p.2.2).symm
  · intro x hx
    exact mem_arrowIdeal_pow.mpr (mem_pathSpan_iff.mpr fun p hp =>
      two_le_length_of_mem ((isMonomialIdeal h).mem_iff.mp hx p hp))

/-- A bounded monomial presentation with the two special biserial bounds becomes
a string presentation after removal of all zero vertices and arrows. -/
theorem isStringPresentation (h : IsMonomialIdeal I) (hn : ∃ n : ℕ, arrowIdeal k Q ^ n ≤ I)
    (hb : HasTwoBranches Q) (hc : HasUniqueContinuation I) :
    IsStringPresentation (ideal I) :=
  ⟨⟨isAdmissibleIdeal h hn, hasTwoBranches I hb, hasUniqueContinuation hc⟩, isMonomialIdeal h⟩

end TauCeti.PathAlgebra.SurvivingQuiver
