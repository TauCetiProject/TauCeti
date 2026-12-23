/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Basic
import TauCeti.Data.Finite.Matching

/-!
# Bisections of a quiver

A bisection assigns independent signs at the two ends of each arrow. We use the convention
of R. Vila-Freyer and W. Crawley-Boevey, *The structure of biserial algebras* (1998),
Definitions 1–3, as recalled in J. Külshammer, *Biserial algebras via subalgebras and the
path algebra of D₄*, Definition 2.2. In the product `b * a` we traverse `a` first.

Under `HasUniqueContinuation` the surviving pairs form a partial matching between
the incoming and outgoing arrows. With `HasTwoBranches` as well, this matching gives
a compatible bisection without assuming admissibility.
-/

public section

namespace TauCeti.PathAlgebra

universe u v w

/-- Signs distinguishing the outgoing arrows and the incoming arrows at each vertex.
The two signs of a loop need not agree. -/
@[ext]
structure Bisection (Q : Type u) [Quiver.{v} Q] where
  /-- The sign σ at the source. -/
  sourceSign : ∀ {i j : Q}, (i ⟶ j) → Bool
  /-- The sign τ at the target. -/
  targetSign : ∀ {i j : Q}, (i ⟶ j) → Bool
  /-- Distinct outgoing arrows have distinct signs. -/
  sourceSign_injective : ∀ i : Q, Function.Injective
    (fun a : Σ j : Q, i ⟶ j => sourceSign a.2)
  /-- Distinct incoming arrows have distinct signs. -/
  targetSign_injective : ∀ i : Q, Function.Injective
    (fun a : Σ j : Q, j ⟶ i => targetSign a.2)

variable {Q : Type u} [Quiver.{v} Q]

/-- A bisection bounds both branch counts, including parallel arrows. -/
theorem Bisection.hasTwoBranches (s : Bisection Q) : HasTwoBranches Q where
  outgoing i := (ENat.card_le_card_of_injective (s.sourceSign_injective i)).trans_eq ENat.card_bool
  incoming i := (ENat.card_le_card_of_injective (s.targetSign_injective i)).trans_eq ENat.card_bool

/-- A partial matching between outgoing and incoming arrows at each vertex can be
realised by equality of signs on all matched pairs. Unmatched pairs may also agree. -/
theorem HasTwoBranches.exists_bisection (h : HasTwoBranches Q)
    (r : ∀ i : Q, (Σ j : Q, i ⟶ j) → (Σ j : Q, j ⟶ i) → Prop)
    (hl : ∀ i a, Subsingleton {b // r i a b})
    (hr : ∀ i b, Subsingleton {a // r i a b}) :
    ∃ s : Bisection Q, ∀ i a b, r i a b → s.sourceSign a.2 = s.targetSign b.2 := by
  choose f g hfg using fun i => Relation.exists_embeddings (r i) Bool
    ((h.outgoing i).trans_eq ENat.card_bool.symm) ((h.incoming i).trans_eq ENat.card_bool.symm)
    (hl i) (hr i)
  exact ⟨{
    sourceSign := fun {i j} a => f i ⟨j, a⟩
    targetSign := fun {i j} a => g j ⟨i, a⟩
    sourceSign_injective := fun i => (f i).injective
    targetSign_injective := fun i => (g i).injective }, hfg⟩

/-- The two branch bounds are precisely the obstruction to choosing signs. -/
theorem hasTwoBranches_iff_nonempty_bisection :
    HasTwoBranches Q ↔ Nonempty (Bisection Q) := by
  refine ⟨fun h => ?_, fun ⟨s⟩ => s.hasTwoBranches⟩
  obtain ⟨s, _⟩ := h.exists_bisection (fun _ _ _ => False)
    (fun _ _ => ⟨fun a => a.property.elim⟩) (fun _ _ => ⟨fun a => a.property.elim⟩)
  exact ⟨s⟩

variable {k : Type w} [Finite Q]

section Semiring

variable [Semiring k] {I : Ideal (pathAlgebra k Q)} {s : Bisection Q}

/-- A bisection is compatible with an ideal when every bad pair belongs to the ideal.
The ideal may impose additional relations on good paths. -/
def Bisection.Compatible (s : Bisection Q) (I : Ideal (pathAlgebra k Q)) : Prop :=
  ∀ ⦃i j l : Q⦄ (a : i ⟶ j) (b : j ⟶ l), s.sourceSign b ≠ s.targetSign a →
    ofArrow b * ofArrow a ∈ I

theorem Bisection.compatible_def :
    s.Compatible I ↔ ∀ ⦃i j l : Q⦄ (a : i ⟶ j) (b : j ⟶ l),
      s.sourceSign b ≠ s.targetSign a → ofArrow b * ofArrow a ∈ I :=
  Iff.rfl

/-- Compatibility passes to every larger ideal. -/
theorem Bisection.Compatible.mono {J : Ideal (pathAlgebra k Q)}
    (hIJ : I ≤ J) (h : s.Compatible I) : s.Compatible J :=
  fun _ _ _ a b hne => hIJ (h a b hne)

/-- A surviving product forces the signs at the intermediate vertex to agree. -/
theorem Bisection.Compatible.eq_of_mul_notMem (h : s.Compatible I) {i j l : Q}
    (a : i ⟶ j) (b : j ⟶ l) (hab : ofArrow b * ofArrow a ∉ I) :
    s.sourceSign b = s.targetSign a :=
  of_not_not fun hne => hab (h a b hne)

/-- Once the sign of the preceding or following arrow is fixed, at most one continuation
can survive in the corresponding direction. -/
theorem Bisection.Compatible.hasUniqueContinuation (h : s.Compatible I) :
    HasUniqueContinuation I where
  successor := by
    intro i j a
    refine ⟨fun b c => Subtype.ext (s.sourceSign_injective j ?_)⟩
    exact (h.eq_of_mul_notMem a b.val.2 b.property).trans
      (h.eq_of_mul_notMem a c.val.2 c.property).symm
  predecessor := by
    intro i j a
    refine ⟨fun b c => Subtype.ext (s.targetSign_injective i ?_)⟩
    exact (h.eq_of_mul_notMem b.val.2 a b.property).symm.trans
      (h.eq_of_mul_notMem c.val.2 a c.property)

/-- The branch and continuation bounds are equivalent to a compatible bisection.
This part uses only the length-two products modulo the ideal. -/
theorem exists_compatible_bisection_iff :
    (∃ s : Bisection Q, s.Compatible I) ↔ HasTwoBranches Q ∧ HasUniqueContinuation I := by
  refine ⟨fun ⟨s, h⟩ => ⟨s.hasTwoBranches, h.hasUniqueContinuation⟩, ?_⟩
  rintro ⟨hb, hc⟩
  obtain ⟨s, hs⟩ := hb.exists_bisection (fun _ b a => ofArrow b.2 * ofArrow a.2 ∉ I)
    (fun _ b => hc.predecessor b.2) (fun _ a => hc.successor a.2)
  refine ⟨s, ?_⟩
  intro i j l a b hne
  exact of_not_not fun hab => hne (hs j ⟨l, b⟩ ⟨i, a⟩ hab)

end Semiring

/-- An admissible presentation is special biserial exactly when its bad pairs vanish
for some bisection of the given quiver. -/
theorem isSpecialBiserialPresentation_iff_exists_compatible_bisection [CommSemiring k]
    {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (hI : IsAdmissibleIdeal I) :
    IsSpecialBiserialPresentation I ↔ ∃ s : Bisection Q, s.Compatible I := by
  rw [exists_compatible_bisection_iff]
  exact ⟨fun h => ⟨h.hasTwoBranches, h.hasUniqueContinuation⟩, fun h => ⟨hI, h.1, h.2⟩⟩

end TauCeti.PathAlgebra
