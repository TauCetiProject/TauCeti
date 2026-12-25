/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Bisection.Path

/-!
# Uniqueness of continuations for a bisection

At each end of an arrow there is at most one good continuation and at most one bad
continuation. In particular a correction to an arrow indexed by its bad predecessor
has an unambiguous index, as in Vila-Freyer and Crawley-Boevey, *The structure of
biserial algebras*, Corollary 3. Longer good paths starting at a fixed vertex are
determined by the initial sign and length. The dual statement uses the final sign.
-/

public section

namespace TauCeti.PathAlgebra.Bisection

open _root_.Quiver (Path)

universe u v

variable {Q : Type u} [Quiver.{v} Q] (s : Bisection Q) {i j l : Q}

/-- At most one incoming arrow makes a good pair with a given arrow. -/
theorem subsingleton_goodPredecessor (b : j ⟶ l) :
    Subsingleton {a : Σ i : Q, i ⟶ j // s.sourceSign b = s.targetSign a.2} := by
  refine ⟨fun a c => Subtype.ext (s.targetSign_injective j ?_)⟩
  exact a.property.symm.trans c.property

/-- At most one outgoing arrow makes a good pair with a given arrow. -/
theorem subsingleton_goodSuccessor (a : i ⟶ j) :
    Subsingleton {b : Σ l : Q, j ⟶ l // s.sourceSign b.2 = s.targetSign a} := by
  refine ⟨fun b c => Subtype.ext (s.sourceSign_injective j ?_)⟩
  exact b.property.trans c.property.symm

/-- At most one incoming arrow makes a bad pair with a given arrow. -/
theorem subsingleton_badPredecessor (b : j ⟶ l) :
    Subsingleton {a : Σ i : Q, i ⟶ j // s.sourceSign b ≠ s.targetSign a.2} := by
  refine ⟨fun a c => Subtype.ext (s.targetSign_injective j ?_)⟩
  exact (Bool.not_eq.mpr a.property).symm.trans (Bool.not_eq.mpr c.property)

/-- At most one outgoing arrow makes a bad pair with a given arrow. -/
theorem subsingleton_badSuccessor (a : i ⟶ j) :
    Subsingleton {b : Σ l : Q, j ⟶ l // s.sourceSign b.2 ≠ s.targetSign a} := by
  refine ⟨fun b c => Subtype.ext (s.sourceSign_injective j ?_)⟩
  exact (Bool.eq_not_of_ne b.property).trans (Bool.eq_not_of_ne c.property).symm

/-- If a bad predecessor exists, the good predecessors are precisely the other
incoming arrows. The bundled comparison also distinguishes parallel arrows. -/
theorem isGood_pair_iff_ne_of_bad {m : Q} {a : i ⟶ j} {b : j ⟶ l}
    (h : s.sourceSign b ≠ s.targetSign a) (c : m ⟶ j) :
    s.IsGood (c.toPath.cons b) ↔ (⟨m, c⟩ : Σ u : Q, u ⟶ j) ≠ ⟨i, a⟩ := by
  rw [isGood_pair]
  constructor
  · intro hc e
    exact h (hc.trans (congrArg (fun x : Σ u : Q, u ⟶ j => s.targetSign x.2) e))
  · intro hne
    exact of_not_not fun hbad => hne (congrArg Subtype.val
      ((s.subsingleton_badPredecessor b).allEq ⟨⟨m, c⟩, hbad⟩ ⟨⟨i, a⟩, h⟩))

variable {s} {x y z : Bool}

/-- For a fixed starting sign, traversal determines the final sign even for the
trivial path. -/
theorem HasSigns.target_eq {p : Path i j} (hp : s.HasSigns p x y) (hq : s.HasSigns p x z) :
    y = z := by
  cases p with
  | nil => exact (s.hasSigns_nil.mp hp).symm.trans (s.hasSigns_nil.mp hq)
  | cons p a =>
    exact ((s.hasSigns_cons p a).mp hp).2.symm.trans ((s.hasSigns_cons p a).mp hq).2

/-- For a fixed final sign the initial sign is unique. -/
theorem HasSigns.source_eq {p : Path i j} (hp : s.HasSigns p x z) (hq : s.HasSigns p y z) :
    x = y := by
  induction p generalizing z with
  | nil => exact (s.hasSigns_nil.mp hp).trans (s.hasSigns_nil.mp hq).symm
  | cons p a ih => exact ih ((s.hasSigns_cons p a).mp hp).1 ((s.hasSigns_cons p a).mp hq).1

/-- A common initial vertex, initial sign and length determine the whole path,
including its final vertex. -/
theorem HasSigns.eq_of_source {p : Path i j} {q : Path i l} (hp : s.HasSigns p x y)
    (hq : s.HasSigns q x z) (hlen : p.length = q.length) :
    (⟨j, p⟩ : Σ u : Q, Path i u) = ⟨l, q⟩ := by
  induction p generalizing l y z with
  | nil => cases q <;> simp_all
  | @cons u j p a ih =>
    cases q with
    | nil => simp at hlen
    | @cons v l q b =>
      obtain ⟨hp', _⟩ := (s.hasSigns_cons p a).mp hp
      obtain ⟨hq', _⟩ := (s.hasSigns_cons q b).mp hq
      cases ih hp' hq' (Nat.succ.inj hlen)
      have he : (⟨j, a⟩ : Σ t : Q, u ⟶ t) = ⟨l, b⟩ :=
        s.sourceSign_injective u (hp'.target_eq hq')
      cases he
      rfl

/-- A common final vertex, final sign and length determine the whole path,
including its initial vertex. -/
theorem HasSigns.eq_of_target {p : Path i l} {q : Path j l} (hp : s.HasSigns p x z)
    (hq : s.HasSigns q y z) (hlen : p.length = q.length) :
    (⟨i, p⟩ : Σ u : Q, Path u l) = ⟨j, q⟩ := by
  induction p generalizing z with
  | nil => cases q <;> simp_all
  | @cons u l p a ih =>
    cases q with
    | nil => simp at hlen
    | @cons v _ q b =>
      obtain ⟨hp', ha⟩ := (s.hasSigns_cons p a).mp hp
      obtain ⟨hq', hb⟩ := (s.hasSigns_cons q b).mp hq
      have he : (⟨u, a⟩ : Σ t : Q, t ⟶ l) = ⟨v, b⟩ :=
        s.targetSign_injective l (ha.trans hb.symm)
      cases he
      cases ih hp' hq' (Nat.succ.inj hlen)
      rfl

end TauCeti.PathAlgebra.Bisection
