/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Basic
import Mathlib.Combinatorics.Quiver.Path.Vertices

/-!
# Surviving paths starting with an arrow

Removing the last arrow of a surviving path leaves a surviving prefix. If successive
arrows are unique modulo the relations, the length determines a surviving path once
its first arrow is fixed. Thus any two paths on a branch are comparable by extension.
Dually, unique predecessors make two surviving paths with the same last arrow comparable.
Neither a bound on the number of branches nor admissibility is required here.

For the successor condition see B. Wald and J. Waschbüsch, *Tame biserial algebras*
(1985), §1.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- Paths that can follow the arrow `a` without the composite lying in `I`. The tail
of length zero represents the arrow itself when it survives. -/
abbrev ArrowTail [Semiring k] (I : Ideal (pathAlgebra k Q)) {i j : Q} (a : i ⟶ j) :=
  {p : Σ t : Q, _root_.Quiver.Path j t //
    (ofPath ⟨j, p.1, p.2⟩ : pathAlgebra k Q) * ofArrow a ∉ I}

namespace ArrowTail

section

variable [Semiring k] {I : Ideal (pathAlgebra k Q)} {i j : Q} {a : i ⟶ j}

private theorem exists_prefix (q : ArrowTail I a) {n : ℕ} (h : n ≤ q.val.2.length) :
    ∃ p : ArrowTail I a, p.val.2.length = n ∧
      ∃ r : _root_.Quiver.Path p.val.1 q.val.1, q.val.2 = p.val.2.comp r := by
  obtain ⟨t, p, r, he, hp⟩ := q.val.2.exists_eq_comp_of_le_length h
  refine ⟨⟨⟨t, p⟩, ?_⟩, hp, r, he⟩
  intro hm
  apply q.property
  rw [he, ← ofPath_mul_ofPath_of_comp, mul_assoc]
  exact I.mul_mem_left _ hm

/-- All shorter lengths occur on the branch of a surviving path. -/
theorem exists_length (q : ArrowTail I a) {n : ℕ} (h : n ≤ q.val.2.length) :
    ∃ p : ArrowTail I a, p.val.2.length = n := by
  obtain ⟨p, hp, -⟩ := exists_prefix q h
  exact ⟨p, hp⟩

variable [I.IsTwoSided] (hs : HasUniqueSuccessor I)

include hs

/-- At most one arrow extends a given surviving path on the branch of `a` to a surviving path. -/
theorem next_eq {t u v : Q} (p : _root_.Quiver.Path j t) (b : t ⟶ u) (c : t ⟶ v)
    (hb : ofArrow b * (ofPath ⟨j, t, p⟩ * ofArrow a) ∉ I)
    (hc : ofArrow c * (ofPath ⟨j, t, p⟩ * ofArrow a) ∉ I) :
    (⟨u, b⟩ : Σ l : Q, t ⟶ l) = ⟨v, c⟩ := by
  cases p with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, vertexIdempotent_mul_ofArrow_self] at hb hc
    exact congrArg Subtype.val ((hs a).allEq ⟨⟨u, b⟩, hb⟩ ⟨⟨v, c⟩, hc⟩)
  | cons p d =>
    rw [← ofArrow_mul_ofPath, mul_assoc, ← mul_assoc] at hb hc
    exact congrArg Subtype.val ((hs d).allEq
      ⟨⟨u, b⟩, fun h ↦ hb (I.mul_mem_right _ h)⟩ ⟨⟨v, c⟩, fun h ↦ hc (I.mul_mem_right _ h)⟩)

/-- Unique surviving successors determine a path by its first arrow and length. -/
theorem length_injective :
    Function.Injective (fun p : ArrowTail I a ↦ p.val.2.length) := by
  rintro ⟨⟨u, p⟩, hp⟩ ⟨⟨v, q⟩, hq⟩ h
  apply Subtype.ext
  dsimp only at hp hq h ⊢
  induction p generalizing v with
  | nil =>
    cases q with
    | nil => rfl
    | cons => simp at h
  | @cons t u p b ih =>
    cases q with
    | nil => simp at h
    | @cons s v q c =>
      rw [← ofArrow_mul_ofPath, mul_assoc] at hp hq
      have he := ih (fun hm ↦ hp (I.mul_mem_left _ hm)) s q
        (fun hm ↦ hq (I.mul_mem_left _ hm)) (Nat.succ.inj h)
      cases he
      have hbc := next_eq hs p b c hp hq
      cases hbc
      rfl

/-- A shorter surviving path on one branch is a prefix of every longer one. -/
theorem exists_suffix {p q : ArrowTail I a} (h : p.val.2.length ≤ q.val.2.length) :
    ∃ r : _root_.Quiver.Path p.val.1 q.val.1, q.val.2 = p.val.2.comp r := by
  obtain ⟨p', hp, hr⟩ := exists_prefix q h
  have he : p' = p := length_injective hs hp
  subst p'
  exact hr

end

end ArrowTail

/-- With unique surviving predecessors, one of two surviving paths with the same last arrow is a
suffix of the other. -/
theorem HasUniquePredecessor.exists_eq_comp_or_exists_eq_comp [Semiring k]
    {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (hp : HasUniquePredecessor I) {s₁ s₂ u t : Q}
    (p : _root_.Quiver.Path s₁ u) (q : _root_.Quiver.Path s₂ u) (d : u ⟶ t)
    (hpI : (ofPath ⟨s₁, t, p.cons d⟩ : pathAlgebra k Q) ∉ I)
    (hqI : (ofPath ⟨s₂, t, q.cons d⟩ : pathAlgebra k Q) ∉ I) :
    (∃ r : _root_.Quiver.Path s₂ s₁, q = r.comp p) ∨
      ∃ r : _root_.Quiver.Path s₁ s₂, p = r.comp q := by
  induction p generalizing t with
  | nil => exact Or.inl ⟨q, q.comp_nil.symm⟩
  | @cons v u p a ih =>
    cases q with
    | nil => exact Or.inr ⟨p.cons a, rfl⟩
    | @cons w _ q b =>
      rw [← ofArrow_mul_ofPath] at hpI hqI
      have hpa := fun h ↦ hpI (I.mul_mem_left _ h)
      have hqb := fun h ↦ hqI (I.mul_mem_left _ h)
      rw [← ofArrow_mul_ofPath, ← mul_assoc] at hpI hqI
      cases congrArg Subtype.val ((hp d).allEq ⟨⟨v, a⟩, fun h ↦ hpI (I.mul_mem_right _ h)⟩
        ⟨⟨w, b⟩, fun h ↦ hqI (I.mul_mem_right _ h)⟩)
      refine (ih q a hpa hqb).imp ?_ ?_ <;> rintro ⟨r, rfl⟩ <;> exact ⟨r, (r.comp_cons _ _).symm⟩

end TauCeti.PathAlgebra
