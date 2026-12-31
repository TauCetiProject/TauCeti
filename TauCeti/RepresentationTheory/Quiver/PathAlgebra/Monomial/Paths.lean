/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.Chain
public import TauCeti.Combinatorics.Network.Walk
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Monomial.Basis

/-!
# Permitted paths of a quadratic monomial presentation

Read a path in traversal order, retaining the indexed arrows even for parallel edges.
Over a nontrivial ring a word of positive length comes from a surviving path exactly
when its adjacent pairs are composable and survive. Thus admissibility bounds the
lengths of chains in the permitted successor relation.

Defining permitted pairs and realising a permitted chain work for any membership
relation, even on an infinite quiver. Passing from survival to a permitted chain uses
closure under multiplication on both sides. The ideal statements use finitely many
vertices so that the path algebra has a unit.

This is the path description used for the maximal paths in Schroll,
*Brauer graph algebras*, §3 (arXiv:1612.00061).
-/

public section

namespace TauCeti.PathAlgebra

universe u v w

variable {Q : Type u} [Quiver.{v} Q] {i j : Q}

section
variable {k : Type w} [Semiring k] {S : Type*} [Membership (pathAlgebra k Q) S] (I : S)

/-- The arrow `b` can follow `a` when their endpoints meet and the path
traversing `a` then `b` lies outside `I`. -/
def Permitted (a b : Σ x y : Q, x ⟶ y) : Prop :=
  a.2.1 = b.1 ∧ ofArrow b.2.2 * ofArrow a.2.2 ∉ I

theorem permitted_iff {a b : Σ x y : Q, x ⟶ y} :
    Permitted I a b ↔ a.2.1 = b.1 ∧ ofArrow b.2.2 * ofArrow a.2.2 ∉ I := Iff.rfl

variable {I} in
theorem Permitted.tgt_eq_src {a b : Σ x y : Q, x ⟶ y} (h : Permitted I a b) :
    a.2.1 = b.1 := h.1

variable {I} in
/-- An incoming arrow is terminal exactly when no total arrow can follow it. -/
theorem forall_not_permitted_iff {a : Σ j : Q, j ⟶ i} :
    (∀ b : Σ j : Q, i ⟶ j, ¬ Permitted I ⟨a.1, i, a.2⟩ ⟨i, b.1, b.2⟩) ↔
      ∀ b, ¬ Permitted I ⟨a.1, i, a.2⟩ b := by
  constructor
  · rintro h ⟨j, t, b⟩ hab
    obtain rfl : i = j := hab.tgt_eq_src
    exact h ⟨t, b⟩ hab
  · exact fun h b => h ⟨i, b.1, b.2⟩

variable {I} in
theorem Permitted.notMem {a b : Σ x y : Q, x ⟶ y} (h : Permitted I a b) :
    ofArrow b.2.2 * ofArrow a.2.2 ∉ I := h.2

/-- Non-composable arrows multiply to zero, so survival already forces composability. -/
theorem permitted_iff_notMem (h0 : 0 ∈ I) {a b : Σ x y : Q, x ⟶ y} :
    Permitted I a b ↔ ofArrow b.2.2 * ofArrow a.2.2 ∉ I := by
  refine ⟨Permitted.notMem, fun h => ⟨?_, h⟩⟩
  by_contra he
  apply h
  rw [ofArrow_eq_ofPath, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable he]
  exact h0

theorem not_permitted_iff (h0 : 0 ∈ I) {a b : Σ x y : Q, x ⟶ y} :
    ¬ Permitted I a b ↔ ofArrow b.2.2 * ofArrow a.2.2 ∈ I := by
  rw [permitted_iff_notMem I h0, not_not]

/-- Every nonempty permitted chain has a realisation starting at its first source. -/
theorem exists_path_of_isChain {a : Σ x y : Q, x ⟶ y} {l : List (Σ x y : Q, x ⟶ y)}
    (h : (a :: l).IsChain (Permitted I)) :
    ∃ (j : Q) (p : _root_.Quiver.Path a.1 j), ArrowWalk.arrows (Q := Quiver.Hom) p = a :: l := by
  induction l generalizing a with
  | nil => exact ⟨_, a.2.2.toPath, ArrowWalk.arrows_toPath (Q := @Quiver.Hom Q _) _⟩
  | cons b l ih =>
    obtain ⟨hab, hl⟩ := List.isChain_cons_cons.mp h
    obtain ⟨i, j, e⟩ := a
    obtain ⟨m, n, f⟩ := b
    obtain rfl : j = m := hab.tgt_eq_src
    obtain ⟨t, p, hp⟩ := ih hl
    exact ⟨t, e.toPath.comp p, by
      rw [ArrowWalk.arrows_comp (Q := @Quiver.Hom Q _) e.toPath p, hp,
        ArrowWalk.arrows_toPath (Q := @Quiver.Hom Q _), List.singleton_append]⟩

variable {I}

/-- If multiplication on either side preserves the relations, a surviving path
has no forbidden adjacent pair. -/
theorem isChain_of_notMem (hleft : ∀ a, ∀ {b}, b ∈ I → a * b ∈ I)
    (hright : ∀ b, ∀ {a}, a ∈ I → a * b ∈ I) {p : _root_.Quiver.Path i j}
    (hp : (ofPath ⟨i, j, p⟩ : pathAlgebra k Q) ∉ I) :
    (ArrowWalk.arrows (Q := Quiver.Hom) p).IsChain (Permitted I) := by
  induction p with
  | nil => rw [ArrowWalk.arrows_nil (Q := @Quiver.Hom Q _)]; exact .nil
  | cons p a ih =>
    have h := ih (fun h => hp (by rw [← ofArrow_mul_ofPath]; exact hleft _ h))
    cases p with
    | nil =>
      rw [ArrowWalk.arrows_cons (Q := @Quiver.Hom Q _),
        ArrowWalk.arrows_nil (Q := @Quiver.Hom Q _), List.nil_append]
      exact .singleton _
    | cons p b =>
      simp only [ArrowWalk.arrows_cons (Q := @Quiver.Hom Q _), List.append_assoc,
        List.singleton_append] at h ⊢
      refine List.isChain_append_cons_cons.mpr ⟨h, ⟨rfl, ?_⟩, .singleton _⟩
      intro he
      apply hp
      rw [← ofArrow_mul_ofPath, ← ofArrow_mul_ofPath, ← mul_assoc]
      exact hright _ he

end

variable {k : Type w} [Ring k] [Finite Q] {I : Ideal (pathAlgebra k Q)}

/-- For quadratic monomial relations the adjacent pair test suffices. -/
theorem notMem_of_isChain [Nontrivial k] (hI : IsQuadraticMonomial I)
    {p : _root_.Quiver.Path i j}
    (hp : (ArrowWalk.arrows (Q := Quiver.Hom) p).IsChain (Permitted I)) :
    (ofPath ⟨i, j, p⟩ : pathAlgebra k Q) ∉ I := by
  intro h
  rw [hI.eq_span, TwoSidedIdeal.mem_asIdeal, ofPath_mem_span_iff,
    Quiver.TotalPath.mem_pathsContaining_iff] at h
  obtain ⟨⟨s, t, q⟩, ⟨hq, hmem⟩, l, r, he⟩ := h
  dsimp only at he
  rw [he, ArrowWalk.arrows_comp (Q := @Quiver.Hom Q _),
    ArrowWalk.arrows_comp (Q := @Quiver.Hom Q _)] at hp
  have hc := hp.left_of_append.right_of_append
  dsimp only at hq
  cases q with
  | nil => simp at hq
  | cons q f =>
    cases q with
    | nil => simp at hq
    | cons q e =>
      cases q with
      | cons => simp at hq
      | nil =>
        rw [← _root_.Quiver.Path.comp_toPath_eq_cons .nil e,
          _root_.Quiver.Path.nil_comp] at hmem
        rw [← ofArrow_mul_ofArrow] at hmem
        simp only [ArrowWalk.arrows_cons (Q := @Quiver.Hom Q _),
          ArrowWalk.arrows_nil (Q := @Quiver.Hom Q _), List.nil_append, List.singleton_append] at hc
        exact hc.rel.notMem hmem

/-- Admissibility precludes arbitrarily long permitted chains, including repeated cycles. -/
theorem exists_length_le_of_isChain_permitted (hI : IsQuadraticMonomial I)
    (had : ∃ n, ∀ p : Quiver.TotalPath Q, n ≤ p.2.2.length → (ofPath p : pathAlgebra k Q) ∈ I) :
    ∃ n : ℕ, ∀ l : List (Σ x y : Q, x ⟶ y), l.IsChain (Permitted I) → l.length ≤ n := by
  rcases subsingleton_or_nontrivial k with h | h
  · refine ⟨1, ?_⟩
    rintro (_ | ⟨a, _ | ⟨b, l⟩⟩) hc
    · exact Nat.zero_le _
    · exact le_rfl
    · exfalso
      apply hc.rel.notMem
      rw [ofArrow_eq_ofPath, ofPath_eq_single, h.elim (1 : k) 0, single_zero, zero_mul]
      exact I.zero_mem
  obtain ⟨n, hn⟩ := had
  refine ⟨n, ?_⟩
  rintro (_ | ⟨a, l⟩) h
  · exact Nat.zero_le _
  obtain ⟨j, p, hp⟩ := exists_path_of_isChain I h
  rw [← hp] at h ⊢
  rw [ArrowWalk.length_arrows (Q := @Quiver.Hom Q _)]
  exact le_of_not_ge fun hlen => notMem_of_isChain hI h (hn ⟨_, j, p⟩ hlen)

section
variable {K : Type w} [Semiring K] (J : Ideal (pathAlgebra K Q))

/-- A word realised by a path whose basis element lies outside the ideal `J`. -/
def Survives (l : List (Σ x y : Q, x ⟶ y)) : Prop :=
  ∃ p : SurvivingPath J, ArrowWalk.arrows (Q := Quiver.Hom) p.val.2.2 = l

/-- A positive-length surviving path maximal at both ends, written in traversal order. -/
def IsMaximalPath (l : List (Σ x y : Q, x ⟶ y)) : Prop :=
  l ≠ [] ∧ Survives J l ∧ (∀ a, ¬ Survives J (a :: l)) ∧ (∀ a, ¬ Survives J (l ++ [a]))

variable {J} {l : List (Σ x y : Q, x ⟶ y)}

theorem survives_iff : Survives J l ↔
    ∃ p : SurvivingPath J, ArrowWalk.arrows (Q := Quiver.Hom) p.val.2.2 = l := Iff.rfl

theorem Survives.of_path {p : _root_.Quiver.Path i j}
    (hp : (ofPath ⟨i, j, p⟩ : pathAlgebra K Q) ∉ J) :
    Survives J (ArrowWalk.arrows (Q := Quiver.Hom) p) :=
  ⟨⟨⟨i, j, p⟩, hp⟩, rfl⟩

theorem isMaximalPath_iff : IsMaximalPath J l ↔
    l ≠ [] ∧ Survives J l ∧ (∀ a, ¬ Survives J (a :: l)) ∧ (∀ a, ¬ Survives J (l ++ [a])) :=
  Iff.rfl

theorem IsMaximalPath.survives (h : IsMaximalPath J l) : Survives J l := h.2.1

theorem IsMaximalPath.ne_nil (h : IsMaximalPath J l) : l ≠ [] := h.1

theorem IsMaximalPath.not_survives_cons (h : IsMaximalPath J l) (a : Σ x y : Q, x ⟶ y) :
    ¬ Survives J (a :: l) := h.2.2.1 a

theorem IsMaximalPath.not_survives_append (h : IsMaximalPath J l) (a : Σ x y : Q, x ⟶ y) :
    ¬ Survives J (l ++ [a]) := h.2.2.2 a

theorem Survives.isMaximalPath (h : Survives J l) (hne : l ≠ [])
    (hl : ∀ a, ¬ Survives J (a :: l)) (hr : ∀ a, ¬ Survives J (l ++ [a])) :
    IsMaximalPath J l := ⟨hne, h, hl, hr⟩

end

/-- Over a nontrivial ring with quadratic monomial relations, a nonempty word survives
exactly when each adjacent pair of arrows is permitted. -/
theorem survives_iff_isChain [Nontrivial k] (h : IsQuadraticMonomial I)
    {l : List (Σ x y : Q, x ⟶ y)}
    (hl : l ≠ []) : Survives I l ↔ l.IsChain (Permitted I) := by
  constructor
  · have : I.IsTwoSided := by rw [h.eq_span]; infer_instance
    rintro ⟨⟨⟨i, j, p⟩, hp⟩, rfl⟩
    exact isChain_of_notMem (fun a _ => I.mul_mem_left a) (fun b _ => I.mul_mem_right b) hp
  · intro hc
    obtain _ | ⟨a, l⟩ := l
    · contradiction
    obtain ⟨j, p, he⟩ := exists_path_of_isChain I hc
    exact ⟨⟨⟨_, j, p⟩, notMem_of_isChain h (he.symm ▸ hc)⟩, he⟩

/-- Test maximality using only adjacent arrows. -/
theorem isMaximalPath_iff_isMaximalChain [Nontrivial k] (h : IsQuadraticMonomial I)
    {l : List (Σ x y : Q, x ⟶ y)} :
    IsMaximalPath I l ↔ List.IsMaximalChain (Permitted I) l := by
  rw [isMaximalPath_iff, List.isMaximalChain_iff]
  refine and_congr_right fun hl => ?_
  have hr (a : Σ x y : Q, x ⟶ y) := survives_iff_isChain h (show l ++ [a] ≠ [] by simp)
  simp only [survives_iff_isChain h hl, survives_iff_isChain h (List.cons_ne_nil _ _), hr]

end TauCeti.PathAlgebra
