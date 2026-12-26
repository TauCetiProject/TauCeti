/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.Maximal.Chain
public import TauCeti.Combinatorics.Network.Walk
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Monomial.Basis

/-!
# Permitted paths of a quadratic monomial presentation

Read a path in traversal order, retaining the indexed arrows even for parallel edges.
A word of positive length comes from a surviving path exactly when its adjacent
pairs are composable and survive. Thus admissibility bounds the lengths of chains
in the permitted successor relation.

This is the path description used for the maximal paths in Schroll,
*Brauer graph algebras*, §3 (arXiv:1612.00061).
-/

public section

namespace TauCeti.PathAlgebra

universe u v w

variable {Q : Type u} [Quiver.{v} Q] {i j : Q}

section
variable {k : Type w} [Semiring k] [Finite Q] (I : Ideal (pathAlgebra k Q))

/-- The arrow on the right follows the arrow on the left. -/
def Permitted (a b : Σ x y : Q, x ⟶ y) : Prop :=
  a.2.1 = b.1 ∧ ofArrow b.2.2 * ofArrow a.2.2 ∉ I

theorem permitted_iff {a b : Σ x y : Q, x ⟶ y} :
    Permitted I a b ↔ a.2.1 = b.1 ∧ ofArrow b.2.2 * ofArrow a.2.2 ∉ I := Iff.rfl

theorem Permitted.mk {a b : Σ x y : Q, x ⟶ y} (he : a.2.1 = b.1)
    (h : ofArrow b.2.2 * ofArrow a.2.2 ∉ I) : Permitted I a b := ⟨he, h⟩

theorem Permitted.notMem {a b : Σ x y : Q, x ⟶ y} (h : Permitted I a b) :
    ofArrow b.2.2 * ofArrow a.2.2 ∉ I := h.2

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
    obtain rfl : j = m := hab.1
    obtain ⟨t, p, hp⟩ := ih hl
    exact ⟨t, e.toPath.comp p, by
      rw [ArrowWalk.arrows_comp (Q := @Quiver.Hom Q _) e.toPath p, hp,
        ArrowWalk.arrows_toPath (Q := @Quiver.Hom Q _), List.singleton_append]⟩

variable {I}

/-- A surviving path has no forbidden adjacent pair. -/
theorem isChain_of_notMem [I.IsTwoSided] {p : _root_.Quiver.Path i j}
    (hp : (ofPath ⟨i, j, p⟩ : pathAlgebra k Q) ∉ I) :
    (ArrowWalk.arrows (Q := Quiver.Hom) p).IsChain (Permitted I) := by
  induction p with
  | nil => rw [ArrowWalk.arrows_nil (Q := @Quiver.Hom Q _)]; exact .nil
  | cons p a ih =>
    have h := ih (fun h => hp (by rw [← ofArrow_mul_ofPath]; exact I.mul_mem_left _ h))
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
      exact Ideal.mul_mem_right _ _ he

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
        exact hc.rel.2 hmem

/-- Admissibility precludes arbitrarily long permitted chains, including repeated cycles. -/
theorem chain_bounded (hI : IsQuadraticMonomial I)
    (had : ∃ n, ∀ p : Quiver.TotalPath Q, n ≤ p.2.2.length → (ofPath p : pathAlgebra k Q) ∈ I) :
    ∃ n : ℕ, ∀ l : List (Σ x y : Q, x ⟶ y), l.IsChain (Permitted I) → l.length ≤ n := by
  rcases subsingleton_or_nontrivial k with h | h
  · refine ⟨1, ?_⟩
    rintro (_ | ⟨a, _ | ⟨b, l⟩⟩) hc
    · exact Nat.zero_le _
    · exact le_rfl
    · exfalso
      apply hc.rel.2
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

/-- A word realised by a path with nonzero image in the quotient. -/
def Survives (l : List (Σ x y : Q, x ⟶ y)) : Prop :=
  ∃ (i j : Q) (p : _root_.Quiver.Path i j), ArrowWalk.arrows (Q := Quiver.Hom) p = l ∧
    (ofPath ⟨i, j, p⟩ : pathAlgebra K Q) ∉ J

/-- A positive-length surviving path maximal at both ends, written in traversal order. -/
def IsMaximalPath (l : List (Σ x y : Q, x ⟶ y)) : Prop :=
  l ≠ [] ∧ Survives J l ∧ (∀ a, ¬ Survives J (a :: l)) ∧ (∀ a, ¬ Survives J (l ++ [a]))

variable {J} {l : List (Σ x y : Q, x ⟶ y)}

theorem survives_iff_exists_path : Survives J l ↔
    ∃ (i j : Q) (p : _root_.Quiver.Path i j), ArrowWalk.arrows (Q := Quiver.Hom) p = l ∧
      (ofPath ⟨i, j, p⟩ : pathAlgebra K Q) ∉ J := Iff.rfl

theorem Survives.of_path {p : _root_.Quiver.Path i j}
    (hp : (ofPath ⟨i, j, p⟩ : pathAlgebra K Q) ∉ J) :
    Survives J (ArrowWalk.arrows (Q := Quiver.Hom) p) :=
  ⟨i, j, p, rfl, hp⟩

theorem isMaximalPath_iff_survives : IsMaximalPath J l ↔
    l ≠ [] ∧ Survives J l ∧ (∀ a, ¬ Survives J (a :: l)) ∧ (∀ a, ¬ Survives J (l ++ [a])) :=
  Iff.rfl

theorem IsMaximalPath.survives (h : IsMaximalPath J l) : Survives J l := h.2.1

theorem Survives.isMaximalPath (h : Survives J l) (hne : l ≠ [])
    (hl : ∀ a, ¬ Survives J (a :: l)) (hr : ∀ a, ¬ Survives J (l ++ [a])) :
    IsMaximalPath J l := ⟨hne, h, hl, hr⟩

end

/-- Over a nontrivial ring with quadratic monomial relations, a nonempty word survives
exactly when each adjacent pair of arrows is permitted. -/
theorem survives_iff [Nontrivial k] (h : IsQuadraticMonomial I) {l : List (Σ x y : Q, x ⟶ y)}
    (hl : l ≠ []) : Survives I l ↔ l.IsChain (Permitted I) := by
  constructor
  · have : I.IsTwoSided := by rw [h.eq_span]; infer_instance
    rintro ⟨i, j, p, rfl, hp⟩
    exact isChain_of_notMem hp
  · intro hc
    obtain _ | ⟨a, l⟩ := l
    · contradiction
    obtain ⟨j, p, he⟩ := exists_path_of_isChain I hc
    exact ⟨_, j, p, he, notMem_of_isChain h (he.symm ▸ hc)⟩

/-- Test maximality using only adjacent arrows. -/
theorem isMaximalPath_iff [Nontrivial k] (h : IsQuadraticMonomial I) {l : List (Σ x y : Q, x ⟶ y)} :
    IsMaximalPath I l ↔ List.IsMaximalChain (Permitted I) l := by
  rw [isMaximalPath_iff_survives, List.isMaximalChain_iff]
  refine and_congr_right fun hl => ?_
  have hr (a : Σ x y : Q, x ⟶ y) := survives_iff h (show l ++ [a] ≠ [] by simp)
  simp only [survives_iff h hl, survives_iff h (List.cons_ne_nil _ _), hr]

end TauCeti.PathAlgebra
