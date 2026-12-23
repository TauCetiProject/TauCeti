/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Chain
public import TauCeti.Combinatorics.Quiver.Path.Word
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Basic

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

namespace TauCeti.PathAlgebra.Gentle

universe u v w

variable {Q : Type u} [Quiver.{v} Q] {i j : Q}

open _root_.Quiver.Path

section
variable {k : Type w} [Semiring k] [Finite Q] (I : Ideal (pathAlgebra k Q))

/-- The arrow on the right follows the arrow on the left. -/
@[expose] def Permitted (a b : Letter Q) : Prop :=
  a.2.1 = b.1 ∧ ofArrow b.2.2 * ofArrow a.2.2 ∉ I

/-- Every nonempty permitted chain has a realisation starting at its first source. -/
theorem exists_path_of_isChain {a : Letter Q} {l : List (Letter Q)}
    (h : (a :: l).IsChain (Permitted I)) :
    ∃ (j : Q) (p : _root_.Quiver.Path a.1 j), word p = a :: l := by
  induction l generalizing a with
  | nil => exact ⟨_, a.2.2.toPath, rfl⟩
  | cons b l ih =>
    obtain ⟨hab, hl⟩ := List.isChain_cons_cons.mp h
    obtain ⟨i, j, e⟩ := a
    obtain ⟨m, n, f⟩ := b
    obtain rfl : j = m := hab.1
    obtain ⟨t, p, hp⟩ := ih hl
    exact ⟨t, e.toPath.comp p, by rw [word_comp, hp]; rfl⟩

variable {I}

/-- A surviving path has no forbidden adjacent pair. -/
theorem isChain_of_notMem [I.IsTwoSided] {p : _root_.Quiver.Path i j}
    (hp : (ofPath ⟨i, j, p⟩ : pathAlgebra k Q) ∉ I) : (word p).IsChain (Permitted I) := by
  induction p with
  | nil => exact .nil
  | cons p a ih =>
    have h := ih (fun h => hp (by rw [← ofArrow_mul_ofPath]; exact I.mul_mem_left _ h))
    cases p with
    | nil => exact .singleton _
    | cons p b =>
      simp only [word_cons, List.append_assoc, List.singleton_append] at h ⊢
      refine List.isChain_append_cons_cons.mpr ⟨h, ⟨rfl, ?_⟩, .singleton _⟩
      intro he
      apply hp
      rw [← ofArrow_mul_ofPath, ← ofArrow_mul_ofPath, ← mul_assoc]
      exact Ideal.mul_mem_right _ _ he

end

variable {k : Type w} [Ring k] [Finite Q] {I : Ideal (pathAlgebra k Q)}

/-- For quadratic monomial relations the adjacent pair test suffices. -/
theorem notMem_of_isChain [Nontrivial k] (hI : IsQuadraticMonomial I)
    {p : _root_.Quiver.Path i j} (hp : (word p).IsChain (Permitted I)) :
    (ofPath ⟨i, j, p⟩ : pathAlgebra k Q) ∉ I := by
  intro h
  rw [hI.eq_span, TwoSidedIdeal.mem_asIdeal, ofPath_mem_span_iff,
    Quiver.TotalPath.mem_pathsContaining_iff] at h
  obtain ⟨⟨s, t, q⟩, ⟨hq, hmem⟩, l, r, he⟩ := h
  change p = (l.comp q).comp r at he
  rw [he, word_comp, word_comp] at hp
  have hc := hp.left_of_append.right_of_append
  change q.length = 2 at hq
  cases q with
  | nil => simp at hq
  | cons q f =>
    cases q with
    | nil => simp at hq
    | cons q e =>
      cases q with
      | cons => simp at hq
      | nil =>
        change (ofPath ⟨s, t, e.toPath.cons f⟩ : pathAlgebra k Q) ∈ I at hmem
        rw [← ofArrow_mul_ofArrow] at hmem
        exact hc.rel.2 hmem

/-- Admissibility precludes arbitrarily long permitted chains, including repeated cycles. -/
theorem chain_bounded (hI : IsQuadraticMonomial I)
    (had : ∃ n, ∀ p : Quiver.TotalPath Q, n ≤ p.2.2.length → (ofPath p : pathAlgebra k Q) ∈ I) :
    ∃ n : ℕ, ∀ l : List (Letter Q), l.IsChain (Permitted I) → l.length ≤ n := by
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
  rw [length_word]
  exact le_of_not_ge fun hlen => notMem_of_isChain hI h (hn ⟨_, j, p⟩ hlen)

end TauCeti.PathAlgebra.Gentle
