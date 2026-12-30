/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Monomial.Paths
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Basic

/-!
# Maximal paths with unique continuation

A length bound ensures existence of a maximal extension. Uniqueness in both directions
fixes the two parts of the path on either side of the chosen arrow.
-/

public section

namespace TauCeti.PathAlgebra

universe u v w

open List

variable {Q : Type u} [Quiver.{v} Q] {k : Type w}

section
variable [Semiring k] {S : Type*} [Membership (pathAlgebra k Q) S] {I : S}

/-- Unique continuation determines the next letter, including its endpoint. -/
theorem permitted_right_unique (h : HasUniqueSuccessor I) :
    Relator.RightUnique (Permitted I) := by
  rintro ⟨i, j, a⟩ ⟨m, n, b⟩ ⟨s, t, c⟩ hab hac
  obtain rfl : j = m := hab.tgt_eq_src
  obtain rfl : j = s := hac.tgt_eq_src
  exact congrArg (fun x : Σ t : Q, j ⟶ t => (⟨j, x.1, x.2⟩ : Σ x y : Q, x ⟶ y))
    (congrArg Subtype.val ((h a).elim ⟨⟨n, b⟩, hab.notMem⟩ ⟨⟨t, c⟩, hac.notMem⟩))

/-- Unique continuation backwards determines the preceding letter. -/
theorem permitted_left_unique (h : HasUniquePredecessor I) :
    Relator.LeftUnique (Permitted I) := by
  rintro ⟨m, n, b⟩ ⟨s, t, c⟩ ⟨i, j, a⟩ hab hac
  obtain rfl : n = i := hab.tgt_eq_src
  obtain rfl : t = n := hac.tgt_eq_src
  exact congrArg (fun x : Σ u : Q, u ⟶ t => (⟨x.1, t, x.2⟩ : Σ x y : Q, x ⟶ y))
    (congrArg Subtype.val ((h a).elim ⟨⟨m, b⟩, hab.notMem⟩ ⟨⟨s, c⟩, hac.notMem⟩))

end

section
variable [Finite Q] [Ring k] {I : Ideal (pathAlgebra k Q)}

/-- Every arrow occurs exactly once among maximal surviving paths. The two parts of
the split specify the position, so even repetition on a single path is excluded. -/
theorem existsUnique_isMaximalPath_append_cons [Nontrivial k] (h : IsQuadraticMonomial I)
    (hb : ∃ n, ∀ p : Quiver.TotalPath Q, n ≤ p.2.2.length → (ofPath p : pathAlgebra k Q) ∈ I)
    (hc : HasUniqueContinuation I) (a : Σ x y : Q, x ⟶ y) :
    ∃! p : List (Σ x y : Q, x ⟶ y) × List (Σ x y : Q, x ⟶ y),
      IsMaximalPath I (p.1 ++ a :: p.2) := by
  simp only [isMaximalPath_iff_isMaximalChain h]
  exact existsUnique_isMaximalChain_append_cons (exists_length_le_of_isChain_permitted h hb)
    (permitted_right_unique hc.successor) (permitted_left_unique hc.predecessor) a

/-- An incoming arrow ends a unique maximal path if it has no permitted successor. -/
theorem existsUnique_isMaximalPath_append_singleton [Nontrivial k] {i : Q}
    (h : IsQuadraticMonomial I)
    (hb : ∃ n, ∀ p : Quiver.TotalPath Q, n ≤ p.2.2.length → (ofPath p : pathAlgebra k Q) ∈ I)
    (hc : HasUniqueContinuation I)
    {a : Σ j : Q, j ⟶ i} (ha : ∀ b : Σ j : Q, i ⟶ j, ¬ Permitted I ⟨a.1, i, a.2⟩ ⟨i, b.1, b.2⟩) :
    ∃! l, IsMaximalPath I (l ++ [⟨a.1, i, a.2⟩]) := by
  obtain ⟨⟨l, r⟩, hp, hu⟩ := existsUnique_isMaximalPath_append_cons h hb hc ⟨a.1, i, a.2⟩
  cases r with
  | nil => exact ⟨l, hp, fun m hm => congrArg Prod.fst (hu (m, []) hm)⟩
  | cons b r =>
    have hc := ((isMaximalPath_iff_isMaximalChain h).mp hp).isChain
    exact (forall_not_permitted_iff.mp ha b (List.isChain_split.mp hc).2.rel).elim

end

end TauCeti.PathAlgebra
