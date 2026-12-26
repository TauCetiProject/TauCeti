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

variable {Q : Type u} [Quiver.{v} Q] [Finite Q] {k : Type w}

section
variable [Semiring k] {I : Ideal (pathAlgebra k Q)}

/-- Unique continuation determines the next letter, including its endpoint. -/
theorem permitted_right_unique (h : HasUniqueSuccessor I) :
    ∀ a b c, Permitted I a b → Permitted I a c → b = c := by
  rintro ⟨i, j, a⟩ ⟨m, n, b⟩ ⟨s, t, c⟩ hab hac
  obtain ⟨he, hb⟩ := (permitted_iff I).mp hab
  obtain ⟨hf, hc⟩ := (permitted_iff I).mp hac
  obtain rfl : j = m := he
  obtain rfl : j = s := hf
  exact congrArg (fun x : Σ t : Q, j ⟶ t => (⟨j, x.1, x.2⟩ : Σ x y : Q, x ⟶ y))
    (congrArg Subtype.val ((h a).elim ⟨⟨n, b⟩, hb⟩ ⟨⟨t, c⟩, hc⟩))

/-- Unique continuation backwards determines the preceding letter. -/
theorem permitted_left_unique (h : HasUniquePredecessor I) :
    ∀ a b c, Permitted I b a → Permitted I c a → b = c := by
  rintro ⟨i, j, a⟩ ⟨m, n, b⟩ ⟨s, t, c⟩ hab hac
  obtain ⟨he, hb⟩ := (permitted_iff I).mp hab
  obtain ⟨hf, hc⟩ := (permitted_iff I).mp hac
  obtain rfl : n = i := he
  obtain rfl : t = n := hf
  exact congrArg (fun x : Σ u : Q, u ⟶ t => (⟨x.1, t, x.2⟩ : Σ x y : Q, x ⟶ y))
    (congrArg Subtype.val ((h a).elim ⟨⟨m, b⟩, hb⟩ ⟨⟨s, c⟩, hc⟩))

end

section
variable [Ring k] {I : Ideal (pathAlgebra k Q)}

/-- Every arrow occurs exactly once among maximal surviving paths. The two parts of
the split specify the position, so even repetition on a single path is excluded. -/
theorem existsUnique_maximalPath [Nontrivial k] (h : IsQuadraticMonomial I)
    (hb : ∃ n, ∀ p : Quiver.TotalPath Q, n ≤ p.2.2.length → (ofPath p : pathAlgebra k Q) ∈ I)
    (hc : HasUniqueContinuation I) (a : Σ x y : Q, x ⟶ y) :
    ∃! p : List (Σ x y : Q, x ⟶ y) × List (Σ x y : Q, x ⟶ y),
      IsMaximalPath I (p.1 ++ a :: p.2) := by
  simp only [isMaximalPath_iff h]
  exact existsUnique_split (chain_bounded h hb) (permitted_right_unique hc.successor)
    (permitted_left_unique hc.predecessor) a

end

end TauCeti.PathAlgebra
