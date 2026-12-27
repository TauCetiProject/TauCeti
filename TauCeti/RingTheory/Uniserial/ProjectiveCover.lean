/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RingTheory.Jacobson.Semiperfect
public import TauCeti.RingTheory.Uniserial.Basic
import TauCeti.Algebra.Module.ProjectiveCover.Semiperfect

/-!
# Projective covers of uniserial modules

Over a semiperfect ring, a nonzero finitely generated uniserial module and its simple
top share a projective cover. In particular the covering projective is indecomposable.
-/

public section

namespace TauCeti

universe u

variable {R : Type u} [Ring R]

/-- A nonzero finitely generated uniserial module admits an indecomposable projective cover.
Indeed a projective cover also covers its simple top. -/
theorem exists_indecomposable_projectiveCover_of_total [IsSemiperfectRing R]
    (U : Type*) [AddCommGroup U] [Module R U] [Nontrivial U] [Module.Finite R U]
    [Std.Total (α := Submodule R U) (· ≤ ·)] :
    ∃ (T : Type u) (_ : AddCommGroup T) (_ : Module R T) (p : T →ₗ[R] U),
      IsProjectiveCover p ∧ IsIndecomposableModule R T := by
  obtain ⟨T, _, _, p, hp⟩ := exists_isProjectiveCover_of_isSemiperfectRing (R := R) U
  have := isSimpleModule_quotient_jacobson_of_total R U
  have h := hp.comp (Module.jacobson R U).mkQ_surjective (by
    rw [Submodule.ker_mkQ]
    exact isSuperfluous_jacobson)
  exact ⟨T, _, _, p, hp, h.isIndecomposableModule⟩

end TauCeti
