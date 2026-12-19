/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.LabelledCovers
public import TauCeti.RingTheory.Biserial.Basic

/-!
# Testing left biseriality on projective covers

By `TauCeti.LabelledCovers.existsUnique_nonempty_iso_projective_iff`, the sources of the
labelled covers represent all finitely generated indecomposable projectives exactly once.
Checking their radicals suffices for left biseriality. The test is finite by
`TauCeti.LabelledCovers.finite` and allows a choice of simple representatives in any
universe in which the ring is small.
-/

public section

namespace TauCeti.LabelledCovers

universe u v

/-- A ring is left biserial exactly when the source of every labelled cover has biserial
radical. The labels may be chosen independently of any idempotent decomposition. -/
theorem isLeftBiserial_iff {R : Type u} [Ring R] [Small.{v} R] {I : Type*}
    (D : LabelledCovers.{u, v} R I) :
    IsLeftBiserial R ↔ ∀ i, HasBiserialRadical R (D.P i) := by
  refine ⟨fun h i ↦ h.hasBiserialRadical (D.cover i).isIndecomposableModule, fun h ↦ ?_⟩
  apply (isLeftBiserial_iff_of_small.{u, v} R).mpr
  intro P _ _ _ _ hP
  obtain ⟨i, ⟨f⟩, -⟩ := (D.existsUnique_nonempty_iso_projective_iff (ModuleCat.of R P)).mpr
    ⟨inferInstance, inferInstance, hP⟩
  exact f.toLinearEquiv.hasBiserialRadical_iff.mp (h i)

end TauCeti.LabelledCovers
