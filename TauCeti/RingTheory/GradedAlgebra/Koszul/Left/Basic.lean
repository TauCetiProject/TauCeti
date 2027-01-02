/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.LinearResolution.DegreeZero

/-!
# Koszulity on the left

The left augmentation module is the regular graded quotient by positive degrees.
For a nonnegative grading, a linear resolution forces its self-Ext to vanish off the
diagonal. If degree zero is also semisimple, this condition characterizes left Koszulity.
Applying it to the ordinary opposite gives the right criterion.

Adapted from the unpublished `KoszulLeftCriterion.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`). The convention follows
Beilinson, Ginzburg and Soergel, *Koszul duality patterns in representation theory*,
Definition 1.1.2 and Proposition 2.1.3.
-/

public section

namespace TauCeti.InternalGrading

open CategoryTheory CategoryTheory.Abelian

universe w u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [GradedAlgebra G.piece]

/-- A grading is left Koszul if it is nonnegative and its left augmentation module admits
a linear graded projective resolution. -/
def IsLeftKoszul : Prop :=
  (∀ p < 0, G.piece p = ⊥) ∧
    ∃ r : GradedProjectiveResolution.{v, u, u, u} G.piece G.leftAugmentationModule.grading,
      r.IsLinear

/-- A linear projective resolution of the left augmentation module witnesses left
Koszulity for a nonnegative grading. -/
theorem isLeftKoszul_of_isLinear (hneg : ∀ p < 0, G.piece p = ⊥)
    {r : GradedProjectiveResolution.{v, u, u, u} G.piece G.leftAugmentationModule.grading}
    (hr : r.IsLinear) : G.IsLeftKoszul := ⟨hneg, r, hr⟩

/-- Negative pieces of a left Koszul grading vanish. -/
theorem IsLeftKoszul.piece_eq_bot_of_neg {G : InternalGrading k A ℤ} [GradedAlgebra G.piece]
    (h : G.IsLeftKoszul) (p : ℤ) (hp : p < 0) : G.piece p = ⊥ := h.1 p hp

/-- The actual left head has a linear resolution for any left Koszul grading. -/
theorem IsLeftKoszul.exists_isLinear {G : InternalGrading k A ℤ} [GradedAlgebra G.piece]
    (h : G.IsLeftKoszul) :
    ∃ r : GradedProjectiveResolution.{v, u, u, u} G.piece G.leftAugmentationModule.grading,
      r.IsLinear := h.2

/-- Under nonnegativity, a linear resolution forces left self-Ext to vanish off the diagonal. -/
theorem IsLeftKoszul.subsingleton_ext {G : InternalGrading k A ℤ} [GradedAlgebra G.piece]
    (h : G.IsLeftKoszul) [HasExt.{w} (GradedModuleCat.{u} G.piece)]
    (n : ℕ) (p : ℤ) (hnp : (n : ℤ) ≠ p) :
    Subsingleton (Ext.{w} G.leftAugmentationModule (G.leftAugmentationModule.shiftObj p) n) := by
  obtain ⟨r, hr⟩ := h.exists_isLinear
  exact hr.subsingleton_ext_shiftObj_of_ne
    (fun _ => G.leftAugmentationModule_piece_eq_bot h.piece_eq_bot_of_neg) n p hnp

/-- For a nonnegative grading with semisimple degree-zero ring, diagonal self-Ext
of the left augmentation module detects left Koszulity. -/
theorem isLeftKoszul_iff_subsingleton_ext (hneg : ∀ p < 0, G.piece p = ⊥)
    [IsSemisimpleRing (G.piece 0)] [HasExt.{w} (GradedModuleCat.{u} G.piece)] :
    G.IsLeftKoszul ↔ ∀ (n : ℕ) (p : ℤ), (n : ℤ) ≠ p →
      Subsingleton (Ext.{w} G.leftAugmentationModule (G.leftAugmentationModule.shiftObj p) n) := by
  exact (and_iff_right hneg).trans
    (GradedProjectiveResolution.exists_isLinear_iff_subsingleton_ext_gradedPositiveMulQuotient
      hneg G.leftAugmentationModule 0
      (fun _ hp => G.leftAugmentationModule_piece_eq_bot hneg hp.ne))

end TauCeti.InternalGrading
