/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.SimplyLaced.Basic
public import TauCeti.RepresentationTheory.Quiver.D4.EulerForm

/-!
# The twelve branches of the inward-oriented D₄ diagram

The comparison with positive roots gives the branch count for a diagram with a
trivalent vertex. Here the rank is four and the Coxeter number is six.
-/

public section

namespace TauCeti.Quiver.D4

open DimensionSequence

/-- The simply laced graph with the three arrows pointing to the center. -/
def labeledGraph : LabeledGraph D4 where
  label
    | .outer _, .center => [1, 1, 1]
    | _, _ => [0, 0]
  isDimensionSequence a b := by
    cases a <;> cases b <;> first | exact .base | exact typeA₂.1

@[simp] theorem label_labeledGraph (a b : D4) :
    labeledGraph.label a b = match a, b with
      | .outer _, .center => [1, 1, 1]
      | _, _ => [0, 0] := by
  cases a <;> cases b <;> rfl

/-- The nontrivial labels give exactly the three arrows of the standard quiver. -/
theorem isSimplyLacedLabeling_labeledGraph :
    labeledGraph.IsSimplyLacedLabeling (inferInstance : _root_.Quiver.{1} D4) := by
  constructor
  intro a b
  cases a <;> cases b <;> simp

/-- The branch count is `4 * 6 / 2 = 12`. -/
theorem ncard_branchSystem_labeledGraph : labeledGraph.branchSystem.ncard = 12 :=
  (isSimplyLacedLabeling_labeledGraph.ncard_branchSystem titsForm_posDef).trans card_positiveRoots

end TauCeti.Quiver.D4
