/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.ShiftedCorner
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Yoneda.Right

/-!
# Arrow corners in the whole vertex sum

Inserting a named arrow class into its corner of the biproduct of the vertex heads
preserves the shifted composition. The right corner has source and target exchanged
relative to the left corner. `ExtCorner.entry_insert` recovers the original arrow class.
-/

public noncomputable section

namespace TauCeti.PathAlgebra

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe t t' t'' u v w

variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

attribute [local instance] integerGradedAlgebra

local notation "G" => InternalGrading.ofDecomposition (integerGrade k Q)
local notation "R" => Equivalence.functor
  (GradedModuleCat.shift (InternalGrading.piece (InternalGrading.opposite G)))
local notation "L" => Equivalence.functor (GradedModuleCat.shift (integerGrade k Q))

section Right

variable [HasExt.{t'} (GradedModuleCat.{max u v w} (integerGrade k Qᵒᵖ))]
  [HasExt.{t''} (GradedModuleCat.{max u v w}
    (InternalGrading.piece (InternalGrading.opposite
      (InternalGrading.ofDecomposition (integerGrade k Q)))))]
  [HasBiproduct (gradedRightVertexSimple (Q := Q) k)]

/-- The right whole-sum class from a named arrow, with the target vertex of the arrow
as the source of the extension. -/
abbrev wholeRightArrow {i j : Q} [Finite ((l : Qᵒᵖ) × (Opposite.op j ⟶ l))] (a : i ⟶ j) :=
  ExtCorner.insert (gradedRightVertexSimple (Q := Q) k) R (gradedRightArrowExtClass k a)

/-- Free paths have vanishing shifted right Yoneda products also in the whole vertex sum. -/
theorem wholeRightArrow_comp_mapExactFunctor_eq_zero {i j l : Q}
    [Finite ((m : Qᵒᵖ) × (Opposite.op j ⟶ m))]
    [Finite ((m : Qᵒᵖ) × (Opposite.op l ⟶ m))]
    (a : i ⟶ j) (b : j ⟶ l) :
    (wholeRightArrow k b).comp ((wholeRightArrow k a).mapExactFunctor R)
        (show 1 + 1 = 2 by rfl) = 0 := by
  refine (ExtCorner.insert_comp_mapExactFunctor (gradedRightVertexSimple (Q := Q) k) R R
    (gradedRightArrowExtClass k b) (gradedRightArrowExtClass k a)).trans ?_
  exact (ExtCorner.insert_eq_zero_iff (gradedRightVertexSimple (Q := Q) k) (R ⋙ R)
    (i := l) (j := i) _).2 (gradedRightArrowExtClass_comp_mapExactFunctor_eq_zero k a b)

end Right

section Left

variable [HasExt.{t} (GradedModuleCat.{max u v w} (integerGrade k Q))]
  [HasBiproduct (gradedVertexSimple k Q)]

/-- The left whole-sum class from a named arrow. -/
abbrev wholeLeftArrow {i j : Q} [Finite ((l : Q) × (i ⟶ l))] (a : i ⟶ j) :=
  ExtCorner.insert (gradedVertexSimple k Q) L (gradedArrowExtClass k a)

/-- In the left whole vertex sum the chronological first arrow is applied first,
and the shifted product for consecutive arrows vanishes. -/
theorem wholeLeftArrow_comp_mapExactFunctor_eq_zero {i j l : Q}
    [Finite ((m : Q) × (i ⟶ m))] [Finite ((m : Q) × (j ⟶ m))]
    (a : i ⟶ j) (b : j ⟶ l) :
    (wholeLeftArrow k a).comp ((wholeLeftArrow k b).mapExactFunctor L)
        (show 1 + 1 = 2 by rfl) = 0 := by
  refine (ExtCorner.insert_comp_mapExactFunctor (gradedVertexSimple k Q) L L
    (gradedArrowExtClass k a) (gradedArrowExtClass k b)).trans ?_
  exact (ExtCorner.insert_eq_zero_iff (gradedVertexSimple k Q) (L ⋙ L)
    (i := i) (j := l) _).2 (gradedArrowExtClass_comp_mapExactFunctor_eq_zero k a b)

end Left

end TauCeti.PathAlgebra
