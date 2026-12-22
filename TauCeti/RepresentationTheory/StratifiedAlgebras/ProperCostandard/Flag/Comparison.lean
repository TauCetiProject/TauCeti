/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Flag.Basic
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Flag
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Comparison

/-!
# Comparison of proper and ordinary costandard factors

When standards have division endomorphism rings, the proper and ordinary costandards
give the same allowed factors for each label set. This transports flag orthogonality.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {E : I → ModuleCat.{v} R}

variable [PartialOrder I] {D : LabelledCovers.{u, v} R I}
  {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)] {i j : I}

namespace HasDivisionStandardEnds

/-- The ordinary and proper costandard factor classes agree on every set of labels. -/
theorem properCostandardObjects_eq_costandardObjects (hd : HasDivisionStandardEnds D)
    (hι : ∀ k, IsEssentialMono (ι k)) (s : Set I) :
    properCostandardObjects ι s = costandardObjects E s := by
  funext M
  apply propext
  rw [properCostandardObjects, costandardObjects, ObjectProperty.ofObjOn_iff,
    ObjectProperty.ofObjOn_iff]
  constructor
  · rintro ⟨j, hj, ⟨e⟩⟩
    exact ⟨j, hj, ⟨e ≪≫ hd.properCostandardIsoCostandard hι j⟩⟩
  · rintro ⟨j, hj, ⟨e⟩⟩
    exact ⟨j, hj, ⟨e ≪≫ (hd.properCostandardIsoCostandard hι j).symm⟩⟩

end HasDivisionStandardEnds

end TauCeti.StratifiedAlgebras
