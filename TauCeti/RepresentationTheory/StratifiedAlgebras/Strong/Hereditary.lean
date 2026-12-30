/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.GlobalDimension
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Strong.Criterion

/-!
# Adapted orders on hereditary rings

On a left Artinian hereditary ring every adapted partial order is left strongly
quasihereditary. In particular, this applies to every linear order on the simple labels.

For rings of left global dimension at most one with nilpotent Jacobson radical,
the division condition holds for any reflexive relation. Adaptedness and finite
generation of the standard kernels then give the higher standard flags by the
projective kernel criterion.

## References

* M. Flores, Y. Kimura and B. Rognerud,
  [Combinatorics of quasi-hereditary structures](https://arxiv.org/abs/2004.04726v3),
  Proposition 2.14, for quasiheredity in the Artin algebra case.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w}

/-- Every adapted partial order on the simples of a hereditary ring with nilpotent
Jacobson radical is left strongly quasihereditary if the standard kernels are finitely
generated. Both nilpotence and finite generation hold for left Artinian rings. -/
theorem IsAdapted.isLeftStronglyQuasihereditary [PartialOrder I]
    {D : LabelledCovers.{u, v} R I} [∀ i, Module.Finite R (standardKernel D.P i)]
    (h : IsAdapted D) (hd : globalDimension.{v} R ≤ 1) (hJ : IsNilpotent (Ring.jacobson R)) :
    IsLeftStronglyQuasihereditary D := by
  refine (isLeftStronglyQuasihereditary_def D).mpr
    ⟨?_, hasDivisionStandardEnds_of_globalDimension_le_one D hd hJ⟩
  refine (isLeftStronglyPrestandardlyStratified_iff_isAdapted_and_projective D).mpr
    ⟨h, fun i ↦ ?_⟩
  exact (hasProjectiveDimensionLE_one_standardQuotient_iff D.P i).mp
    ((Abelian.globalDimension_le_iff_hasProjectiveDimensionLE (ModuleCat.{v} R) 1).mp
      (by simpa using hd) _)

end TauCeti.StratifiedAlgebras
