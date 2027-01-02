/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.TorsionComparison
public import TauCeti.RingTheory.AdicCompletion.ShiftComparison

/-!
# Failure of derived completion to commute with the scalar torsion quotient

In the polynomial module where the variable `t` acts as the backward shift
minus a regular nonunit `x`, the comparison through the derived `x`-completion
unit is not invertible. This applies to the two-variable polynomial example
over every nonzero commutative ring.
-/

public section

noncomputable section

open CategoryTheory Polynomial Module Finsupp AdicCompletion

universe u w

namespace TauCeti

variable {R : Type u} [CommRing R] {x : R}

lemma isSMulRegular_shiftModule (hx : IsLeftRegular x) :
    IsSMulRegular (AEval' (shiftSub x)) (C x) := by
  rw [← Polynomial.algebraMap_eq, isSMulRegular_algebraMap_iff R[X]]
  exact IsSMulRegular.of_injective (AEval'.of (shiftSub x)).symm
    (AEval'.of (shiftSub x)).symm.injective hx.isSMulRegular.finsupp

theorem not_isIso_derivedTorsionComparison_shift
    [HasDerivedCategory.{w} (ModuleCat.{u} R[X])] (hx : IsLeftRegular x) (hu : ¬ IsUnit x) :
    ¬ IsIso (derivedTorsionComparison (I := Ideal.span {C x})
      (AEval' (shiftSub x)) X (Submodule.fg_span_singleton (C x))) := by
  rw [isIso_derivedTorsionComparison_iff X (isSMulRegular_shiftModule hx)]
  have h := not_bijective_shiftComparison (I := Ideal.span {x}) hx
    (Ideal.subset_span (by simp)) (fun h ↦ hu (Ideal.span_singleton_eq_top.mp h))
  rwa [Ideal.map_span, Set.image_singleton, Polynomial.algebraMap_eq] at h

theorem not_isIso_derivedTorsionComparison_polynomial [Nontrivial R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R[X][X])] :
    ¬ IsIso (derivedTorsionComparison (I := Ideal.span {C (X : R[X])})
      (AEval' (shiftSub (X : R[X]))) X (Submodule.fg_span_singleton (C X))) :=
  not_isIso_derivedTorsionComparison_shift isRegular_X.left not_isUnit_X

end TauCeti
