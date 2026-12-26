/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.ExtOrthogonal.Dimension
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Strong.Basic

/-!
# Left strong stratification and quotient closure

For a prestandard stratification, left strength is equivalent to quotient closure
of the degree-one right Ext orthogonal to the standards or to their finite flags.
It is enough to test quotients of injectives. This gives the homological part of
C. M. Ringel, [Iyama's finiteness theorem via strongly
quasi-hereditary algebras](https://arxiv.org/abs/0912.5001), Appendix A1,
without assuming division endomorphism rings or identifying the orthogonal with
a class of costandard flags.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] (D : LabelledCovers.{u, v} R I)
  [HasExt.{t} (ModuleCat.{v} R)] [EnoughInjectives (ModuleCat.{v} R)]

/-- A prestandard stratification is left strong exactly when the right Ext¹ orthogonal
to the standard-filtered modules is closed under quotients. -/
theorem
  isLeftStronglyPrestandardlyStratified_iff_isClosedUnderQuotients_extRightOrthogonal_hasFiniteFlag
    : IsLeftStronglyPrestandardlyStratified D ↔ IsPrestandardlyStratified D ∧
      (((ExactStructure.abelian _).hasFiniteFlag
        (standardObjects D.P Set.univ)).extRightOrthogonal 1).IsClosedUnderQuotients := by
  rw [isLeftStronglyPrestandardlyStratified_iff_hasProjectiveDimensionLE_of_hasFiniteFlag]
  exact and_congr_right' (ObjectProperty.isClosedUnderQuotients_extRightOrthogonal_iff _ 0).symm

/-- A prestandard stratification is left strong exactly when the right Ext¹ orthogonal
to the standards is closed under quotients. -/
theorem isLeftStronglyPrestandardlyStratified_iff_isClosedUnderQuotients_extRightOrthogonal :
    IsLeftStronglyPrestandardlyStratified D ↔ IsPrestandardlyStratified D ∧
      ((standardObjects D.P Set.univ).extRightOrthogonal 1).IsClosedUnderQuotients := by
  rw [isLeftStronglyPrestandardlyStratified_iff_hasProjectiveDimensionLE_of_hasFiniteFlag]
  apply and_congr_right'
  exact (ExactStructure.forall_hasProjectiveDimensionLT_iff_forall_of_hasFiniteFlag
    (standardObjects D.P Set.univ) 2).symm.trans
      ((standardObjects D.P Set.univ).isClosedUnderQuotients_extRightOrthogonal_iff 0).symm

/-- A prestandard stratification is left strong exactly when every quotient of an injective
lies in the right Ext¹ orthogonal to the standards. -/
theorem isLeftStronglyPrestandardlyStratified_iff_extRightOrthogonal_of_injective_of_epi :
    IsLeftStronglyPrestandardlyStratified D ↔ IsPrestandardlyStratified D ∧
      ∀ ⦃J M : ModuleCat.{v} R⦄ [Injective J] (p : J ⟶ M) [Epi p],
        (standardObjects D.P Set.univ).extRightOrthogonal 1 M := by
  rw [isLeftStronglyPrestandardlyStratified_iff_isClosedUnderQuotients_extRightOrthogonal]
  apply and_congr_right'
  exact ((standardObjects D.P Set.univ).isClosedUnderQuotients_extRightOrthogonal_iff 0).trans
    (ObjectProperty.forall_hasProjectiveDimensionLE_iff_extRightOrthogonal_of_injective_of_epi _ 0)

end TauCeti.StratifiedAlgebras
