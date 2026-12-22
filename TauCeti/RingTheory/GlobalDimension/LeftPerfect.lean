/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.LeftPerfect
public import TauCeti.RingTheory.GlobalDimension.Weak

import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.GlobalDimension

/-!
# Global dimension of left perfect rings

Over a left perfect ring `A` (`TauCeti.IsLeftPerfectRing A`), every flat left module is
projective, so flat and projective dimensions of left modules agree
(`ModuleCat.flatDimension_eq_projectiveDimension_of_isLeftPerfectRing`, Bass) and the left global
dimension of `A` is its weak global dimension
(`TauCeti.globalDimension_eq_weakGlobalDimension_of_isLeftPerfectRing`). As the weak global
dimension does not distinguish left and right modules, the left and right global dimensions of a
ring that is left and right perfect agree
(`TauCeti.globalDimension_mulOpposite_of_isLeftPerfectRing`). This covers every semiprimary ring,
for instance every left or right Artinian ring, with no Noetherian hypothesis (Auslander).

The modules live in any universe `v` in which `A` is small. Left `A`-modules in `v` are the modules
over the small model in `v` of the one-object category `SingleObj Aᵐᵒᵖ`
(`TauCeti.moduleCatEquivModCatSmallModel`). That small model is left perfect, since it embeds
fully faithfully into the left perfect category `SingleObj Aᵐᵒᵖ`
(`CategoryTheory.Functor.isLeftPerfectCategory_of_fullyFaithful`). The equality of flat and
projective dimensions is therefore the statement for left perfect preadditive categories,
`TauCeti.IsLeftPerfectCategory.flatDimension_eq_projectiveDimension`, transported along that
equivalence, and taking suprema gives the equality of global and weak global dimensions, as in
`TauCeti.ModCat.globalDimension_eq_weakGlobalDimension_of_isLeftPerfectCategory`.

## Main results

* `ModuleCat.flatDimension_eq_projectiveDimension_of_isLeftPerfectRing`: over a left perfect ring,
  every left module has equal flat and projective dimensions.
* `TauCeti.globalDimension_eq_weakGlobalDimension_of_isLeftPerfectRing`: the left global
  dimension of a left perfect ring is its weak global dimension.
* `TauCeti.globalDimension_mulOpposite_of_isLeftPerfectRing`: a left and right perfect ring has
  equal left and right global dimensions.

## References

* M. Auslander, *On the dimension of modules and algebras (III). Global dimension*, Nagoya Math.
  J. 9 (1955), 67–77, §3, Corollaries 8 and 9, pp. 72–73, for semiprimary rings.
* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §5E, Theorem (5.70) (Bass) and Corollary (5.71), pp. 187–188, stated there for right modules
  over right perfect rings.
-/

public section

open CategoryTheory

open scoped SmallModel

universe v u

namespace ModuleCat

open TauCeti

variable {A : Type u} [Ring A] [Small.{v} A] [IsLeftPerfectRing A]

/-- **Bass.** Over a left perfect ring, every left module has equal flat and projective
dimensions. -/
theorem flatDimension_eq_projectiveDimension_of_isLeftPerfectRing (M : ModuleCat.{v} A) :
    flatDimension M = projectiveDimension M := by
  -- The small model in `v` of `SingleObj Aᵐᵒᵖ` embeds into the left perfect `SingleObj Aᵐᵒᵖ`.
  have : IsLeftPerfectCategory (SmallModel.{v} (SingleObj Aᵐᵒᵖ)) :=
    (equivSmallModel.{v} (SingleObj Aᵐᵒᵖ)).symm.functor.isLeftPerfectCategory_of_fullyFaithful
  rw [flatDimension_eq_smallModel, IsLeftPerfectCategory.flatDimension_eq_projectiveDimension,
    (moduleCatEquivModCatSmallModel.{v} A).projectiveDimension_functor_obj]

end ModuleCat

namespace TauCeti

variable {A : Type u} [Ring A] [Small.{v} A] [IsLeftPerfectRing A]

variable (A) in
/-- **The global dimension of a left perfect ring is its weak global dimension.** -/
theorem globalDimension_eq_weakGlobalDimension_of_isLeftPerfectRing :
    globalDimension.{v} A = weakGlobalDimension.{v} A := by
  simp only [Abelian.globalDimension_def, weakGlobalDimension_def,
    ModuleCat.flatDimension_eq_projectiveDimension_of_isLeftPerfectRing]

variable (A) in
/-- **A left and right perfect ring has equal left and right global dimensions.** Both are equal
to its weak global dimension, by `globalDimension_eq_weakGlobalDimension_of_isLeftPerfectRing` for
`A` and for `Aᵐᵒᵖ` and `weakGlobalDimension_mulOpposite`; this theorem states only the equality
of the two global dimensions. This applies to every semiprimary ring, for instance every left or
right Artinian ring. -/
theorem globalDimension_mulOpposite_of_isLeftPerfectRing [IsLeftPerfectRing Aᵐᵒᵖ] :
    globalDimension.{v} Aᵐᵒᵖ = globalDimension.{v} A := by
  rw [globalDimension_eq_weakGlobalDimension_of_isLeftPerfectRing,
    globalDimension_eq_weakGlobalDimension_of_isLeftPerfectRing, weakGlobalDimension_mulOpposite]

end TauCeti
