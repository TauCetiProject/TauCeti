/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.CountablyGenerated
public import TauCeti.RingTheory.GlobalDimension.Weak

import TauCeti.Algebra.Category.ModuleCat.Equivalence
import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Presentable
import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.CountablyGenerated

/-!
# Jensen's theorem: the global dimension of a ring with countably generated left ideals

If every left ideal of a ring `A` is countably generated, for instance if `A` is countable
(`Submodule.isCountablyGeneratedElement_of_countable`), then the left global dimension of `A` is
at most one more than its weak global dimension
(`TauCeti.globalDimension_le_weakGlobalDimension_add_one`). Since the weak global dimension is
left-right symmetric and bounded by the right global dimension, the left global dimension is then
at most one more than the right global dimension
(`TauCeti.globalDimension_le_globalDimension_mulOpposite_add_one`). In particular, the left and
right global dimensions of a countable ring differ by at most one.

## Implementation notes

Following the category-first convention of this part of the library, the ring theorem is not
proved directly. Left `A`-modules in a universe `v` in which `A` is small are the modules over the
small model in `v` of the one-object category `SingleObj Aᵐᵒᵖ`
(`TauCeti.moduleCatEquivModCatSmallModel`). Its representable modules correspond to finitely
generated left `A`-modules, whose submodules are countably generated when the left ideals are
(`Submodule.isCountablyGeneratedElement_of_forall_ideal`). Both dimensions are invariants of that
category, so the theorem is Jensen's theorem for modules over a preadditive category,
`TauCeti.ModCat.globalDimension_le_weakGlobalDimension_add_one`.

## References

* C. U. Jensen, *On homological dimensions of rings with countably generated ideals*,
  Math. Scand. 18 (1966), 97–105, §2, Theorem 1 and Corollary 1, pp. 100–101.
-/

public section

universe v u

open CategoryTheory

namespace TauCeti

open scoped SmallModel

variable (A : Type u) [Ring A] [Small.{v} A]

/-- If every left ideal of `A` is countably generated, then so is every submodule of every
representable module over the small model of `SingleObj Aᵐᵒᵖ`. -/
private theorem isCountablyGeneratedElement_subobject_yoneda_smallModel
    (hA : ∀ I : Ideal A, IsCountablyGeneratedElement I) (X : SmallModel.{v} (SingleObj Aᵐᵒᵖ))
    (S : Subobject ((ModCat.yoneda _).obj X)) : IsCountablyGeneratedElement S := by
  let E := moduleCatEquivModCatSmallModel.{v} A
  -- The representable module corresponds to a finitely generated left `A`-module `N`.
  let N : ModuleCat.{v} A := E.inverse.obj ((ModCat.yoneda _).obj X)
  have hN : ModCat.proj _ (E.functor.obj N) := (ModCat.proj _).prop_of_iso (E.counitIso.app _).symm
    (ModCat.proj_of_isFiniteFree (ModCat.isFiniteFree_yoneda_obj X))
  have : Module.Finite A N :=
    ((ModuleCat.proj_moduleCatEquivModCatSmallModel_functor_obj_iff N).1 hN).2
  rw [← (E.subobjectOrderIsoSubmodule _).isCountablyGeneratedElement_iff]
  exact Submodule.isCountablyGeneratedElement_of_forall_ideal hA _

/-- **Jensen's theorem.** If every left ideal of `A` is countably generated, then the left global
dimension of `A` is at most one more than its weak global dimension. -/
theorem globalDimension_le_weakGlobalDimension_add_one
    (hA : ∀ I : Ideal A, IsCountablyGeneratedElement I) :
    globalDimension.{v} A ≤ weakGlobalDimension.{v} A + 1 := by
  rw [weakGlobalDimension_eq_smallModel]
  exact (moduleCatEquivModCatSmallModel.{v} A).globalDimension_eq.trans_le
    (ModCat.globalDimension_le_weakGlobalDimension_add_one
      (isCountablyGeneratedElement_subobject_yoneda_smallModel A hA))

/-- If every left ideal of `A` is countably generated, then the left global dimension of `A` is at
most one more than its right global dimension. Applied to `A` and `Aᵐᵒᵖ`: if all left and all right
ideals of `A` are countably generated, for instance if `A` is countable, then its left and right
global dimensions differ by at most one. -/
theorem globalDimension_le_globalDimension_mulOpposite_add_one
    (hA : ∀ I : Ideal A, IsCountablyGeneratedElement I) :
    globalDimension.{v} A ≤ globalDimension.{v} Aᵐᵒᵖ + 1 :=
  (globalDimension_le_weakGlobalDimension_add_one A hA).trans
    (add_le_add_left (weakGlobalDimension_le_globalDimension_mulOpposite A) 1)

end TauCeti
