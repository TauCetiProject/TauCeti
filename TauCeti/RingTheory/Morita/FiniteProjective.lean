/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Morita
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj

/-!
# Modules over the category of finitely generated projective modules

The one-object category of the opposite ring has finitely generated projectives equivalent
to the finitely generated projective left modules of the ring. The completion equivalence
then identifies left modules with contravariant additive functors on those projectives.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §1, pp. 10–12 and §3, p. 18.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable (A : Type u) [Ring A]

/-- The one-object module equivalence restricts to the finitely generated projectives. -/
noncomputable def finiteProjectiveModulesEquivProj :
    (finiteProjectiveModules A).FullSubcategory ≌
      (ModCat.proj (SingleObj Aᵐᵒᵖ)).FullSubcategory :=
  (moduleCatEquivModCat A).congrFullSubcategory <| by
    ext M
    rw [ObjectProperty.prop_inverseImage_iff, ModCat.proj_iff,
      ModuleCat.projective_moduleCatEquivModCat_functor_obj_iff,
      ModuleCat.isFinitelyGeneratedFunctor_moduleCatEquivModCat_iff, finiteProjectiveModules_iff]
    exact (and_congr (IsProjective.iff_projective (R := A) M).symm Iff.rfl).trans and_comm

/-- The comparison of finitely generated projectives preserves addition of morphisms. -/
instance : (finiteProjectiveModulesEquivProj A).functor.Additive := by
  unfold finiteProjectiveModulesEquivProj
  infer_instance

/-- Contravariant additive functors on the finitely generated projective left modules of a
ring `A` are equivalent to left `A`-modules. -/
noncomputable def modCatFiniteProjectiveModulesEquiv :
    ModCat.{u} (finiteProjectiveModules A).FullSubcategory ≌ ModuleCat.{u} A := by
  let e := finiteProjectiveModulesEquivProj A
  letI : e.op.functor.Additive := inferInstanceAs e.functor.op.Additive
  exact (e.op.additiveCongrLeft (E := AddCommGrpCat.{u})).trans
    ((ModCat.modCatProjEquiv (SingleObj Aᵐᵒᵖ)).trans (moduleCatEquivModCat A).symm)

end TauCeti
