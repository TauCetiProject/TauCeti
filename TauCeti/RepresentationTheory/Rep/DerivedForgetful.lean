/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Non-fullness of the derived forgetful functor on representations

The projection onto the identity basis vector of the left regular representation
obstructs fullness in degree zero.

## Main result

* `TauCeti.Rep.mapDerivedCategory_forget₂_moduleCat_not_full_of_nontrivial`: for a nontrivial
  monoid and a nontrivial ring, the functor from the derived category of representations
  to that of modules induced by forgetting the action is not full.

## References

* Peter Scholze, *Étale cohomology of diamonds*, 2026, §17, p. 98, for the pullback context.
* Mathlib, `Functor.mapDerivedCategorySingleFunctor` and the full and faithful instances
  for `DerivedCategory.singleFunctor`.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra

namespace TauCeti.Rep

open _root_.Rep

universe u v w w'

/-- For a nontrivial ring `k` and a nontrivial monoid `G`, forgetting the action
on `k`-linear representations of `G` induces a non-full functor on derived categories. -/
theorem mapDerivedCategory_forget₂_moduleCat_not_full_of_nontrivial
    (k : Type u) [Ring k] [Nontrivial k] (G : Type v) [Monoid G] [Nontrivial G]
    [HasDerivedCategory.{w} (Rep.{max u v} k G)]
    [HasDerivedCategory.{w'} (ModuleCat.{max u v} k)] :
    ¬ (forget₂ (Rep.{max u v} k G) (ModuleCat.{max u v} k)).mapDerivedCategory.Full := by
  classical
  let F := forget₂ (Rep.{max u v} k G) (ModuleCat.{max u v} k)
  intro h
  let _ : F.mapDerivedCategory.Full := h
  let _ : F.Full := Functor.Full.of_comp_faithful_iso (F.mapDerivedCategorySingleFunctor 0).symm
  let q : k[G] →ₗ[k] k[G] := (MonoidAlgebra.lsingle (R := k) (1 : G)).comp
    ((FunLike.evalLinearMap k (G →₀ k) 1).comp (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
  let p : F.obj (leftRegular k G) ⟶ F.obj (leftRegular k G) := ModuleCat.ofHom q
  obtain ⟨f, hf⟩ := F.map_surjective p
  have hq : f.hom.toLinearMap = q := by
    simp only [F, forget₂_moduleCat_map, p] at hf
    simpa only [ModuleCat.hom_ofHom] using! congrArg ModuleCat.Hom.hom hf
  have hp (x : k[G]) : f.hom x = MonoidAlgebra.single 1 (x.coeff 1) := by
    rw [← Representation.IntertwiningMap.toLinearMap_apply, hq]
    simp only [q, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      FunLike.evalLinearMap_apply, MonoidAlgebra.coeffLinearEquiv_apply,
      MonoidAlgebra.lsingle_apply]
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have ha : (leftRegular k G).ρ g (MonoidAlgebra.single 1 1) = MonoidAlgebra.single g 1 := by
    simpa only [smul_eq_mul, mul_one] using Representation.ofMulAction_single (k := k) g (1 : G) 1
  have he := hom_comm_apply f g (MonoidAlgebra.single 1 1)
  rw [ha, hp, hp] at he
  simp [hg, ha] at he
  exact MonoidAlgebra.single_ne_zero.mpr one_ne_zero he.symm

end TauCeti.Rep
