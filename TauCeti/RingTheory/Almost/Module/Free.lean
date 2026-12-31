/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import TauCeti.RingTheory.Almost.Module.Object

/-!
# Free modules over an almost algebra

For a basic setup `S` over a commutative ring `V` and an almost algebra `A`,
`TauCeti.Almost.Algebra.free` sends a type `I` to the almostification of the free
module on `I` over the algebra `A_*` of almost elements, transported to an `A`-module.
The formulas `free_obj` and `free_map` describe the functor on objects and morphisms.
The adjunction `freeAdj` identifies maps out of this module with functions from `I`
to the almost elements of the target.

The unit formula `freeAdj_unit_app` gives the generator `freeMk`, which corresponds
to the ordinary basis vector by `freeMk_eq`.
The formulas `freeAdj_homEquiv_apply` and `freeAdj_homEquiv_symm_apply` give the
two directions of the universal property. The generators determine maps by
`free_hom_ext` and are natural in the type by `free_map_apply`.

## References

* O. Gabber, L. Ramero, *Almost ring theory*, Lecture Notes in Mathematics 1800,
  §2.2, in particular Corollary 2.2.18.
* Mathlib `ModuleCat.adj` and Tau Ceti `Module.adjElements`, `Algebra.moduleEquiv`
  and `Algebra.moduleEquivElementsIso`.
* AI assistance: OpenAI Codex (gpt-6.2-sol, medium and gpt-6.3-astra, medium).
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.Almost.Algebra

universe u

variable {V : Type u} [CommRing V] (S : BasicSetup V) (A : Algebra S)

/-- The free `A`-module on a type is the almostification of the free `A_*`-module,
transported through the equivalence of module categories. The object formula is exposed for
the dependent endpoints in `free_map` and `freeMk_eq`. -/
-- @[expose] is needed for the endpoints of `free_map` and `freeMk_eq`.
@[expose]
def free : Type u ⥤ Mod (Module S) A.X :=
  ModuleCat.free ((elements S).obj A) ⋙
    (Module.toAlmost (S.baseChange ((elements S).obj A)) ⋙ (moduleEquiv S A).inverse)

/-- The object of the free functor is obtained by almostifying the ordinary free module. -/
theorem free_obj (I : Type u) :
    (free S A).obj I = (moduleEquiv S A).inverse.obj
      ((Module.toAlmost (S.baseChange ((elements S).obj A))).obj
        ((ModuleCat.free ((elements S).obj A)).obj I)) := (rfl)

/-- The map of the free functor is the transport of the almostified ordinary free map. -/
theorem free_map {I J : Type u} (f : I ⟶ J) :
    (free S A).map f = (moduleEquiv S A).inverse.map
      ((Module.toAlmost (S.baseChange ((elements S).obj A))).map
        ((ModuleCat.free ((elements S).obj A)).map f)) := (rfl)

/-- The free `A`-module functor is left adjoint to the underlying set of almost elements. -/
def freeAdj : free S A ⊣ moduleElements S A ⋙ forget _ :=
  ((ModuleCat.adj ((elements S).obj A)).comp
    ((Module.adjElements (S.baseChange ((elements S).obj A))).comp
      (moduleEquiv S A).symm.toAdjunction)).ofNatIsoRight
    (Functor.isoWhiskerRight (moduleEquivElementsIso S A) (forget _))

/-- The generator indexed by `i` is the value of the unit of the free adjunction. -/
def freeMk {I : Type u} (i : I) : (moduleElements S A).obj ((free S A).obj I) :=
  (freeAdj S A).unit.app I i

/-- The unit of the free adjunction sends each index to its generator. -/
theorem freeAdj_unit_app {I : Type u} (i : I) :
    (freeAdj S A).unit.app I i = freeMk S A i := (rfl)

/-- The generator is the image of the ordinary free generator under almostification
and the comparison of almost elements. -/
theorem freeMk_eq {I : Type u} (i : I) :
    freeMk S A i =
      ((moduleEquivElementsIso S A).hom.app ((free S A).obj I)).hom
        (((Module.adjElements (S.baseChange ((elements S).obj A))).homEquiv _ _
          ((moduleEquiv S A).counitIso.inv.app
            ((Module.toAlmost (S.baseChange ((elements S).obj A))).obj
              ((ModuleCat.free ((elements S).obj A)).obj I)))).hom (ModuleCat.freeMk i)) := by
  have h := Adjunction.homEquiv_ofNatIsoRight_apply
    ((ModuleCat.adj ((elements S).obj A)).comp
      ((Module.adjElements (S.baseChange ((elements S).obj A))).comp
        (moduleEquiv S A).symm.toAdjunction))
    (Functor.isoWhiskerRight (moduleEquivElementsIso S A) (forget _)) (X := I) (𝟙 _)
  rw [Adjunction.homEquiv_id] at h
  simp only [Adjunction.comp_homEquiv, Equiv.trans_apply, Functor.comp_obj] at h
  rw [ModuleCat.adj_homEquiv, Adjunction.homEquiv_id, Equivalence.toAdjunction_unit,
    Equivalence.symm_unit] at h
  have hi := types_congr_hom h i
  rw [types_comp_apply] at hi
  exact hi

/-- The universal bijection evaluates a module morphism on the generators. -/
-- Use rw because Functor.comp_obj simplifies the codomain first.
theorem freeAdj_homEquiv_apply {I : Type u} {M : Mod (Module S) A.X}
    (f : (free S A).obj I ⟶ M) (i : I) :
    (freeAdj S A).homEquiv I M f i = ((moduleElements S A).map f).hom (freeMk S A i) := by
  rw [Adjunction.homEquiv_unit]
  exact types_comp_apply _ _ i

/-- The module morphism corresponding to a function takes the prescribed values on generators. -/
-- Use rw because moduleElements_map_hom_apply converts the left side to composition.
theorem freeAdj_homEquiv_symm_apply {I : Type u} {M : Mod (Module S) A.X}
    (g : I ⟶ (moduleElements S A ⋙ forget _).obj M) (i : I) :
    ((moduleElements S A).map (((freeAdj S A).homEquiv I M).symm g)).hom
      (freeMk S A i) = g i := by
  rw [← freeAdj_homEquiv_apply, Equiv.apply_symm_apply]

/-- Two maps out of a free almost module agree if they agree on each generator. -/
theorem free_hom_ext {I : Type u} {M : Mod (Module S) A.X}
    {f g : (free S A).obj I ⟶ M}
    (h : ∀ i, ((moduleElements S A).map f).hom (freeMk S A i) =
      ((moduleElements S A).map g).hom (freeMk S A i)) : f = g := by
  apply ((freeAdj S A).homEquiv I M).injective
  refine ConcreteCategory.hom_ext _ _ fun i ↦ ?_
  exact (freeAdj_homEquiv_apply S A f i).trans ((h i).trans (freeAdj_homEquiv_apply S A g i).symm)

/-- The map induced by a function takes every generator to the corresponding generator. -/
-- Use rw because moduleElements_map_hom_apply converts the left side to composition.
theorem free_map_apply {I J : Type u} (f : I ⟶ J) (i : I) :
    ((moduleElements S A).map ((free S A).map f)).hom (freeMk S A i) =
      freeMk S A (f i) := by
  have h := types_congr_hom ((freeAdj S A).unit_naturality f) i
  rw [types_comp_apply, types_comp_apply] at h
  exact h

end TauCeti.Almost.Algebra
