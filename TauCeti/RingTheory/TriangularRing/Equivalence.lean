/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.FGModuleCat
public import TauCeti.RingTheory.TriangularRing.Module
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Modules over the triangular ring as a comma category

Let `M` be an `(E, D)`-bimodule. A triple `(X, Y, f)` of a left `D`-module `X`, a left `E`-module
`Y` and an `E`-linear map `f : M ⊗[D] X → Y` is an object of the comma category of the functor
`M ⊗[D] -` over the identity functor of `E`-modules. This file proves that this category is
equivalent to the category of left modules over the triangular ring `[[D, 0], [M, E]]`. The
equivalence sends `(X, Y, f)` to the column vectors `(x, y)`, on which
`[[d, 0], [m, e]] • (x, y) = (d • x, f (m ⊗ x) + e • y)`.

## Main definitions

* `TauCeti.TriangularRing.moduleFunctor`: the functor from triples to modules over the triangular
  ring.
* `TauCeti.TriangularRing.commaOfModule`: the triple of a module, given by its source part, its
  target part and the action of the bimodule between them.
* `TauCeti.TriangularRing.commaEquivalence`: the equivalence whose functor is `moduleFunctor`.
* `TauCeti.TriangularRing.fgCommaEquivalence`: if the bimodule is finitely generated over
  the target ring, the equivalence restricts to finitely generated modules.

## Main results

* `ModuleCat.moduleFunctorObjCommaOfModuleIso`: every module is the module of its
  triple.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge University Press (1995), §III.2, Proposition 2.2, p. 74. The statement there is for
  finitely generated modules over an Artin algebra; the one here is for all modules over arbitrary
  rings.
-/

public section

open CategoryTheory MulOpposite TauCeti.BalancedTensorProduct

universe u t v

namespace TauCeti.TriangularRing

attribute [local instance 100] BalancedTensorProduct.leftModule

variable (D : Type u) (E : Type t) (M : Type v) [Ring D] [Ring E] [AddCommGroup M] [Module E M]
  [Module Dᵐᵒᵖ M] [SMulCommClass E Dᵐᵒᵖ M]

variable {D E M} in
/-- The structure map of an object of the comma category, as a linear map. -/
abbrev _root_.CategoryTheory.Comma.bimodStructureMap
    (C : Comma (bimodLeftFunctor E D M) (𝟭 (ModuleCat.{v} E))) :
    BalancedTensorProduct ℤ D M C.left →ₗ[E] C.right := C.hom.hom

variable {D E M} in
/-- The two components of a morphism of the comma category commute with the structure maps. -/
theorem _root_.CategoryTheory.Comma.bimodStructureMap_naturality
    {C C' : Comma (bimodLeftFunctor E D M) (𝟭 (ModuleCat.{v} E))}
    (f : C ⟶ C') (m : M) (x : C.left) :
    f.right.hom (C.bimodStructureMap (tmul ℤ D m x)) =
      C'.bimodStructureMap (tmul ℤ D m (f.left.hom x)) :=
  (congr($(f.w).hom (tmul ℤ D m x))).symm.trans
    (congrArg C'.bimodStructureMap (bimodLeftFunctor_map_hom_tmul E D M f.left m x))

/-- The functor sending a triple `(X, Y, f)` with `f : M ⊗[D] X → Y` to the module
`TauCeti.TriangularRing.Triple f` of column vectors over the triangular ring, and a pair of maps to
the map acting by them on the two components. -/
-- Exposed so that its values are modules of triples, whose elements have two components.
@[expose]
def moduleFunctor :
    Comma (bimodLeftFunctor E D M) (𝟭 (ModuleCat.{v} E)) ⥤
      ModuleCat.{v} (TriangularRing D E M) where
  obj C := ModuleCat.of _ (Triple C.bimodStructureMap)
  map f := ModuleCat.ofHom <|
    Triple.map f.left.hom f.right.hom (Comma.bimodStructureMap_naturality f)
  map_id _ := ModuleCat.hom_ext Triple.map_id
  map_comp f g := ModuleCat.hom_ext <|
    Triple.map_comp _ _ (Comma.bimodStructureMap_naturality f) _ _
      (Comma.bimodStructureMap_naturality g)

variable {D E M}

section

variable {C C' : Comma (bimodLeftFunctor E D M) (𝟭 (ModuleCat.{v} E))} (f : C ⟶ C')
  (z : Triple C.bimodStructureMap)

/-- The functor applies the first map to the source component. -/
@[simp]
theorem source_moduleFunctor_map :
    (((moduleFunctor D E M).map f).hom z : Triple C'.bimodStructureMap).source =
      f.left.hom z.source := Triple.source_map ..

/-- The functor applies the second map to the target component. -/
@[simp]
theorem target_moduleFunctor_map :
    (((moduleFunctor D E M).map f).hom z : Triple C'.bimodStructureMap).target =
      f.right.hom z.target := Triple.target_map ..

end

instance : (moduleFunctor D E M).Faithful where
  map_injective {C C' f g} h := by
    have h' (z : Triple C.bimodStructureMap) :
        (((moduleFunctor D E M).map f).hom z : Triple C'.bimodStructureMap) =
          ((moduleFunctor D E M).map g).hom z := congr($(h).hom z)
    ext x
    · simpa using congr($(h' ⟨x, 0⟩).source)
    · simpa using congr($(h' ⟨0, x⟩).target)

instance : (moduleFunctor D E M).Full where
  map_surjective {C C'} φ := by
    let ψ : Triple C.bimodStructureMap →ₗ[TriangularRing D E M] Triple C'.bimodStructureMap := φ.hom
    refine ⟨{ left := ModuleCat.ofHom (ψ.tripleSourceMap)
              right := ModuleCat.ofHom (ψ.tripleTargetMap)
              w := ?_ }, ModuleCat.hom_ext (Triple.map_tripleSourceMap_tripleTargetMap ψ)⟩
    refine ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective (addHom_ext fun m x ↦ ?_))
    exact (congrArg C'.bimodStructureMap (bimodLeftFunctor_map_hom_tmul E D M _ m x)).trans
      (ψ.tripleTargetMap_apply_tmul m x).symm

variable (D E M) in
/-- The triple of a module over the triangular ring: its source part, its target part and the action
of the bimodule from the first to the second. -/
@[expose]
def commaOfModule (N : ModuleCat.{v} (TriangularRing D E M)) :
    Comma (bimodLeftFunctor E D M) (𝟭 (ModuleCat.{v} E)) where
  left := ModuleCat.of D (sourcePart D E M N)
  right := ModuleCat.of E (targetPart D E M N)
  hom := ModuleCat.ofHom (partMap D E M N)

/-- Every module over the triangular ring is the module of its triple. -/
def _root_.ModuleCat.moduleFunctorObjCommaOfModuleIso
    (N : ModuleCat.{v} (TriangularRing D E M)) :
    (moduleFunctor D E M).obj (commaOfModule D E M N) ≅ N :=
  (partEquiv D E M N).toModuleIso

/-- The comparison adds the two components. -/
@[simp]
theorem _root_.ModuleCat.moduleFunctorObjCommaOfModuleIso_hom_apply
    (N : ModuleCat.{v} (TriangularRing D E M))
    (z : Triple (partMap D E M N)) :
    N.moduleFunctorObjCommaOfModuleIso.hom.hom z = (z.source : N) + z.target :=
  partEquiv_apply z

/-- The inverse comparison splits an element into its two idempotent components. -/
@[simp]
theorem _root_.ModuleCat.moduleFunctorObjCommaOfModuleIso_inv_apply
    (N : ModuleCat.{v} (TriangularRing D E M)) (n : N) :
    N.moduleFunctorObjCommaOfModuleIso.inv.hom n = (partEquiv D E M N).symm n := (rfl)

instance : (moduleFunctor D E M).EssSurj where
  mem_essImage N := ⟨commaOfModule D E M N, ⟨N.moduleFunctorObjCommaOfModuleIso⟩⟩

instance : (moduleFunctor D E M).IsEquivalence where

variable (D E M)

/-- **Modules over a triangular ring are triples**: the category of triples `(X, Y, f)` with
`f : M ⊗[D] X → Y` is equivalent to the category of left modules over the triangular ring. -/
noncomputable def commaEquivalence :
    Comma (bimodLeftFunctor E D M) (𝟭 (ModuleCat.{v} E)) ≌ ModuleCat.{v} (TriangularRing D E M) :=
  (moduleFunctor D E M).asEquivalence

/-- The equivalence sends a triple to its module of column vectors. -/
@[simp]
theorem commaEquivalence_functor : (commaEquivalence D E M).functor = moduleFunctor D E M := (rfl)

section Finite

variable [Module.Finite E M]

/-- For a left-finite bimodule, send a triple of finitely generated modules to its module
of column vectors. -/
@[expose]
noncomputable def fgModuleFunctor :
    Comma (fgBimodLeftFunctor E D M) (𝟭 _) ⥤ FGModuleCat.{v} (TriangularRing D E M) :=
  (ModuleCat.isFG.{v} (TriangularRing D E M)).lift
    (fgCommaInclusion E D M ⋙ moduleFunctor D E M) fun C ↦ by
      have : Module.Finite D ((fgCommaInclusion E D M).obj C).left := C.left.property
      have : Module.Finite E ((fgCommaInclusion E D M).obj C).right := C.right.property
      exact (ModuleCat.isFG_iff _).mpr (inferInstanceAs (Module.Finite (TriangularRing D E M)
        (Triple ((fgCommaInclusion E D M).obj C).bimodStructureMap)))

instance : (fgModuleFunctor D E M).IsEquivalence := by
  unfold fgModuleFunctor
  refine { faithful := inferInstance, full := inferInstance, essSurj := ?_ }
  rw [ObjectProperty.essSurj_lift_iff]
  intro N hN
  have : Module.Finite (TriangularRing D E M) N := (ModuleCat.isFG_iff _).mp hN
  have hN' := Module.Finite.equiv (partEquiv D E M N).symm
  obtain ⟨_, _⟩ := (Triple.finite_iff _).mp hN'
  let N' := commaOfModule D E M N
  let C : Comma (fgBimodLeftFunctor E D M) (𝟭 _) :=
    { left := FGModuleCat.of D (sourcePart D E M N)
      right := FGModuleCat.of E (targetPart D E M N)
      hom := ObjectProperty.homMk N'.hom }
  have i : (fgCommaInclusion E D M).obj C ≅ N' := Comma.isoMk (.refl _) (.refl _) (by
    refine ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective (addHom_ext fun m x ↦ ?_))
    exact congrArg N'.hom.hom (bimodLeftFunctor_map_hom_tmul E D M _ m x))
  exact ⟨C, ⟨(moduleFunctor D E M).mapIso i ≪≫ N.moduleFunctorObjCommaOfModuleIso⟩⟩

/-- For a left-finite bimodule the equivalence restricts to finitely generated modules. -/
noncomputable def fgCommaEquivalence :
    Comma (fgBimodLeftFunctor E D M) (𝟭 _) ≌ FGModuleCat.{v} (TriangularRing D E M) :=
  (fgModuleFunctor D E M).asEquivalence

@[simp]
theorem fgCommaEquivalence_functor :
    (fgCommaEquivalence D E M).functor = fgModuleFunctor D E M := (rfl)

end Finite

end TauCeti.TriangularRing
