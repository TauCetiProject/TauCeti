/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.BimodAdjunction
public import TauCeti.RingTheory.TriangularRing.Module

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

## Main results

* `TauCeti.TriangularRing.moduleFunctorObjCommaOfModuleIso`: every module is the module of its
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
abbrev structureMap (C : Comma (bimodLeftFunctor E D M) (𝟭 (ModuleCat.{v} E))) :
    BalancedTensorProduct ℤ D M C.left →ₗ[E] C.right := C.hom.hom

variable {D E M} in
/-- The two components of a morphism of the comma category commute with the structure maps. -/
theorem structureMap_naturality {C C' : Comma (bimodLeftFunctor E D M) (𝟭 (ModuleCat.{v} E))}
    (f : C ⟶ C') (m : M) (x : C.left) :
    f.right.hom (structureMap C (tmul ℤ D m x)) = structureMap C' (tmul ℤ D m (f.left.hom x)) :=
  (congr($(f.w).hom (tmul ℤ D m x))).symm.trans
    (congrArg (structureMap C') (bimodLeftFunctor_map_hom_tmul E D M f.left m x))

/-- The functor sending a triple `(X, Y, f)` with `f : M ⊗[D] X → Y` to the module
`TauCeti.TriangularRing.Triple f` of column vectors over the triangular ring, and a pair of maps to
the map acting by them on the two components. -/
-- Exposed so that its values are modules of triples, whose elements have two components.
@[expose]
def moduleFunctor :
    Comma (bimodLeftFunctor E D M) (𝟭 (ModuleCat.{v} E)) ⥤
      ModuleCat.{v} (TriangularRing D E M) where
  obj C := ModuleCat.of _ (Triple (structureMap C))
  map f := ModuleCat.ofHom <| Triple.map f.left.hom f.right.hom (structureMap_naturality f)
  map_id _ := ModuleCat.hom_ext Triple.map_id
  map_comp f g := ModuleCat.hom_ext <|
    Triple.map_comp _ _ (structureMap_naturality f) _ _ (structureMap_naturality g)

variable {D E M}

section

variable {C C' : Comma (bimodLeftFunctor E D M) (𝟭 (ModuleCat.{v} E))} (f : C ⟶ C')
  (z : Triple (structureMap C))

/-- The functor applies the first map to the source component. -/
@[simp]
theorem source_moduleFunctor_map :
    (((moduleFunctor D E M).map f).hom z : Triple (structureMap C')).source =
      f.left.hom z.source := Triple.source_map ..

/-- The functor applies the second map to the target component. -/
@[simp]
theorem target_moduleFunctor_map :
    (((moduleFunctor D E M).map f).hom z : Triple (structureMap C')).target =
      f.right.hom z.target := Triple.target_map ..

end

instance : (moduleFunctor D E M).Faithful where
  map_injective {C C' f g} h := by
    have h' (z : Triple (structureMap C)) :
        (((moduleFunctor D E M).map f).hom z : Triple (structureMap C')) =
          ((moduleFunctor D E M).map g).hom z := congr($(h).hom z)
    ext x
    · simpa using congr($(h' ⟨x, 0⟩).source)
    · simpa using congr($(h' ⟨0, x⟩).target)

instance : (moduleFunctor D E M).Full where
  map_surjective {C C'} φ := by
    let ψ : Triple (structureMap C) →ₗ[TriangularRing D E M] Triple (structureMap C') := φ.hom
    refine ⟨{ left := ModuleCat.ofHom (Triple.sourceMap ψ)
              right := ModuleCat.ofHom (Triple.targetMap ψ)
              w := ?_ }, ModuleCat.hom_ext (Triple.map_sourceMap_targetMap ψ)⟩
    refine ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective (addHom_ext fun m x ↦ ?_))
    exact (congrArg (structureMap C') (bimodLeftFunctor_map_hom_tmul E D M _ m x)).trans
      (Triple.targetMap_apply_tmul ψ m x).symm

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
def moduleFunctorObjCommaOfModuleIso (N : ModuleCat.{v} (TriangularRing D E M)) :
    (moduleFunctor D E M).obj (commaOfModule D E M N) ≅ N :=
  (partEquiv D E M N).toModuleIso

/-- The comparison adds the two components. -/
@[simp]
theorem moduleFunctorObjCommaOfModuleIso_hom_apply (N : ModuleCat.{v} (TriangularRing D E M))
    (z : Triple (partMap D E M N)) :
    (moduleFunctorObjCommaOfModuleIso N).hom.hom z = (z.source : N) + z.target :=
  partEquiv_apply z

instance : (moduleFunctor D E M).EssSurj where
  mem_essImage N := ⟨commaOfModule D E M N, ⟨moduleFunctorObjCommaOfModuleIso N⟩⟩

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

end TauCeti.TriangularRing
