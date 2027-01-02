/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.RepresentationTheory.Quiver.Representation.AsModule
public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.LinearAlgebra.DirectSum.Finite
import TauCeti.Algebra.Category.FGModuleCat.Exact
-- Non-public: monomorphisms and epimorphisms of functors into an abelian category are
-- monomorphisms and epimorphisms at every object.
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
-- Non-public: a faithful functor preserving zero morphisms preserves and reflects zero objects.
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Finite-dimensional quiver representations

A representation of a quiver is **pointwise finite-dimensional** when the vector space it puts at
every vertex is finite-dimensional. This file shows that this property, `TauCeti.IsFinDim`,
is a Serre class, equips its full subcategory with an abelian structure and an exact inclusion,
proves essential smallness for a finite vertex set, and shows that a path algebra module
finite-dimensional over the base field gives such a representation.

## Main definitions

* `TauCeti.IsFinDim`: a representation is finite-dimensional at every vertex.

## Main results

* `IsFinDim k Q` is a `CategoryTheory.ObjectProperty.IsSerreClass`: in a short exact sequence,
  the middle term is pointwise finite-dimensional if and only if both ends are, by
  `CategoryTheory.ObjectProperty.prop_iff_of_shortExact`. This requires no finiteness of `Q`.
* Closure under finite products follows from zero and extension closure by
  `CategoryTheory.ObjectProperty.isClosedUnderFiniteProducts_of_isClosedUnderExtensions`.
* The full subcategory of `IsFinDim` representations is abelian, by Mathlib's abelian
  full-subcategory construction. Its inclusion preserves finite limits and colimits, by the general
  instances `CategoryTheory.ObjectProperty.preservesFiniteLimits_ι` and
  `CategoryTheory.ObjectProperty.preservesFiniteColimits_ι`, so kernels, cokernels and short exact
  sequences have their ambient pointwise meaning.
* `TauCeti.IsFinDim.exactStructure_conflation_iff`: conflations in the induced exact structure
  are precisely the short exact sequences in the ambient category.
* `TauCeti.IsFinDim.isZero_iff_dimVector_eq_zero`: a pointwise finite-dimensional representation
  is a zero object of the full subcategory exactly when its dimension vector vanishes.
* The full subcategory of `IsFinDim` representations is essentially small for finite `Q`.
* `TauCeti.module_finite_asModule_of_isFinDim`: a pointwise finite-dimensional representation
  gives a finite module over the path algebra when the vertex set is finite.
* `TauCeti.module_finite_quiverRepEquivalenceFunctorObj_of_isFinDim`: the module it is carried to
  by `TauCeti.quiverRepEquivalence` is finite-dimensional over the base field.
* `TauCeti.isFinDim_quiverRepFunctor_obj`: finite-dimensionality passes from a module to its
  associated representation.
* `TauCeti.isFinDim_quiverRepFunctor_obj_iff`: when the path algebra is finite-dimensional, the
  associated representation is pointwise finite-dimensional exactly when the module is finitely
  generated.

## Implementation notes

`IsFinDim` is stated vertex by vertex rather than as a single finiteness of the total space: the
category of representations is a functor category, with no ambient module to be finite over, and
over an infinite vertex set the two conditions genuinely differ. Over a finite quiver they agree,
and that is the setting the theory is meant for.

-/

public section

namespace TauCeti

open CategoryTheory
open scoped ModuleCat

universe u v w t

/-- **Pointwise finite-dimensionality** of a quiver representation: the vector space at every
vertex is finite-dimensional. Over a finite quiver this is total finite-dimensionality, and it is
the finiteness condition under which the indecomposables can be counted; the functor category
itself contains infinite-dimensional objects. -/
def IsFinDim (k : Type u) (Q : Type v) [Field k] [Quiver.{w} Q] :
    ObjectProperty (QuiverRep.{u, v, w, t} k Q) :=
  fun M ↦ ∀ v : Paths Q, FiniteDimensional k (M.obj v)

variable {k : Type u} {Q : Type v} [Field k] [Quiver.{w} Q]

/-- **The elimination and introduction rule for `TauCeti.IsFinDim`**: it is finite-dimensionality
at every vertex. -/
@[simp]
theorem isFinDim_iff {M : QuiverRep.{u, v, w, t} k Q} :
    IsFinDim k Q M ↔ ∀ v : Paths Q, FiniteDimensional k (M.obj v) :=
  Iff.rfl

section ExactStructure

variable (k Q)

open CategoryTheory.Limits
open scoped ZeroObject

/-- Pointwise finite-dimensional representations form a Serre class. Evaluation at each vertex
is exact, and over a field `FiniteDimensional` is precisely `ModuleCat.isFG k`. -/
instance : (IsFinDim.{u, v, w, t} k Q).IsSerreClass where
  exists_zero := ⟨0, isZero_zero _, fun i ↦
    (ModuleCat.isFG k).prop_of_isZero (Functor.zero_obj i)⟩
  prop_of_mono f _ h i := (ModuleCat.isFG k).prop_of_mono (f.app i) (h i)
  prop_of_epi f _ h i := (ModuleCat.isFG k).prop_of_epi (f.app i) (h i)
  prop_X₂_of_shortExact hS h₁ h₃ i :=
    (ModuleCat.isFG k).prop_X₂_of_shortExact
      (hS.map_of_exact ((evaluation (Paths Q) (ModuleCat k)).obj i)) (h₁ i) (h₃ i)

/-- The exact structure on pointwise finite-dimensional quiver representations. -/
noncomputable def IsFinDim.exactStructure :
    ExactStructure (IsFinDim.{u, v, w, t} k Q).FullSubcategory :=
  (ExactStructure.abelian _).fullSubcategory (IsFinDim.{u, v, w, t} k Q)
    ((ExactStructure.isExtensionClosed_abelian_iff _).mpr inferInstance)

/-- Conflations of pointwise finite-dimensional quiver representations are exactly their short exact
sequences in the ambient functor category. -/
@[simp]
theorem IsFinDim.exactStructure_conflation_iff
    (S : ShortComplex (IsFinDim.{u, v, w, t} k Q).FullSubcategory) :
    (IsFinDim.exactStructure k Q).Conflation S ↔
      (S.map (IsFinDim k Q).ι).ShortExact := by
  rw [IsFinDim.exactStructure, ExactStructure.fullSubcategory_conflation_iff,
    ExactStructure.abelian_conflation]

variable {k Q} in
/-- A pointwise finite-dimensional representation is a zero object of the full subcategory exactly
when its dimension vector vanishes. -/
theorem IsFinDim.isZero_iff_dimVector_eq_zero
    {M : ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, t} k Q)} :
    IsZero M ↔ dimVector M.obj = 0 := by
  rw [← (ObjectProperty.ι _).isZero_obj_iff, ObjectProperty.ι_obj]
  exact ⟨dimVector_eq_zero_of_isZero,
    isZero_of_dimVector_eq_zero fun _ ↦ isFinDim_iff.mp M.property _⟩

end ExactStructure

variable (k Q) [Finite Q]

/-- Over a finite quiver, the module carried by a representation with finite-dimensional vertex
spaces is finite-dimensional, being the direct sum of those spaces. This is the quiver counterpart
of Mathlib's instance `Module.Finite k ρ.asModule` for `Representation.asModule`. -/
instance [DecidableEq Q] (M : QuiverRep.{u, v, w, t} k Q)
    [∀ i, Module.Finite k (QuiverRep.vertexSpace k Q M i)] :
    Module.Finite k (QuiverRep.asModule k Q M) :=
  .equiv (QuiverRep.asModuleEquiv k Q M).symm

/-- A pointwise finite-dimensional representation of a finite quiver gives a finite module over
the path algebra under `QuiverRep.asModule`. -/
theorem module_finite_asModule_of_isFinDim [DecidableEq Q]
    (M : QuiverRep.{u, v, w, t} k Q) (hM : IsFinDim k Q M) :
    Module.Finite (pathAlgebra k Q) (QuiverRep.asModule k Q M) := by
  have (i : Q) : Module.Finite k (QuiverRep.vertexSpace k Q M i) := hM ((Paths.of Q).obj i)
  exact Module.Finite.of_restrictScalars_finite k _ _

/-- **A pointwise finite-dimensional representation of a finite quiver is carried to a
finite-dimensional module** by `TauCeti.quiverRepEquivalence`.  That module is the direct sum of
the vertex spaces, so finite-dimensionality at every vertex is finite-dimensionality of the module.
Finite-dimensionality over `k` is what makes the module Artinian and Noetherian over `kQ`, by
`isArtinian_of_tower` and `isNoetherian_of_tower`, and so is the route by which a theorem about
modules of finite length reaches a finite-dimensional representation. -/
theorem module_finite_quiverRepEquivalenceFunctorObj_of_isFinDim
    (M : QuiverRep.{u, v, w, t} k Q) (hM : IsFinDim k Q M) :
    Module.Finite k ((quiverRepEquivalence.{u, v, w, t} k Q).functor.obj M) := by
  classical
  rw [isFinDim_iff] at hM
  have (i : Q) : Module.Finite k (QuiverRep.vertexSpace k Q M i) := hM ((Paths.of Q).obj i)
  let hshrink : Module.Finite k (QuiverRep.asModuleShrink k Q M : Type t) :=
    Module.Finite.equiv ((QuiverRep.asModuleShrinkEquiv k Q M).restrictScalars k).symm
  exact Module.Finite.equiv
    ((quiverRepEquivalenceFunctorObjShrinkIso k Q M).toLinearEquiv.restrictScalars k).symm

/-- The path-algebra module of a pointwise finite-dimensional representation is finitely
generated over the path algebra, being finite-dimensional over the ground field. -/
theorem module_finite_pathAlgebra_quiverRepEquivalenceFunctorObj_of_isFinDim
    (M : QuiverRep.{u, v, w, t} k Q) (hM : IsFinDim k Q M) :
    Module.Finite (pathAlgebra k Q) ((quiverRepEquivalence.{u, v, w, t} k Q).functor.obj M) :=
  have := module_finite_quiverRepEquivalenceFunctorObj_of_isFinDim k Q M hM
  Module.Finite.of_restrictScalars_finite k (pathAlgebra k Q) _

/-- Pointwise finite-dimensional representations of a finite quiver form an essentially small
category, via their finitely generated modules over the path algebra. -/
instance : EssentiallySmall.{max (max u v) w}
    (ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, t} k Q)) := by
  classical
  apply essentiallySmall_of_fully_faithful
    ((ModuleCat.isFG (pathAlgebra k Q)).lift
      ((ObjectProperty.ι (IsFinDim k Q)) ⋙ (quiverRepEquivalence k Q).functor) (fun M => by
        let hmodule : Module.Finite (pathAlgebra k Q) (QuiverRep.asModule k Q M.obj) :=
          module_finite_asModule_of_isFinDim k Q M.obj M.property
        let hshrink : Module.Finite (pathAlgebra k Q)
            (QuiverRep.asModuleShrink k Q M.obj) :=
          Module.Finite.equiv (QuiverRep.asModuleShrinkEquiv k Q M.obj).symm
        exact Module.Finite.equiv
          ((quiverRepEquivalenceFunctorObjShrinkIso k Q M.obj).toLinearEquiv.symm)))

/-- A path algebra module finite-dimensional over the base field gives a representation with
finite-dimensional vertex spaces. -/
theorem isFinDim_quiverRepFunctor_obj (M : ModuleCat (pathAlgebra k Q))
    (hM : FiniteDimensional k M) :
    IsFinDim k Q ((quiverRepFunctor k Q).obj M) := by
  have := hM
  rw [isFinDim_iff]
  intro v
  -- The objects of `Paths Q` are the vertices of `Q`.
  change Q at v
  rw [quiverRepFunctor_obj, quiverRepOfModule_obj]
  infer_instance

/-- When the path algebra of a finite quiver is finite-dimensional, the representation of a
path-algebra module has finite-dimensional vertex spaces exactly when the module is finitely
generated. -/
theorem isFinDim_quiverRepFunctor_obj_iff [Module.Finite k (pathAlgebra k Q)]
    (N : ModuleCat.{t} (pathAlgebra k Q)) :
    IsFinDim k Q ((quiverRepFunctor k Q).obj N) ↔ Module.Finite (pathAlgebra k Q) N := by
  constructor
  · intro h
    have : Module.Finite (pathAlgebra k Q)
        (((quiverRepEquivalence k Q).inverse ⋙ (quiverRepEquivalence k Q).functor).obj N) :=
      module_finite_pathAlgebra_quiverRepEquivalenceFunctorObj_of_isFinDim k Q _
        (by rwa [quiverRepEquivalence_inverse])
    exact Module.Finite.equiv ((quiverRepEquivalence k Q).counitIso.app N).toLinearEquiv
  · intro h
    exact isFinDim_quiverRepFunctor_obj k Q N (Module.Finite.trans (pathAlgebra k Q) N)

end TauCeti
