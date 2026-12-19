/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Kronecker.UpperTriangular.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

/-!
# Modules over upper-triangular matrices as one-arrow representations

The module category of the upper-triangular `2 × 2` matrices over a field is equivalent to the
category of representations of the one-arrow quiver. The comparison
`TauCeti.upperTriangularRepEquivalence` is a composite of two existing equivalences: restriction
of scalars along the identification `TauCeti.Quiver.Kronecker.upperTriangularAlgEquiv` of the
one-arrow path algebra with the upper-triangular matrices, followed by the equivalence between
path-algebra modules and representations supplied by `TauCeti.quiverRepFunctor`
(`TauCeti.quiverRepEquivalence` in the other direction).

Finitely generated modules correspond to pointwise finite-dimensional representations, by the
path-algebra criterion `TauCeti.isFinDim_quiverRepFunctor_obj_iff`.

## Main definitions and results

* `TauCeti.upperTriangularRepEquivalence`: the equivalence, for modules in an arbitrary universe.
* `TauCeti.upperTriangularRepEquivalence_functor` and
  `TauCeti.upperTriangularRepEquivalence_inverse`: both directions as composites of restriction of
  scalars with the path-algebra comparison. The inverse builds a module from a representation.
* `TauCeti.isFinDim_upperTriangularRepEquivalence_functor_obj_iff`: the image of a module is
  pointwise finite-dimensional exactly when the module is finitely generated.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), Proposition III.2.2.
-/

public section

namespace TauCeti

open CategoryTheory ModuleCat Quiver.Kronecker
open scoped ModuleCat.Algebra

universe u t

variable (k : Type u) [Field k]

local notation "T₂" => Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)
local notation "Q" => Quiver.Kronecker Unit

local notation "matrixEquiv" => AlgEquiv.toRingEquiv (upperTriangularAlgEquiv (A := Unit) k)

/-- The module category of upper-triangular `2 × 2` matrices is equivalent to representations
of the one-arrow quiver. The off-diagonal matrix unit acts as the arrow map. -/
noncomputable def upperTriangularRepEquivalence :
    ModuleCat.{t} T₂ ≌ QuiverRep.{u, 0, 0, t} k Q :=
  (restrictScalarsEquivalenceOfRingEquiv matrixEquiv).trans (quiverRepEquivalence k Q).symm

/-- The forward functor reads the representation of the path-algebra module obtained by
restricting scalars along the upper-triangular algebra identification. -/
theorem upperTriangularRepEquivalence_functor :
    (upperTriangularRepEquivalence.{u, t} k).functor =
      restrictScalars (RingEquiv.toRingHom matrixEquiv) ⋙ quiverRepFunctor k Q := by
  rw [upperTriangularRepEquivalence, Equivalence.trans_functor, Equivalence.symm_functor,
    restrictScalarsEquivalenceOfRingEquiv_functor, quiverRepEquivalence_inverse]

/-- The inverse functor sends a representation to its path-algebra module, with scalars
restricted along the inverse of the upper-triangular algebra identification. -/
theorem upperTriangularRepEquivalence_inverse :
    (upperTriangularRepEquivalence.{u, t} k).inverse = (quiverRepEquivalence k Q).functor ⋙
      restrictScalars (RingEquiv.symm matrixEquiv : T₂ →+* pathAlgebra k Q) := by
  rw [upperTriangularRepEquivalence, Equivalence.trans_inverse, Equivalence.symm_inverse,
    restrictScalarsEquivalenceOfRingEquiv_inverse]

/-- The comparison functor preserves addition of module homomorphisms. -/
instance : (upperTriangularRepEquivalence.{u, t} k).functor.Additive := by
  rw [upperTriangularRepEquivalence_functor]
  infer_instance

/-- The comparison functor preserves scalar multiplication by the ground field. -/
instance : (upperTriangularRepEquivalence.{u, t} k).functor.Linear k := by
  rw [upperTriangularRepEquivalence_functor, ← restrictScalarsEquivalenceOfRingEquiv_functor]
  infer_instance

/-- Finite generation of an upper-triangular module is equivalent to finite dimensionality of
both vertex spaces in the corresponding representation. -/
theorem isFinDim_upperTriangularRepEquivalence_functor_obj_iff (M : ModuleCat.{t} T₂) :
    IsFinDim k Q ((upperTriangularRepEquivalence.{u, t} k).functor.obj M) ↔ Module.Finite T₂ M := by
  let a := upperTriangularAlgEquiv (A := Unit) k
  rw [upperTriangularRepEquivalence_functor, Functor.comp_obj, isFinDim_quiverRepFunctor_obj_iff]
  exact a.toRingEquiv.toRingHom.finite_restrictScalars_iff a.surjective M

end TauCeti
