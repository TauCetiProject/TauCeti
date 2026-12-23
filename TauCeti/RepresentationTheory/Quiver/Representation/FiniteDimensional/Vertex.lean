/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Representation.Comparison
public import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional
public import TauCeti.RepresentationTheory.Quiver.Representation.Indecomposable
import TauCeti.CategoryTheory.Functor.Indecomposable
import TauCeti.Combinatorics.Quiver.Path.Power

/-!
# Vertex simples and vertex projectives as finite-dimensional representations

For a vertex `i` of a quiver `Q` and a field `k`, the vertex simple `Sᵢ` (`TauCeti.simpleRep`) has
finite-dimensional vertex spaces, and so has the vertex projective `Pᵢ` (`TauCeti.indecProjRep`) if
there are finitely many paths from `i` to each vertex. This file names them as objects of the full
subcategory of finite-dimensional representations, with the projection `Pᵢ → Sᵢ`. What holds for
them among all representations holds in this subcategory: `Sᵢ` is simple and `Pᵢ` is projective.
Moreover `Pᵢ` is indecomposable: as there are finitely many paths from `i` to `i`, the trivial path
is the only one, so the endomorphisms of `Pᵢ` are the scalars.

## Main definitions

* `TauCeti.simpleFinDimRep k Q i`, `TauCeti.indecProjFinDimRep k Q i`: the representations `Sᵢ` and
  `Pᵢ` as objects of the category of finite-dimensional representations.
* `TauCeti.indecProjFinDimRepToSimple k i`: the projection `Pᵢ → Sᵢ`.

## Main results

* `Sᵢ` is simple and `Pᵢ` is projective in this category, and the projection `Pᵢ → Sᵢ` is an
  epimorphism (instances).
* `TauCeti.indecomposable_indecProjFinDimRep`: `Pᵢ` is indecomposable in this category.
* `TauCeti.dimVector_le_dimVector_of_mono_indecProjFinDimRep`: along a path `a → b`, the dimension
  of a subrepresentation of `Pᵢ` does not decrease.

## Implementation notes

The bodies of `simpleFinDimRep` and `indecProjFinDimRep` are not exposed. Their underlying
representations are given by `simpleFinDimRep_obj` and `indecProjFinDimRep_obj`, and a morphism
between them is described after transport along these equalities, as in
`indecProjFinDimRepToSimple_hom`.

`Sᵢ` and `Pᵢ` are defined over a field in any universe. For the projection `Pᵢ → Sᵢ` the field is in
`max v w x`, for the universes `v` of the vertices and `w` of the arrows and an independent universe
`x`, as in `TauCeti.RepresentationTheory.Quiver.Representation.Comparison`, where the restriction
is explained.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace TauCeti

section Simple

universe u v w

variable (k : Type u) (Q : Type v) [Field k] [Quiver.{w} Q] (i : Q)

/-- The vertex simple `Sᵢ` as a finite-dimensional representation. -/
def simpleFinDimRep : ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, u} k Q) where
  obj := simpleRep k Q i
  property := isFinDim_iff.mpr (finiteDimensional_simpleRep_obj i)

/-- The representation underlying `simpleFinDimRep k Q i` is the vertex simple `Sᵢ`. -/
@[simp]
theorem simpleFinDimRep_obj : (simpleFinDimRep k Q i).obj = simpleRep k Q i := (rfl)

instance : Simple (simpleFinDimRep k Q i) :=
  have : Simple ((ObjectProperty.ι _).obj (simpleFinDimRep k Q i)) := by
    rw [ObjectProperty.ι_obj, simpleFinDimRep_obj]
    infer_instance
  Functor.simple_of_simple_obj (ObjectProperty.ι _) _

end Simple

section Projective

universe u v w

variable (k : Type u) (Q : Type v) [Field k] [Quiver.{w} Q] (i : Q)
  [∀ j, Finite (Quiver.Path i j)]

/-- The vertex projective `Pᵢ` as a finite-dimensional representation, for a vertex `i` with
finitely many paths to each vertex. -/
def indecProjFinDimRep :
    ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, max u v w} k Q) where
  obj := indecProjRep k Q i
  property := isFinDim_iff.mpr fun j ↦ finiteDimensional_indecProjRep_obj (Q := Q) i j

/-- The representation underlying `indecProjFinDimRep k Q i` is the vertex projective `Pᵢ`. -/
@[simp]
theorem indecProjFinDimRep_obj : (indecProjFinDimRep k Q i).obj = indecProjRep k Q i := (rfl)

/-- `Pᵢ` is projective among finite-dimensional representations. Among all representations this is
`TauCeti.projective_indecProjRep`. -/
instance : Projective (indecProjFinDimRep k Q i) :=
  (ObjectProperty.ι _).projective_of_map_projective (by
    rw [ObjectProperty.ι_obj, indecProjFinDimRep_obj]
    infer_instance)

variable {k Q i}

/-- `Pᵢ` is nonzero. -/
theorem not_isZero_indecProjFinDimRep : ¬ IsZero (indecProjFinDimRep k Q i) := fun h ↦
  not_isZero_indecProjRep i (by simpa using (ObjectProperty.ι _).map_isZero h)

/-- **`Pᵢ` is indecomposable** among finite-dimensional representations. The quiver may have
oriented cycles, but none through `i`, as there are finitely many paths from `i` to `i`. For an
acyclic quiver and all representations see `TauCeti.indecomposable_indecProjRep_of_isAcyclic`. -/
theorem indecomposable_indecProjFinDimRep : Indecomposable (indecProjFinDimRep k Q i) := by
  rw [← (ObjectProperty.ι _).indecomposable_obj_iff, ObjectProperty.ι_obj, indecProjFinDimRep_obj]
  refine indecomposable_of_finrank_end_eq_one (k := k) ?_
  rw [finrank_hom_indecProjRep_indecProjRep]
  exact Nat.card_eq_one_iff_exists.mpr ⟨.nil, Quiver.Path.eq_nil_of_finite⟩

/-- **Dimensions grow along paths in a subrepresentation of `Pᵢ`**: for a path `a → b`, a
subrepresentation of `Pᵢ` has dimension at `a` at most its dimension at `b`. This is
`TauCeti.dimVector_le_dimVector_of_mono_indecProjRep` for finite-dimensional representations. -/
theorem dimVector_le_dimVector_of_mono_indecProjFinDimRep {a b : Q} (p : Quiver.Path a b)
    {Y : ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, max u v w} k Q)}
    (f : Y ⟶ indecProjFinDimRep k Q i) [Mono f] : dimVector Y.obj a ≤ dimVector Y.obj b := by
  have : Mono f.hom := by simpa using (ObjectProperty.ι _).map_mono f
  have : FiniteDimensional k (Y.obj.obj ((Paths.of Q).obj b)) := isFinDim_iff.mp Y.property _
  exact dimVector_le_dimVector_of_mono_indecProjRep p
    (f.hom ≫ eqToHom (indecProjFinDimRep_obj k Q i))

end Projective

section Projection

-- The names and the order of the universes are those of `Representation.Comparison`.
universe v w x

variable (k : Type (max v w x)) {Q : Type v} [Field k] [Quiver.{w} Q] (i : Q)
  [∀ j, Finite (Quiver.Path i j)]

/-- The projection `Pᵢ → Sᵢ` of finite-dimensional representations. -/
def indecProjFinDimRepToSimple : indecProjFinDimRep k Q i ⟶ simpleFinDimRep k Q i where
  hom := eqToHom (indecProjFinDimRep_obj k Q i) ≫ indecProjRepToSimpleRep k i ≫
    eqToHom (simpleFinDimRep_obj k Q i).symm

/-- The projection `Pᵢ → Sᵢ` is `TauCeti.indecProjRepToSimpleRep`, between the representations
underlying `Pᵢ` and `Sᵢ`. -/
@[simp]
theorem indecProjFinDimRepToSimple_hom :
    (indecProjFinDimRepToSimple k i).hom =
      eqToHom (indecProjFinDimRep_obj k Q i) ≫ indecProjRepToSimpleRep k i ≫
        eqToHom (simpleFinDimRep_obj k Q i).symm := (rfl)

instance : Epi (indecProjFinDimRepToSimple k i) :=
  (ObjectProperty.ι _).epi_of_epi_map (by
    rw [ObjectProperty.ι_map, indecProjFinDimRepToSimple_hom]
    infer_instance)

end Projection

end TauCeti
