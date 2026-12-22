/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Kronecker.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.Comparison
public import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional
import TauCeti.CategoryTheory.Functor.Indecomposable
import TauCeti.RepresentationTheory.Quiver.Representation.Indecomposable
import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Presentation

/-!
# Finite-dimensional representations of the generalized Kronecker quivers

The generalized Kronecker quiver `Quiver.Kronecker A` has a source, a target and a type `A` of
arrows from the one to the other. This file names the full subcategory of its finite-dimensional
representations over a field `k`, and in it the simple representations `S₁` and `S₂` at the source
and the target and, for finitely many arrows, the indecomposable projective representation `P₁` at
the source with its projection to `S₁`. For `n` arrows these have dimension vectors `(1, 0)`,
`(0, 1)` and `(1, n)`. `simp` evaluates the dimensions of `S₁` and `S₂`
(`TauCeti.finrank_simpleRep_obj_self`, `TauCeti.finrank_simpleRep_obj_of_ne`), and the dimension of
`P₁` at the source. The dimension of `P₁` at the target it reduces to the number of paths from the
source to the target (`TauCeti.finrank_indecProjRep_obj`), which
`Nat.card_congr Quiver.Kronecker.pathEquivArrow` turns into `Nat.card A`.

If there is an arrow, a subrepresentation of `P₁` has dimension at the source at most its dimension
at the target, as an arrow acts injectively on `P₁`. `P₁` is indecomposable in this subcategory, as
it is among all representations.

For one arrow, that is for the quiver `1 → 2`, the inclusion `S₂ → P₁` and the short exact sequence
`0 → S₂ → P₁ → S₁ → 0` are in `TauCeti.RepresentationTheory.Quiver.Kronecker.A2.Representation`.

## Main definitions

* `TauCeti.Quiver.Kronecker.FinDimRep k A`: the finite-dimensional representations over `k` of the
  generalized Kronecker quiver with arrow type `A`.
* `TauCeti.Quiver.Kronecker.simpleSrc`, `TauCeti.Quiver.Kronecker.simpleTgt`,
  `TauCeti.Quiver.Kronecker.projSrc`: the representations `S₁`, `S₂` and `P₁`.
* `TauCeti.Quiver.Kronecker.projSrcToSimpleSrc`: the projection `P₁ → S₁`.

## Main results

* `S₁` and `S₂` are simple and `P₁` is projective in `FinDimRep k A`, and the projection `P₁ → S₁`
  is an epimorphism (instances).
* `TauCeti.Quiver.Kronecker.indecomposable_projSrc`: `P₁` is indecomposable in `FinDimRep k A`.
* `TauCeti.Quiver.Kronecker.dimVector_src_le_tgt_of_mono_projSrc`: if there is an arrow, a
  subrepresentation of `P₁` has dimension at the source at most its dimension at the target.

## Implementation notes

The bodies of `simpleSrc`, `simpleTgt` and `projSrc` are not exposed. Their underlying
representations are given by `simpleSrc_obj`, `simpleTgt_obj` and `projSrc_obj`, and a morphism
between them is described after transport along these equalities, as in `projSrcToSimpleSrc_hom`.

`FinDimRep k A`, `S₁` and `S₂` are defined for a field `k : Type u` and arrows `A : Type w` in any
two universes. For `P₁` the field is in `max w x`, for an independent universe `x`, so in any
universe above `w`. This is the restriction of
`TauCeti.RepresentationTheory.Quiver.Representation.Comparison`: the vertex spaces of `P₁` are built
on paths and those of `S₁` on the field. Lean finds `x` when `A : Type`. For arrows in a higher
universe it may not be determined by the universe of the field, and has to be given: for
`k : Type 1` and `A : Type 1`, write `projSrc.{1, 0} k A`, the universes being that of the arrows
and `x`.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace TauCeti.Quiver.Kronecker

section Simple

universe u w

variable (k : Type u) [Field k] (A : Type w)

/-- The finite-dimensional representations of the generalized Kronecker quiver with arrow type `A`,
which for `[Unique A]` is the quiver `1 → 2`. -/
abbrev FinDimRep : Type (max (u + 1) w) :=
  ObjectProperty.FullSubcategory (IsFinDim.{u, 0, w, u} k (Quiver.Kronecker A))

/-- The simple representation `S₁` at the source. -/
def simpleSrc : FinDimRep k A where
  obj := simpleRep k (Quiver.Kronecker A) src
  property := isFinDim_iff.mpr (finiteDimensional_simpleRep_obj src)

/-- The simple representation `S₂` at the target. -/
def simpleTgt : FinDimRep k A where
  obj := simpleRep k (Quiver.Kronecker A) tgt
  property := isFinDim_iff.mpr (finiteDimensional_simpleRep_obj tgt)

variable {k A}

/-- The representation underlying `S₁` is the simple representation at the source. -/
@[simp]
theorem simpleSrc_obj : (simpleSrc k A).obj = simpleRep k (Quiver.Kronecker A) src := (rfl)

/-- The representation underlying `S₂` is the simple representation at the target. -/
@[simp]
theorem simpleTgt_obj : (simpleTgt k A).obj = simpleRep k (Quiver.Kronecker A) tgt := (rfl)

instance : Simple (simpleSrc k A) :=
  have : Simple ((ObjectProperty.ι _).obj (simpleSrc k A)) := by
    rw [ObjectProperty.ι_obj, simpleSrc_obj]
    infer_instance
  Functor.simple_of_simple_obj (ObjectProperty.ι _) _

instance : Simple (simpleTgt k A) :=
  have : Simple ((ObjectProperty.ι _).obj (simpleTgt k A)) := by
    rw [ObjectProperty.ι_obj, simpleTgt_obj]
    infer_instance
  Functor.simple_of_simple_obj (ObjectProperty.ι _) _

end Simple

section Projective

universe w x

variable (k : Type (max w x)) [Field k] (A : Type w) [Finite A]

/-- The indecomposable projective representation `P₁` at the source, for finitely many arrows. It is
projective in `FinDimRep k A` (an instance) and indecomposable
(`TauCeti.Quiver.Kronecker.indecomposable_projSrc`). -/
def projSrc : FinDimRep k A where
  obj := indecProjRep k (Quiver.Kronecker A) src
  property := isFinDim_iff.mpr fun v ↦ by cases v <;> infer_instance

variable {k A}

/-- The representation underlying `P₁` is the projective representation at the source. -/
@[simp]
theorem projSrc_obj : (projSrc k A).obj = indecProjRep k (Quiver.Kronecker A) src := (rfl)

/-- `P₁` is projective in `FinDimRep k A`. Among all representations this is
`TauCeti.projective_indecProjRep`. -/
instance : Projective (projSrc k A) :=
  (ObjectProperty.FullSubcategory.projective_iff_projective_obj_of_finite_paths _).2 (by
    rw [projSrc_obj]
    infer_instance)

/-- **`P₁` is indecomposable** in `FinDimRep k A`. Among all representations this is
`TauCeti.indecomposable_indecProjRep_of_isAcyclic`. -/
theorem indecomposable_projSrc : Indecomposable (projSrc k A) := by
  -- as in the forward direction of `TauCeti.FGModuleCat.indecomposable_obj_iff`, for
  -- representations in place of modules: the inclusion of the subcategory is additive and fully
  -- faithful, so it reflects indecomposability
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (ObjectProperty.ι (IsFinDim.{max w x, 0, w, max w x} k (Quiver.Kronecker A)))
  refine (ObjectProperty.ι _).indecomposable_of_indecomposable_obj_of_reflects_isZero_retract ?_
    fun _ ↦ IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _
  rw [ObjectProperty.ι_obj, projSrc_obj]
  exact indecomposable_indecProjRep_of_isAcyclic Quiver.Kronecker.isAcyclic src

/-- `P₁` is nonzero. -/
theorem not_isZero_projSrc : ¬ IsZero (projSrc k A) :=
  indecomposable_projSrc.1

/-- If there is an arrow, a subrepresentation of `P₁` has dimension at the source at most its
dimension at the target. For any quiver this is
`TauCeti.dimVector_le_dimVector_of_mono_indecProjRep`. -/
theorem dimVector_src_le_tgt_of_mono_projSrc [Nonempty A] {Y : FinDimRep k A} (i : Y ⟶ projSrc k A)
    [Mono i] : dimVector Y.obj src ≤ dimVector Y.obj tgt := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have : Mono i.hom := by simpa using (ObjectProperty.ι _).map_mono i
  have : FiniteDimensional k (Y.obj.obj ((Paths.of _).obj tgt)) := isFinDim_iff.mp Y.property _
  exact dimVector_le_dimVector_of_mono_indecProjRep (arrowPath a) (i.hom ≫ eqToHom projSrc_obj)

variable (k A) in
/-- The projection `P₁ → S₁`. -/
def projSrcToSimpleSrc : projSrc k A ⟶ simpleSrc k A where
  hom := eqToHom projSrc_obj ≫ indecProjRepToSimpleRep k src ≫ eqToHom simpleSrc_obj.symm

/-- The projection `P₁ → S₁` is `TauCeti.indecProjRepToSimpleRep` at the source, between the
representations underlying `P₁` and `S₁`. -/
@[simp]
theorem projSrcToSimpleSrc_hom :
    (projSrcToSimpleSrc k A).hom =
      eqToHom projSrc_obj ≫ indecProjRepToSimpleRep k src ≫ eqToHom simpleSrc_obj.symm := (rfl)

instance : Epi (projSrcToSimpleSrc k A) :=
  (ObjectProperty.ι _).epi_of_epi_map (by
    rw [ObjectProperty.ι_map, projSrcToSimpleSrc_hom]
    infer_instance)

end Projective

end TauCeti.Quiver.Kronecker
