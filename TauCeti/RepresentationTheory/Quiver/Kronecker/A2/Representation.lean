/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Kronecker.AlmostSplit
import TauCeti.CategoryTheory.Functor.Indecomposable
import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Presentation

/-!
# Finite-dimensional representations of `1 → 2`

The quiver `1 → 2` is the generalized Kronecker quiver with one arrow, `Quiver.Kronecker A` for a
type `A` with one element, such as `Unit`. This file names the full subcategory of its
finite-dimensional representations over a field `k`, and in it the simple representations `S₁` and
`S₂` at the source and the target and the indecomposable projective representation `P₁` at the
source, of dimension vectors `(1, 0)`, `(0, 1)` and `(1, 1)`. `simp` evaluates their dimension at
each vertex, by `TauCeti.finrank_simpleRep_obj_self`, `TauCeti.finrank_simpleRep_obj_of_ne` and
`TauCeti.finrank_indecProjRep_obj`. The short exact sequence `0 → S₂ → P₁ → S₁ → 0` of
`TauCeti.kroneckerARSequence` restricts to this subcategory. A subrepresentation of `P₁` has
dimension at the source at most its dimension at the target, as the arrow of `P₁` is injective. `P₁`
is indecomposable in this subcategory, as it is among all representations.

`A` is any type for the subcategory and the simple representations, and any finite type for `P₁` and
its projection to `S₁`; for `n` arrows `P₁` has dimension vector `(1, n)`. The bound on the
subrepresentations of `P₁` asks for at least one arrow. The inclusion `S₂ → P₁` and the sequence
take `[Unique A]`.

## Main definitions

* `TauCeti.Quiver.Kronecker.FinDimRep k A`: the finite-dimensional representations over `k` of the
  generalized Kronecker quiver with arrow type `A`, which for `[Unique A]` is `1 → 2`.
* `TauCeti.Quiver.Kronecker.simpleSrc`, `TauCeti.Quiver.Kronecker.simpleTgt`,
  `TauCeti.Quiver.Kronecker.projSrc`: the representations `S₁`, `S₂` and `P₁`.
* `TauCeti.Quiver.Kronecker.simpleTgtToProjSrc`, `TauCeti.Quiver.Kronecker.projSrcToSimpleSrc`:
  the inclusion `S₂ → P₁` and the projection `P₁ → S₁`.
* `TauCeti.Quiver.Kronecker.a2Sequence`: the short complex `0 → S₂ → P₁ → S₁ → 0`.

## Main results

* `TauCeti.Quiver.Kronecker.shortExact_a2Sequence`: the sequence `0 → S₂ → P₁ → S₁ → 0` is short
  exact.
* `S₁` and `S₂` are simple and `P₁` is projective in `FinDimRep k A`, the inclusion `S₂ → P₁` is a
  monomorphism and the projection `P₁ → S₁` an epimorphism (instances).
* `TauCeti.Quiver.Kronecker.dimVector_src_le_tgt_of_mono_projSrc`: if there is an arrow, a
  subrepresentation of `P₁` has dimension at the source at most its dimension at the target.
* `TauCeti.Quiver.Kronecker.indecomposable_projSrc`: `P₁` is indecomposable in `FinDimRep k A`.

## Implementation notes

`simpleSrc`, `simpleTgt`, `projSrc` and `a2Sequence` carry `@[expose]`, as
`TauCeti.kroneckerARSequence` does: the *statements* of `simpleTgtToProjSrc_hom`,
`projSrcToSimpleSrc_hom`, `a2Sequence_f` and `a2Sequence_g` compare morphisms whose hom-types agree
only once these bodies reduce. For the same reason `a2Sequence_f` and `a2Sequence_g` are not
`@[simp]`: rewriting a map of `a2Sequence k A` keeps its objects `(a2Sequence k A).X₁`, …, and
`simp` cannot close what is left, not even `(a2Sequence k A).f ≫ (a2Sequence k A).g = 0`.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace TauCeti.Quiver.Kronecker

universe u

variable (k : Type u) [Field k] (A : Type)

/-- The finite-dimensional representations of the generalized Kronecker quiver with arrow type `A`,
which for `[Unique A]` is the quiver `1 → 2`. -/
abbrev FinDimRep : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} k (Quiver.Kronecker A))

/-- The simple representation `S₁` at the source. -/
@[expose] def simpleSrc : FinDimRep k A where
  obj := simpleRep k (Quiver.Kronecker A) src
  property := isFinDim_iff.mpr (finiteDimensional_simpleRep_obj src)

/-- The simple representation `S₂` at the target. -/
@[expose] def simpleTgt : FinDimRep k A where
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

section Projective

variable (k A) [Finite A]

/-- The indecomposable projective representation `P₁` at the source, for finitely many arrows. It is
projective in `FinDimRep k A` (an instance) and indecomposable
(`TauCeti.Quiver.Kronecker.indecomposable_projSrc`). -/
@[expose] def projSrc : FinDimRep k A where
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
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (ObjectProperty.ι (IsFinDim.{u, 0, 0, u} k (Quiver.Kronecker A)))
  refine (ObjectProperty.ι _).indecomposable_of_indecomposable_obj_of_reflects_isZero_retract ?_
    fun _ ↦ IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _
  rw [ObjectProperty.ι_obj, projSrc_obj]
  exact indecomposable_indecProjRep_of_isAcyclic Quiver.Kronecker.isAcyclic src

/-- `P₁` is nonzero. -/
theorem not_isZero_projSrc : ¬ IsZero (projSrc k A) :=
  indecomposable_projSrc.1

/-- If there is an arrow, a subrepresentation of `P₁` has dimension at the source at most its
dimension at the target. -/
theorem dimVector_src_le_tgt_of_mono_projSrc [Nonempty A] {Y : FinDimRep k A} (i : Y ⟶ projSrc k A)
    [Mono i] : dimVector Y.obj src ≤ dimVector Y.obj tgt := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have : Mono i.hom := by simpa using (ObjectProperty.ι _).map_mono i
  have : Mono ((projSrc k A).obj.map (arrowPath a)) :=
    (ModuleCat.mono_iff_injective _).2 (by
      rw [projSrc_obj]
      exact indecProjRep_map_arrowPath_injective a)
  -- the arrow `a` of `Y` followed by `i` at the target is `i` at the source followed by the arrow
  -- `a` of `P₁`, a monomorphism, so the arrow `a` of `Y` is one too
  have hY := (ModuleCat.mono_iff_injective _).1
    (mono_of_mono_fac (i.hom.naturality (arrowPath a)))
  have : FiniteDimensional k (Y.obj.obj ((Paths.of _).obj tgt)) := isFinDim_iff.mp Y.property _
  rw [dimVector_apply, dimVector_apply]
  exact LinearMap.finrank_le_finrank_of_injective hY

variable (k A) in
-- `TauCeti.indecProjRepToSimpleRep` is this map for a field `k : Type`; here `k` is in any universe
/-- The projection `P₁ → S₁`. It sends the basis vector of the trivial path to the generator of the
line `(S₁)₁`. -/
def projSrcToSimpleSrc : projSrc k A ⟶ simpleSrc k A where
  hom := indecProjRepHom src (simpleRep k (Quiver.Kronecker A) src) (simpleRepGenerator k src)

/-- The projection `P₁ → S₁` is the map that the universal property of `P₁` attaches to the
generator of the line `(S₁)₁`. -/
@[simp]
theorem projSrcToSimpleSrc_hom :
    (projSrcToSimpleSrc k A).hom =
      indecProjRepHom src (simpleRep k (Quiver.Kronecker A) src) (simpleRepGenerator k src) := (rfl)

instance : Epi (projSrcToSimpleSrc k A) :=
  epi_of_ne_zero_to_simple fun h ↦ simpleRepGenerator_ne_zero k (src : Quiver.Kronecker A) <| by
    have h : indecProjRepHom src (simpleRep k (Quiver.Kronecker A) src)
        (simpleRepGenerator k src) = 0 :=
      -- the underlying map of `0` is `0` by `rfl` (`ObjectProperty.zero_hom`)
      projSrcToSimpleSrc_hom.symm.trans (congrArg (·.hom) h)
    rwa [← indecProjRepHomEquiv_symm_apply, LinearEquiv.map_eq_zero_iff] at h

end Projective

variable [Unique A]

variable (k A) in
/-- The inclusion `S₂ → P₁`. -/
def simpleTgtToProjSrc : simpleTgt k A ⟶ projSrc k A where
  hom := kroneckerSimpleTgtToIndecProjRep k A

/-- The inclusion `S₂ → P₁` is `TauCeti.kroneckerSimpleTgtToIndecProjRep`. -/
@[simp]
theorem simpleTgtToProjSrc_hom :
    (simpleTgtToProjSrc k A).hom = kroneckerSimpleTgtToIndecProjRep k A := (rfl)

/-- The inclusion `S₂ → P₁` followed by the projection `P₁ → S₁` is zero. -/
@[reassoc (attr := simp)]
theorem simpleTgtToProjSrc_comp_projSrcToSimpleSrc :
    simpleTgtToProjSrc k A ≫ projSrcToSimpleSrc k A = 0 := by
  ext1
  rw [ObjectProperty.FullSubcategory.comp_hom, simpleTgtToProjSrc_hom, projSrcToSimpleSrc_hom,
    ObjectProperty.zero_hom, ← kroneckerARSequence_f, ← kroneckerARSequence_g]
  exact (kroneckerARSequence k A).zero

variable (k A) in
/-- The short complex `0 → S₂ → P₁ → S₁ → 0`, by the inclusion `S₂ → P₁` and the projection
`P₁ → S₁`. -/
@[expose] def a2Sequence : ShortComplex (FinDimRep k A) where
  X₁ := simpleTgt k A
  X₂ := projSrc k A
  X₃ := simpleSrc k A
  f := simpleTgtToProjSrc k A
  g := projSrcToSimpleSrc k A
  zero := simpleTgtToProjSrc_comp_projSrcToSimpleSrc

/-- The first object of `0 → S₂ → P₁ → S₁ → 0` is `S₂`. -/
@[simp]
theorem a2Sequence_X₁ : (a2Sequence k A).X₁ = simpleTgt k A := (rfl)

/-- The middle object of `0 → S₂ → P₁ → S₁ → 0` is `P₁`. -/
@[simp]
theorem a2Sequence_X₂ : (a2Sequence k A).X₂ = projSrc k A := (rfl)

/-- The last object of `0 → S₂ → P₁ → S₁ → 0` is `S₁`. -/
@[simp]
theorem a2Sequence_X₃ : (a2Sequence k A).X₃ = simpleSrc k A := (rfl)

/-- The first map of `0 → S₂ → P₁ → S₁ → 0` is the inclusion `S₂ → P₁`. -/
theorem a2Sequence_f : (a2Sequence k A).f = simpleTgtToProjSrc k A := (rfl)

/-- The second map of `0 → S₂ → P₁ → S₁ → 0` is the projection `P₁ → S₁`. -/
theorem a2Sequence_g : (a2Sequence k A).g = projSrcToSimpleSrc k A := (rfl)

variable (k A) in
/-- The sequence `0 → S₂ → P₁ → S₁ → 0` is short exact. -/
theorem shortExact_a2Sequence : (a2Sequence k A).ShortExact :=
  -- `(a2Sequence k A).map ι` and `kroneckerARSequence k A` have the same objects and maps:
  -- `ObjectProperty.ι_map` and the field `hom` of `simpleTgtToProjSrc` and `projSrcToSimpleSrc`
  -- are `rfl`
  (ShortExact.shortExact_map_iff (ObjectProperty.ι _)).1 (shortExact_kroneckerARSequence k A)

instance : Mono (simpleTgtToProjSrc k A) :=
  -- `(a2Sequence k A).f` is `simpleTgtToProjSrc k A` (`a2Sequence_f`)
  (shortExact_a2Sequence k A).mono_f

end TauCeti.Quiver.Kronecker
