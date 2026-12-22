/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Kronecker.AlmostSplit
public import TauCeti.RepresentationTheory.Quiver.Kronecker.FiniteDimensional

/-!
# The short exact sequence of finite-dimensional representations of `1 → 2`

The quiver `1 → 2` is the generalized Kronecker quiver with one arrow, `Quiver.Kronecker A` for a
type `A` with one element, such as `Unit`. In the category `TauCeti.Quiver.Kronecker.FinDimRep k A`
of its finite-dimensional representations over a field `k`, this file gives the inclusion `S₂ → P₁`
of the simple representation at the target into the projective representation at the source, and the
short exact sequence `0 → S₂ → P₁ → S₁ → 0`, the restriction of `TauCeti.kroneckerARSequence` to
this subcategory. The representations `S₁`, `S₂`, `P₁` and the projection `P₁ → S₁`, which exist
for more arrows, are in `TauCeti.RepresentationTheory.Quiver.Kronecker.FiniteDimensional`.

## Main definitions

* `TauCeti.Quiver.Kronecker.simpleTgtToProjSrc`: the inclusion `S₂ → P₁`, a monomorphism
  (instance).
* `TauCeti.Quiver.Kronecker.a2Sequence`: the short complex `0 → S₂ → P₁ → S₁ → 0`.

## Main results

* `TauCeti.Quiver.Kronecker.shortExact_a2Sequence`: the sequence `0 → S₂ → P₁ → S₁ → 0` is short
  exact.

## Implementation notes

`a2Sequence` carries `@[expose]`, as `TauCeti.kroneckerARSequence` does: the *statements* of
`a2Sequence_f` and `a2Sequence_g` compare morphisms whose hom-types agree only once its body
reduces. For the same reason `a2Sequence_f` and `a2Sequence_g` are not `@[simp]`: rewriting a map of
`a2Sequence k A` keeps its objects `(a2Sequence k A).X₁`, …, and `simp` cannot close what is left,
not even `(a2Sequence k A).f ≫ (a2Sequence k A).g = 0`.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.Quiver.Kronecker

universe u

variable {k : Type u} [Field k] {A : Type} [Unique A]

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
  -- the representations underlying `simpleTgt k A`, `projSrc k A` and `simpleSrc k A` are the three
  -- objects of `kroneckerARSequence k A` by `rfl`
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
theorem shortExact_a2Sequence : (a2Sequence k A).ShortExact := by
  rw [← ShortExact.shortExact_map_iff (ObjectProperty.ι _)]
  -- the inclusion into all representations takes the sequence to `kroneckerARSequence k A`: their
  -- objects agree by `rfl`, and their maps by the field rules of the two maps of `a2Sequence k A`
  have e : kroneckerARSequence k A ≅ (a2Sequence k A).map (ObjectProperty.ι _) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans (simpleTgtToProjSrc_hom.trans (Category.comp_id _).symm))
      ((Category.id_comp _).trans (projSrcToSimpleSrc_hom.trans (Category.comp_id _).symm))
  exact ShortComplex.shortExact_of_iso e (shortExact_kroneckerARSequence k A)

instance : Mono (a2Sequence k A).f :=
  (shortExact_a2Sequence k A).mono_f

instance : Mono (simpleTgtToProjSrc k A) :=
  -- `(a2Sequence k A).f` is `simpleTgtToProjSrc k A` (`a2Sequence_f`)
  inferInstanceAs (Mono (a2Sequence k A).f)

end TauCeti.Quiver.Kronecker
