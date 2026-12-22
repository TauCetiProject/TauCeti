/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Kronecker.A2.Sequence
public import TauCeti.RepresentationTheory.Quiver.Kronecker.FiniteDimensional

/-!
# The short exact sequence of finite-dimensional representations of `1 → 2`

The quiver `1 → 2` is the generalized Kronecker quiver with one arrow, `Quiver.Kronecker A` for a
type `A : Type` with `[Unique A]`, such as `Unit`. In the category
`TauCeti.Quiver.Kronecker.FinDimRep k A` of its finite-dimensional representations over a field `k`,
this file gives the inclusion `S₂ → P₁` of the simple representation at the target into the
projective representation at the source, and the short exact sequence `0 → S₂ → P₁ → S₁ → 0`, the
restriction of `TauCeti.kroneckerARSequence` to this subcategory.

The representations `S₁`, `S₂`, `P₁` and the projection `P₁ → S₁` are in
`TauCeti.RepresentationTheory.Quiver.Kronecker.FiniteDimensional`, where `S₁` and `S₂` are defined
for any type of arrows in any universe, and `P₁` and its projection for `[Finite A]`.

## Main definitions

* `TauCeti.Quiver.Kronecker.simpleTgtToProjSrc`: the inclusion `S₂ → P₁`, a monomorphism
  (instance).

## Main results

* `TauCeti.Quiver.Kronecker.shortExact_simpleTgtToProjSrc_projSrcToSimpleSrc`: the sequence
  `0 → S₂ → P₁ → S₁ → 0` is short exact.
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
  hom := eqToHom simpleTgt_obj ≫ kroneckerSimpleTgtToIndecProjRep k A ≫ eqToHom projSrc_obj.symm

/-- The inclusion `S₂ → P₁` is `TauCeti.kroneckerSimpleTgtToIndecProjRep`, between the
representations underlying `S₂` and `P₁`. -/
@[simp]
theorem simpleTgtToProjSrc_hom :
    (simpleTgtToProjSrc k A).hom =
      eqToHom simpleTgt_obj ≫ kroneckerSimpleTgtToIndecProjRep k A ≫ eqToHom projSrc_obj.symm :=
  (rfl)

/-- The inclusion `S₂ → P₁` followed by the projection `P₁ → S₁` is zero. -/
@[reassoc (attr := simp)]
theorem simpleTgtToProjSrc_comp_projSrcToSimpleSrc :
    simpleTgtToProjSrc k A ≫ projSrcToSimpleSrc k A = 0 := by
  ext1
  simp

variable (k A) in
/-- **The sequence `0 → S₂ → P₁ → S₁ → 0` is short exact**, for the inclusion `S₂ → P₁` and the
projection `P₁ → S₁`. -/
theorem shortExact_simpleTgtToProjSrc_projSrcToSimpleSrc :
    (ShortComplex.mk (simpleTgtToProjSrc k A) (projSrcToSimpleSrc k A)
      simpleTgtToProjSrc_comp_projSrcToSimpleSrc).ShortExact := by
  rw [← ShortExact.shortExact_map_iff (ObjectProperty.ι _)]
  -- the inclusion into all representations takes the sequence to `kroneckerARSequence k A`, up to
  -- the equalities of the underlying representations
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (eqToIso simpleTgt_obj.symm) (eqToIso projSrc_obj.symm)
      (eqToIso simpleSrc_obj.symm) (by simp) (by simp))
    (shortExact_kroneckerARSequence k A)

instance : Mono (simpleTgtToProjSrc k A) :=
  (shortExact_simpleTgtToProjSrc_projSrcToSimpleSrc k A).mono_f

end TauCeti.Quiver.Kronecker
