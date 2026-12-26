/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Kronecker.A2.Sequence
public import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional.Vertex

/-!
# The short exact sequence of finite-dimensional representations of `1 → 2`

The quiver `1 → 2` is the generalized Kronecker quiver with one arrow, `Quiver.Kronecker A` for a
type `A : Type` with `[Unique A]`, such as `Unit`. In the category of its finite-dimensional
representations over a field `k`, write `S₁` and `S₂` for the simple representations at the source
and the target (`TauCeti.simpleFinDimRep`) and `P₁` for the projective representation at the source
(`TauCeti.indecProjFinDimRep`). This file gives the inclusion `S₂ → P₁` and the short exact sequence
`0 → S₂ → P₁ → S₁ → 0` with the projection `TauCeti.indecProjFinDimRepToSimple`. It is the
restriction of `TauCeti.kroneckerARSequence` to the finite-dimensional representations.

## Main definitions

* `TauCeti.Quiver.Kronecker.simpleTgtToProjSrc`: the inclusion `S₂ → P₁`, a monomorphism
  (instance).

## Main results

* `TauCeti.Quiver.Kronecker.shortExact_simpleTgtToProjSrc_indecProjFinDimRepToSimple`: the sequence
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
def simpleTgtToProjSrc :
    simpleFinDimRep k (Quiver.Kronecker A) tgt ⟶ indecProjFinDimRep k (Quiver.Kronecker A) src where
  hom := eqToHom (simpleFinDimRep_obj k _ tgt) ≫ kroneckerSimpleTgtToIndecProjRep k A ≫
    eqToHom (indecProjFinDimRep_obj k _ src).symm

/-- The inclusion `S₂ → P₁` is `TauCeti.kroneckerSimpleTgtToIndecProjRep`, between the
representations underlying `S₂` and `P₁`. -/
@[simp]
theorem simpleTgtToProjSrc_hom :
    (simpleTgtToProjSrc k A).hom =
      eqToHom (simpleFinDimRep_obj k _ tgt) ≫ kroneckerSimpleTgtToIndecProjRep k A ≫
        eqToHom (indecProjFinDimRep_obj k _ src).symm :=
  (rfl)

/-- The inclusion `S₂ → P₁` followed by the projection `P₁ → S₁` is zero. -/
@[reassoc (attr := simp)]
theorem simpleTgtToProjSrc_comp_indecProjFinDimRepToSimple :
    simpleTgtToProjSrc k A ≫ indecProjFinDimRepToSimple k src = 0 := by
  ext1
  simp

variable (k A) in
/-- **The sequence `0 → S₂ → P₁ → S₁ → 0` is short exact**, for the inclusion `S₂ → P₁` and the
projection `P₁ → S₁`. -/
theorem shortExact_simpleTgtToProjSrc_indecProjFinDimRepToSimple :
    (ShortComplex.mk (simpleTgtToProjSrc k A) (indecProjFinDimRepToSimple k src)
      simpleTgtToProjSrc_comp_indecProjFinDimRepToSimple).ShortExact := by
  rw [← ShortExact.shortExact_map_iff (ObjectProperty.ι _)]
  -- the inclusion into all representations takes the sequence to `kroneckerARSequence k A`, up to
  -- the equalities of the underlying representations
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (eqToIso (simpleFinDimRep_obj k _ tgt).symm)
      (eqToIso (indecProjFinDimRep_obj k _ src).symm) (eqToIso (simpleFinDimRep_obj k _ src).symm)
      (by simp) (by simp))
    (shortExact_kroneckerARSequence k A)

instance : Mono (simpleTgtToProjSrc k A) :=
  (shortExact_simpleTgtToProjSrc_indecProjFinDimRepToSimple k A).mono_f

end TauCeti.Quiver.Kronecker
