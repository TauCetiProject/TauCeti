/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.Iwasawa.PseudoNull.Basic
import TauCeti.RingTheory.Iwasawa.PseudoNull.Depth
import TauCeti.RingTheory.RegularLocalRing.AuslanderBuchsbaum.Basic

/-!
# Projective dimension and pseudo-null submodules

`TauCeti.Iwasawa.hasProjectiveDimensionLE_one_iff_forall_isPseudoNull_eq_bot` says that a finitely
generated module over a two-dimensional regular local ring has projective dimension at most one
exactly when it has no nonzero pseudo-null submodule.

The criterion links the Auslander–Buchsbaum comparison
`ModuleCat.projectiveDimension_lt_ringKrullDim_iff_depth_ne_zero` to
`TauCeti.Iwasawa.depth_ne_zero_iff_forall_isPseudoNull_eq_bot`.
-/

public section

open CategoryTheory

namespace TauCeti.Iwasawa

universe u v

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Small.{v} R]

/-- A finitely generated module over a two-dimensional regular local ring has projective dimension
at most one if and only if it has no nonzero pseudo-null submodule. -/
theorem hasProjectiveDimensionLE_one_iff_forall_isPseudoNull_eq_bot [IsRegularLocalRing R]
    [Module R M] [Module.Finite R M] (hdim : ringKrullDim R = 2) :
    HasProjectiveDimensionLE (ModuleCat.of R M) 1 ↔
      ∀ N : Submodule R M, IsPseudoNull R N → N = ⊥ := by
  -- In dimension two the bound is equivalent to projective dimension below the Krull dimension.
  rw [← depth_ne_zero_iff_forall_isPseudoNull_eq_bot hdim, ← projectiveDimension_le_iff,
    ← ENat.WithBot.lt_add_one_iff, Nat.cast_one, one_add_one_eq_two, ← hdim,
    ModuleCat.projectiveDimension_lt_ringKrullDim_iff_depth_ne_zero]

end TauCeti.Iwasawa
