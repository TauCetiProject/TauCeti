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
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Projective dimension and pseudo-null submodules

`TauCeti.Iwasawa.hasProjectiveDimensionLE_one_iff_forall_isPseudoNull_eq_bot` says that a finitely
generated module over a two-dimensional regular local ring has projective dimension at most one
exactly when it has no nonzero pseudo-null submodule.
With finite residue field,
`TauCeti.Iwasawa.hasProjectiveDimensionLE_one_iff_forall_finite_eq_bot_of_ringKrullDim_eq_two`
replaces pseudo-null submodules by submodules with finitely many elements.

The proof uses the Auslander–Buchsbaum equality
`ModuleCat.projectiveDimension_add_depth_eq_ringKrullDim` and the positive-depth criterion
`TauCeti.Iwasawa.depth_ne_zero_iff_forall_isPseudoNull_eq_bot`.
-/

public section

open CategoryTheory IsLocalRing

namespace TauCeti.Iwasawa

universe u v

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Small.{v} R]

/-- A finitely generated module over a two-dimensional regular local ring has projective dimension
at most one if and only if it has no nonzero pseudo-null submodule. -/
theorem hasProjectiveDimensionLE_one_iff_forall_isPseudoNull_eq_bot [IsRegularLocalRing R]
    [Module R M] [Module.Finite R M] (hdim : ringKrullDim R = 2) :
    HasProjectiveDimensionLE (ModuleCat.of R M) 1 ↔
      ∀ N : Submodule R M, IsPseudoNull R N → N = ⊥ := by
  rw [← depth_ne_zero_iff_forall_isPseudoNull_eq_bot hdim, ← projectiveDimension_le_iff]
  cases subsingleton_or_nontrivial M
  · have hpd := (projectiveDimension_eq_bot_iff _).mpr
      (ModuleCat.isZero_of_subsingleton (ModuleCat.of R M))
    rw [hpd, depth_eq_top_of_subsingleton]
    exact iff_of_true bot_le ENat.top_ne_zero
  have hab : projectiveDimension (ModuleCat.of R M) +
      (depth (ModuleCat.of R M) : WithBot ℕ∞) = 2 :=
    (ModuleCat.projectiveDimension_add_depth_eq_ringKrullDim (ModuleCat.of R M)).trans hdim
  constructor
  · intro h hz
    rw [hz, WithBot.coe_zero, add_zero] at hab
    exact (not_le_of_gt (by norm_num : (1 : WithBot ℕ∞) < 2)) (hab ▸ h)
  · intro h
    have hdepth : 1 ≤ depth (ModuleCat.of R M) := Order.one_le_iff_ne_zero.mpr h
    apply ENat.WithBot.add_le_add_one_right_iff.mp
    calc
      _ ≤ projectiveDimension (ModuleCat.of R M) + (depth (ModuleCat.of R M) : WithBot ℕ∞) :=
        add_le_add_right (WithBot.coe_le_coe.mpr hdepth) _
      _ = 1 + 1 := hab.trans (by norm_num)

/-- For a finitely generated module over a two-dimensional regular local ring with finite residue
field, projective dimension is at most one exactly when every submodule with finitely many elements
is zero. -/
theorem hasProjectiveDimensionLE_one_iff_forall_finite_eq_bot_of_ringKrullDim_eq_two
    [IsRegularLocalRing R] [Finite (ResidueField R)] [Module R M] [Module.Finite R M]
    (hdim : ringKrullDim R = 2) :
    HasProjectiveDimensionLE (ModuleCat.of R M) 1 ↔
      ∀ N : Submodule R M, Finite N → N = ⊥ := by
  rw [hasProjectiveDimensionLE_one_iff_forall_isPseudoNull_eq_bot hdim]
  simp only [isPseudoNull_iff_finite hdim]

end TauCeti.Iwasawa
