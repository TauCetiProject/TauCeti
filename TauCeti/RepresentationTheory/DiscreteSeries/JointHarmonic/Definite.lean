/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Staircase
public import TauCeti.RepresentationTheory.DiscreteSeries.JointHarmonic
public import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.Basic
import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.LowestKType

/-!
# The joint harmonic of a definite pair

Let the rows `I` and the columns `I'` all have the sign `+1`, with `card I' < card I`, and let `κ`
have no columns of height strictly between `card I'` and `card I`. Let `l'` be the doubled
Harish-Chandra parameter of the weight `(κ, e_a)` in rank `card I`, and `l` that of
`(κ, e_b + κ (card I'))` in rank `card I'`. These are the parameters that the block rule for
definite signs relates (`TauCeti.IsDoubledHCParameter.isBlockRule_one_one_iff`). This file shows
that the product of the staircase minors `M_p ^ κ p` is a joint harmonic for them. In particular a
joint harmonic exists.

## Main results

* `TauCeti.IsDoubledHCParameter.isJointHarmonic_staircaseProd`: the staircase product is a joint
  harmonic.

## Attribution

Adapted from the step `h_stair` of `New.exists_smul_schurCoeffPoly_eq_jointHarmonic` in
`src/Lib/Weil/CompactLift/DefiniteThetaLift.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0), which
descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC). There the field is `ℂ` and the product is compared with a chosen joint harmonic; here it is
shown to be one.
-/

public section

open Finset Fintype

namespace TauCeti.IsDoubledHCParameter

variable {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I'] {κ : ℕ → ℕ}
  {ea eb : ℤ} {l' : I → ℤ} {l : I' → ℤ}

/-- **The joint harmonic of a definite pair.** Let `card I' < card I`, let `κ` have no columns of
height strictly between `card I'` and `card I`, and let `l'`, `l` be the doubled Harish-Chandra
parameters of `(κ, e_a)` in rank `card I` and of `(κ, e_b + κ (card I'))` in rank `card I'`. For
signs `+1` the staircase product `∏_{p < card I} M_p ^ κ p` is a joint harmonic for the rows with
the shift `e_a` and the parameter `l'` and the columns with the shift `e_b` and the parameter
`l`. -/
theorem isJointHarmonic_staircaseProd (K : Type*) [Field K] [NeZero (2 : K)]
    (hl' : IsDoubledHCParameter κ ea l') (hl : IsDoubledHCParameter κ (eb + κ (card I')) l)
    (hlt : card I' < card I) (hκ : ∀ h, card I' < h → h < card I → κ h = 0) :
    IsJointHarmonic K (fun _ ↦ true) (fun _ ↦ true) ea eb l' l
      (staircaseProd (fun _ ↦ true) l' l K fun η p ↦ if η then κ p else 0) where
  ne_zero := staircaseProd_ne_zero _ K hl'.injective hl.injective _
  isRowTermwiseHarmonic := isRowTermwiseHarmonic_const _ _
  isColTermwiseHarmonic := isColTermwiseHarmonic_staircaseProd hl'.injective (by simp)
  isKHighest_fockRowHom := by
    convert isKHighest_fockRowHom_staircaseProd (K := K) (ε' := fun _ : I' ↦ true) (l' := l')
      hl.injective (k := fun η p ↦ if η then κ p else 0) ?_ using 2 with a
    · simp [hl'.lowestKType_const, columnHighestWeight_def]
      ring
    · rintro (_ | _) p hp h
      · simp
      · simpa using hκ p (by simpa using h) hp
  isKHighest_fockColHom := by
    convert isKHighest_fockColHom_staircaseProd (K := K) (ε' := fun _ : I' ↦ true) (l := l)
      hl'.injective (fun η p ↦ if η then κ p else 0) using 2 with c
    -- The columns of height `card I'` are those above the positions of the smaller rank.
    have hpos : #{d | l c < l d} < card I' :=
      card_lt_univ_of_notMem (x := c) (by simp)
    have hsum : ∑ j ∈ Ioo #{d | l c < l d} (card I), (κ j : K) =
        ∑ j ∈ Ioo #{d | l c < l d} (card I'), (κ j : K) + κ (card I') := by
      rw [sum_Ioo_add_eq_sum_Ioc (f := fun j ↦ (κ j : K)) hpos]
      refine (sum_subset (Ioc_subset_Ioo_right hlt) fun j hj hj' ↦ ?_).symm
      simp only [mem_Ioo, mem_Ioc, not_and, not_le] at hj hj'
      simp [hκ j (hj' hj.1) hj.2]
    simp [hl.lowestKType_const, columnHighestWeight_def, hsum]
    ring

end TauCeti.IsDoubledHCParameter
