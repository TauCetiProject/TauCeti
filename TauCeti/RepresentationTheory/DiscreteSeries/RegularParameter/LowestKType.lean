/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic
public import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.Basic
import TauCeti.Data.Finset.Basic
import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.Position

/-!
# The lowest `K`-type of a Harish-Chandra parameter for constant signs

For constant signs every root is compact, so the lowest `K`-type `λ - ρ_c + ρ_n` of a parameter `λ`
is `λ - ρ`. For the doubled Harish-Chandra parameter of a weight `(κ, e)` this is the highest weight
of `(κ, e)`, read in the decreasing order of the parameter.

## Main results

* `TauCeti.IsDoubledHCParameter.lowestKType_const`: the lowest `K`-type for constant signs is the
  highest weight.

## Attribution

This is a step in the proof of `New.exists_smul_schurCoeffPoly_eq_jointHarmonic` in
`src/Lib/Weil/CompactLift/DefiniteThetaLift.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0), which
descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC).
-/

public section

open Finset Fintype

namespace TauCeti.IsDoubledHCParameter

/-- **The lowest `K`-type for constant signs.** If `l` is the doubled Harish-Chandra parameter of
the weight `(κ, e)`, then for constant signs the lowest `K`-type of `l` at `i` is the entry of the
highest weight `columnHighestWeight (card ι) κ e` at the position of `i` in the decreasing order of
`l`. -/
theorem lowestKType_const {ι α : Type*} [Fintype ι] [DecidableEq α] {κ : ℕ → ℕ} {e : ℤ}
    {l : ι → ℤ} (h : IsDoubledHCParameter κ e l) (s : α) (i : ι) :
    lowestKType (fun _ ↦ s) l i = columnHighestWeight (card ι) κ e #{j | l i < l j} := by
  classical
  have hcard : #{j | l j < l i} + #{j | l i < l j} + 1 = card ι := by
    simpa [filter_image, card_image_of_injective _ h.injective] using
      card_filter_lt_add_card_filter_gt_add_one (mem_image_of_mem l (mem_univ i))
  have h₁ := two_mul_lowestKType (fun _ ↦ s) h.injective i (h.even_add_card_sub_one i)
  have h₂ := h.eq_doubledHCParameter_card_filter i
  rw [doubledHCParameter_def] at h₂
  simp only [twoRhoOn_def, true_and] at h₁
  omega

end TauCeti.IsDoubledHCParameter
