/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic

/-!
# Steep parameters

This file defines the shape of the signs and of the lowest `K`-type `TauCeti.lowestKType ε l`
that Laplace's method for periods of discrete series coefficients requires.

## Main definitions

* `TauCeti.DiscreteSeries.IsSteep`: the steepness condition above.

## Main results

* `TauCeti.DiscreteSeries.IsSteep.lowestKType_neg`: for `0 < B`, the weights off `X` are negative.
* `TauCeti.DiscreteSeries.isSteep_comp_equiv_iff`: renumbering signs and parameters preserves
  steepness.

## References

* <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from `New.DiscreteSeries.IsSteep`
  (`src/New/Appendix/DiscreteSeries/SteepParameters.lean`).
-/

public section

namespace TauCeti.DiscreteSeries

variable {n X : Type*} [Fintype n]

/-- The parameter `l` for the signs `ε` is steep with respect to `B` and the splitting
`e : X ⊕ Fin M ≃ n` of the coordinates: on `X` the sign is `+1` and the lowest `K`-type is `0`;
on the other `M` coordinates the signs are `+, -, +, …` and the lowest `K`-type decreases
strictly with values in `[-3 B, -B]`. -/
structure IsSteep (ε : n → ℤˣ) (l : n → ℤ) (B : ℝ) {M : ℕ} (e : X ⊕ Fin M ≃ n) : Prop where
  /-- The sign is `+1` on `X`. -/
  sign_inl (x : X) : ε (e (.inl x)) = 1
  /-- On the other `M` coordinates the signs alternate, starting with `+1`. -/
  sign_inr (i : Fin M) : ε (e (.inr i)) = (-1) ^ (i : ℕ)
  /-- The lowest `K`-type vanishes on `X`. -/
  weight_inl (x : X) : lowestKType ε l (e (.inl x)) = 0
  /-- On the other `M` coordinates the lowest `K`-type is strictly decreasing. -/
  strictAnti_weight_inr : StrictAnti fun i : Fin M ↦ lowestKType ε l (e (.inr i))
  /-- On the other `M` coordinates the lowest `K`-type lies in `[-3 B, -B]`. -/
  weight_inr_mem_Icc (i : Fin M) : (lowestKType ε l (e (.inr i)) : ℝ) ∈ Set.Icc (-3 * B) (-B)

/-- Pulling back the signature and parameter along `f` preserves steepness when the coordinate
splitting `e` is transported along the same equivalence. -/
@[simp]
theorem isSteep_comp_equiv_iff {n' : Type*} [Fintype n'] {ε : n → ℤˣ} {l : n → ℤ} {B : ℝ}
    {M : ℕ} (e : X ⊕ Fin M ≃ n') (f : n' ≃ n) :
    IsSteep (ε ∘ f) (l ∘ f) B e ↔ IsSteep ε l B (e.trans f) := by
  constructor <;> intro h
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      simpa only [Function.comp_apply, Equiv.trans_apply] using h.sign_inl x
    · intro i
      simpa only [Function.comp_apply, Equiv.trans_apply] using h.sign_inr i
    · intro x
      simpa only [lowestKType_comp_equiv, Function.comp_apply, Equiv.trans_apply]
        using h.weight_inl x
    · simpa only [lowestKType_comp_equiv, Function.comp_apply, Equiv.trans_apply]
        using h.strictAnti_weight_inr
    · intro i
      simpa only [lowestKType_comp_equiv, Function.comp_apply, Equiv.trans_apply]
        using h.weight_inr_mem_Icc i

/-- For `0 < B`, the lowest `K`-type of a steep parameter is negative off `X`. -/
theorem IsSteep.lowestKType_neg {ε : n → ℤˣ} {l : n → ℤ} {B : ℝ} {M : ℕ} {e : X ⊕ Fin M ≃ n}
    (h : IsSteep ε l B e) (hB : 0 < B) (i : Fin M) : lowestKType ε l (e (.inr i)) < 0 := by
  exact_mod_cast (Set.mem_Icc.mp (h.weight_inr_mem_Icc i)).2.trans_lt (neg_neg_of_pos hB)

end TauCeti.DiscreteSeries
