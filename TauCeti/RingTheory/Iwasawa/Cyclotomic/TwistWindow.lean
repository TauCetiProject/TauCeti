/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Basic.ENNReal.Real
import TauCeti.Analysis.SpecialFunctions.Log.Base
import TauCeti.Combinatorics.Pigeonhole.PowerWindow

/-!
# A common window for bounds on twisted lengths

At a fixed large cutoff, each tower has a finite list of exceptional twists. A common power
window ensures that exceptions within the active twist range are small. Thus even an estimate
exponential in a power of the twist becomes uniform on the window. We use the extended
natural lengths themselves, so a finite upper bound also rules out infinite length.

The window argument is due to Levent Alpöge (`UpperTheory.V.Win.window` in
`Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/Window.lean`).
-/

public section

open scoped BigOperators ENNReal NNReal
open Finset Real Set

namespace TauCeti

/-- Simultaneous bounds for a finite family of towers. For each `i ∈ S`, `E i` is a list of
exceptions (only positive twists up to `⌊X ^ κ⌋₊` are tested), `r i` bounds its cardinality, and
`L i m e` is the length at layer `m` and twist `e`. The regular estimate is logarithmic in the
cutoff; the exceptional
estimate has exponential term `2 * exp (A i * e ^ C)`. On one window `[Y, Y²]`, the latter term
can be replaced by `2 * exp (A i * x ^ (κ * C / B))` for all twists `1 ≤ e ≤ x ^ κ`.

For a torsion estimate with `A i = (2 * d) ^ C * log (2 * |disc i|)`, taking
`B = 2 * C * κ / δ` gives the exponent `δ / 2` of the scale in the exponential bound. -/
theorem exists_twist_length_window {ι : Type*} (S : Finset ι) (E : ι → Finset ℕ)
    (p r j c : ι → ℕ) (A : ι → ℝ≥0) (L : ι → ℕ → ℕ → ℕ∞)
    {R : ℕ} {X B κ C : ℝ} (hX : 1 ≤ X) (hB : 1 ≤ 2 * B) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hcard : ∀ i ∈ S, (E i).card ≤ r i) (hr : ∑ i ∈ S, r i ≤ R)
    (hregular : ∀ i ∈ S, ∀ m e : ℕ, 1 ≤ e → e ≤ ⌊X ^ κ⌋₊ → e ∉ E i →
      L i m e ≤ ((r i * (max m (j i) + c i + Nat.log (p i) ⌊X ^ κ⌋₊) : ℕ) : ℕ∞))
    (hexceptional : ∀ i ∈ S, ∀ m e : ℕ, 1 ≤ e → e ≤ ⌊X ^ κ⌋₊ → e ∈ E i →
      (L i m e : ℝ≥0∞) ≤ ENNReal.ofReal (r i * (m : ℝ) + 2 * exp (A i * (e : ℝ) ^ C))) :
    ∃ Y ∈ Set.Icc (X ^ (1 / (2 * (2 * B) ^ R) : ℝ)) (X ^ (1 / 2 : ℝ)),
      ∀ x ∈ Set.Icc Y (Y ^ 2), ∀ i ∈ S, ∀ m e : ℕ, 1 ≤ e → (e : ℝ) ≤ x ^ κ →
        (L i m e : ℝ≥0∞) ≤ ENNReal.ofReal
          (r i * ((max m (j i) : ℕ) + (c i : ℝ) + κ * logb (p i) X) +
            2 * exp (A i * x ^ (κ * C / B))) := by
  classical
  let T : Finset ℝ := (S.biUnion E).image Nat.cast
  have hT : T.card ≤ R := card_image_le.trans
    (card_biUnion_le.trans ((sum_le_sum hcard).trans hr))
  obtain ⟨Y, hY, hsep⟩ := T.exists_forall_mem_Icc_lt_rpow_or_le_rpow hT hX hB hκ
  refine ⟨Y, hY, ?_⟩
  intro x hx i hi m e he heX
  have hY₁ : 1 ≤ Y := (one_le_rpow hX (by positivity)).trans hY.1
  have hx₀ : 0 ≤ x := zero_le_one.trans (hY₁.trans hx.1)
  have hxX : x ≤ X := calc
    x ≤ Y ^ (2 : ℝ) := by simpa only [rpow_two] using hx.2
    _ ≤ (X ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
      rpow_le_rpow (zero_le_one.trans hY₁) hY.2 (by norm_num)
    _ = X := by rw [← rpow_mul (zero_le_one.trans hX), div_mul_cancel₀ _ two_ne_zero, rpow_one]
  have heZ : e ≤ ⌊X ^ κ⌋₊ := Nat.le_floor (heX.trans (rpow_le_rpow hx₀ hxX hκ))
  have hlog : (Nat.log (p i) ⌊X ^ κ⌋₊ : ℝ) ≤ κ * logb (p i) X := by
    rw [← natFloor_logb_eq_natLog_natFloor (p i) (rpow_nonneg (zero_le_one.trans hX) κ),
      logb_rpow_eq_mul_logb_of_pos (zero_lt_one.trans_le hX)]
    exact Nat.floor_le (mul_nonneg hκ (div_nonneg (log_nonneg hX) (log_natCast_nonneg (p i))))
  -- Keep the logarithmic and exponential estimates separate until the last comparison.
  by_cases h : e ∈ E i
  · have heT : (e : ℝ) ∈ T := mem_image_of_mem _ (mem_biUnion.mpr ⟨i, hi, h⟩)
    have hsmall := (hsep x hx _ heT).resolve_left (not_lt_of_ge heX)
    have hpow := rpow_le_rpow (Nat.cast_nonneg e) hsmall hC
    rw [← rpow_mul hx₀, div_mul_eq_mul_div] at hpow
    refine (hexceptional i hi m e he heZ h).trans (ENNReal.ofReal_le_ofReal ?_)
    have hm : (m : ℝ) ≤ (max m (j i) : ℕ) := by exact_mod_cast le_max_left m (j i)
    have hlog₀ : 0 ≤ κ * logb (p i) X := (Nat.cast_nonneg (α := ℝ) _).trans hlog
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (r i))) ?_
    · linarith only [hm, hlog₀, Nat.cast_nonneg (α := ℝ) (c i)]
    · gcongr
  · refine (ENat.toENNReal_mono (hregular i hi m e he heZ h)).trans ?_
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    push_cast
    refine ENNReal.ofReal_le_ofReal ?_
    have hp' : 0 ≤ 2 * exp (A i * x ^ (κ * C / B)) := by positivity
    exact (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg (r i))).trans
      (le_add_of_nonneg_right hp')

end TauCeti
