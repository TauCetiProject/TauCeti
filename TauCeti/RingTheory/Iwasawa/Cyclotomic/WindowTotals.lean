/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Order.Interval.Finset.Nat
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Summing twisted lengths on cyclotomic windows

In a power window selected at a large cutoff `X`, the regular contributions to the
pointwise length bound are logarithmic in the running scale. The torsion term can depend on a
field whose log discriminant grows with `X`. The lower end of the window converts that growth
into a power of the running scale, leaving a strict gap in the exponent even after summing over
all twists. The argument bounds extended lengths directly, without assuming finiteness.

The input pointwise estimate is of the shape in Levent Alpöge's
[`UpperTheory.V.Win.window`](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/Window.lean).
-/

public section

open Filter Real
open scoped BigOperators ENNReal NNReal

namespace TauCeti.Iwasawa

/-- On the window `X ^ (1 / J) ≤ x`, a power `X ^ (s / J)` is at most `x ^ s`. -/
private theorem rpow_div_le_rpow_of_rpow_one_div_le {X x J s : ℝ} (hX : 1 ≤ X)
    (hx : X ^ (1 / J) ≤ x) (hs : 0 ≤ s) : X ^ (s / J) ≤ x ^ s := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  calc
    X ^ (s / J) = (X ^ (1 / J)) ^ s := by rw [← rpow_mul hX0, one_div_mul_eq_div]
    _ ≤ x ^ s := rpow_le_rpow (rpow_nonneg hX0 _) hx hs

/-- Window totals for an abstract length function. Let `0 < δ` and `0 < J`. For all
sufficiently large `X`, every `x ≥ X ^ (1 / J)`, every `t : ℕ` with `t ≤ x ^ κ`, every
`b ≤ D * X ^ (δ / (4 * J))` and every `L : ℕ → ℕ∞` with
`L e ≤ R * log x + 2 * exp (b * x ^ (δ / 2))` for `0 < e < t`, the extended sum
`∑ e ∈ Finset.Ioo 0 t, L e` is at most `exp (x ^ δ)`. The threshold for `X` depends only on
`δ`, `J`, `κ`, `R` and `D`.

In the intended application `L e` is the length of the `e`-th cyclotomic twist and `b` is
the torsion coefficient; the statement itself does not refer to any field. -/
theorem eventually_sum_le_exp_rpow {δ J : ℝ} (hδ : 0 < δ) (hJ : 0 < J)
    (κ : ℝ) (R D : ℝ≥0) :
    ∀ᶠ X : ℝ in atTop, ∀ x ≥ X ^ (1 / J), ∀ t : ℕ, (t : ℝ) ≤ x ^ κ →
      ∀ (b : ℝ), b ≤ D * X ^ (δ / (4 * J)) → ∀ L : ℕ → ℕ∞,
      (∀ e ∈ Finset.Ioo 0 t, (L e : ℝ≥0∞) ≤
        ENNReal.ofReal (R * log x + 2 * exp (b * x ^ (δ / 2)))) →
      ∑ e ∈ Finset.Ioo 0 t, (L e : ℝ≥0∞) ≤ ENNReal.ofReal (exp (x ^ δ)) := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    (eventually_rpow_mul_log_add_exp_le_exp_rpow (β := 3 * δ / 4) hδ (by linarith)
      R 2 D κ)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (one_div_pos.mpr hJ)).eventually_ge_atTop x₀] with X hX hXlarge
  intro x hx t ht b hb L hL
  have hx1 := (one_le_rpow hX (one_div_pos.mpr hJ).le).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hb' : b ≤ D * x ^ (δ / 4) := by
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ D.coe_nonneg)
    rw [← div_div]
    exact rpow_div_le_rpow_of_rpow_one_div_le hX hx (by positivity)
  have hexp : b * x ^ (δ / 2) ≤ D * x ^ (3 * δ / 4) := calc
    _ ≤ D * x ^ (δ / 4) * x ^ (δ / 2) := mul_le_mul_of_nonneg_right hb' (by positivity)
    _ = _ := by rw [mul_assoc, ← rpow_add hx0]; ring_nf
  let B := (R : ℝ) * log x + 2 * exp (D * x ^ (3 * δ / 4))
  have hB : 0 ≤ B := add_nonneg (mul_nonneg R.coe_nonneg (log_nonneg hx1)) (by positivity)
  have hbound (e : ℕ) (he : e ∈ Finset.Ioo 0 t) : (L e : ℝ≥0∞) ≤ ENNReal.ofReal B :=
    (hL e he).trans (ENNReal.ofReal_le_ofReal (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp) (by norm_num : (0 : ℝ) ≤ 2))))
  calc
    _ ≤ (Finset.Ioo 0 t).card • ENNReal.ofReal B := Finset.sum_le_card_nsmul _ _ _ hbound
    _ ≤ t • ENNReal.ofReal B := nsmul_le_nsmul_left zero_le (by simp)
    _ = ENNReal.ofReal ((t : ℝ) * B) := by rw [nsmul_eq_mul, ENNReal.ofReal_mul' hB]; simp
    _ ≤ ENNReal.ofReal (exp (x ^ δ)) := ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right ht hB).trans (hx₀ x (hXlarge.trans hx)))

/-- Window totals on a dyadic layer. Let `0 < δ` and `0 < J`. For all sufficiently large `X`,
every `x ≥ X ^ (1 / J)`, all `n m t : ℕ` with `2 ^ n ≤ x ^ α`, `m ≤ n + k` and `t ≤ x ^ κ`,
every `b ≤ D * X ^ (δ / (4 * J))` and every `L : ℕ → ℕ∞` with
`L e ≤ 1 + r * (max m j + c + κ * logb p X) + 2 * exp (b * x ^ (δ / 2))` for `0 < e < t`,
the extended sum `∑ e ∈ Finset.Ioo 0 t, L e` is at most `exp (x ^ δ)`.

Here `p` is the base of the logarithm in the twist-cutoff term `κ * logb p X`, and the
summand `1` accounts for the length lost on restricting to an extension of degree two. -/
theorem eventually_sum_le_exp_rpow_of_layer {δ J : ℝ} (hδ : 0 < δ) (hJ : 0 < J)
    (α κ p : ℝ) (r j c k : ℕ) (D : ℝ≥0) :
    ∀ᶠ X : ℝ in atTop, ∀ x ≥ X ^ (1 / J),
      ∀ n m t : ℕ, (2 : ℝ) ^ n ≤ x ^ α → m ≤ n + k → (t : ℝ) ≤ x ^ κ →
      ∀ (b : ℝ), b ≤ D * X ^ (δ / (4 * J)) → ∀ L : ℕ → ℕ∞,
      (∀ e ∈ Finset.Ioo 0 t, (L e : ℝ≥0∞) ≤ ENNReal.ofReal
        (1 + r * ((max m j : ℕ) + (c : ℝ) + κ * logb p X) + 2 * exp (b * x ^ (δ / 2)))) →
      ∑ e ∈ Finset.Ioo 0 t, (L e : ℝ≥0∞) ≤ ENNReal.ofReal (exp (x ^ δ)) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  let R : ℝ≥0 := ⟨r * ((|α| + (k : ℝ) + j + c) / log 2 + |κ / log p| * J) + (log 2)⁻¹,
    by positivity⟩
  have hR : (R : ℝ) = r * ((|α| + (k : ℝ) + j + c) / log 2 + |κ / log p| * J) + (log 2)⁻¹ :=
    NNReal.coe_mk _ _
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (one_div_pos.mpr hJ)).eventually_ge_atTop 2,
    eventually_sum_le_exp_rpow hδ hJ κ R D] with X hX hXlarge hsum
  intro x hx n m t hn hm ht b hb L hL
  have hx₂ := hXlarge.trans hx
  have hx0 := (by norm_num : (0 : ℝ) < 2).trans_le hx₂
  have hlogx := log_le_log (by norm_num : (0 : ℝ) < 2) hx₂
  have hlog : log X ≤ J * log x := by
    have h := rpow_div_le_rpow_of_rpow_one_div_le hX hx hJ.le
    rw [div_self hJ.ne', rpow_one] at h
    exact (log_le_log (zero_lt_one.trans_le hX) h).trans_eq (log_rpow hx0 J)
  have hn' := log_le_log (by positivity) hn
  rw [log_pow, log_rpow hx0] at hn'
  have hnx : (n : ℝ) ≤ |α| / log 2 * log x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h₂]
    exact hn'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (h₂.le.trans hlogx))
  have hshift : 1 ≤ (log 2)⁻¹ * log x := by rwa [← div_eq_inv_mul, one_le_div h₂]
  have hmax : ((max m j : ℕ) : ℝ) ≤ (n : ℝ) + k + j := by
    exact_mod_cast (max_le (hm.trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _))
  -- The layer, the fixed shifts and the twist cutoff are all controlled by `log x`.
  have hregular : 1 + r * ((max m j : ℕ) + (c : ℝ) + κ * logb p X) ≤ R * log x := by
    have hconst : (k : ℝ) + j + c ≤ ((k : ℝ) + j + c) / log 2 * log x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h₂]
      gcongr
    have hp : κ * logb p X ≤ |κ / log p| * J * log x := calc
      _ = (κ / log p) * log X := by rw [logb]; ring
      _ ≤ |κ / log p| * log X :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (log_nonneg hX)
      _ ≤ _ := by rw [mul_assoc]; gcongr
    have hcore : ((max m j : ℕ) : ℝ) + c + κ * logb p X ≤
        ((|α| + k + j + c) / log 2 + |κ / log p| * J) * log x := by
      simp only [add_div, add_mul] at hconst ⊢
      linarith only [hmax, hnx, hconst, hp]
    calc
      _ ≤ (log 2)⁻¹ * log x +
          r * (((|α| + k + j + c) / log 2 + |κ / log p| * J) * log x) :=
        add_le_add hshift (mul_le_mul_of_nonneg_left hcore (Nat.cast_nonneg r))
      _ = R * log x := by rw [hR]; ring
  refine hsum x hx t ht b hb L fun e he ↦ (hL e he).trans (ENNReal.ofReal_le_ofReal ?_)
  linarith only [hregular]

end TauCeti.Iwasawa
