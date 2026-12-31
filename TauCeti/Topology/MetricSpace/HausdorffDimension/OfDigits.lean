/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.Real.OfDigits
import TauCeti.Data.Fin.StrictMono

/-!
# Hausdorff dimension of digit sets with many admissible digits

Fix a base `R` and, for every finite word `w` of base-`R` digits, a set `D w` of admissible next
digits. The digit set of `D` consists of the numbers `0.ω₀ω₁ω₂…` (in base `R`) whose digit `ωₙ`
is admissible after the word `ω₀ … ωₙ₋₁` for every `n`. If every `D w` has at least `k` elements,
the digit set has Hausdorff dimension at least `log k / log R`.

## Main results

* `TauCeti.log_div_log_le_dimH_ofDigits_prefixRestricted`: the lower bound
  `log k / log R ≤ dimH` for the digit set of `D` when every `D w` has at least `k` elements.

## Implementation notes

The proof is our own and uses neither measures nor covers. Choosing, after each word, the `k`
smallest admissible digits turns a base-`k` digit sequence `i` into an admissible base-`R` digit
sequence `ω(i)`. The value of the first `n` digits of `ω(i)` determines that of the first `n`
digits of `i`, and differences of the former bound differences of the latter. Hence the map
`0.ω(i) ↦ 0.i` is well defined on the digit set and Hölder of exponent `log k / log R`, and its
image contains `[0, 1)`; `HolderOnWith.dimH_image_le` gives the bound.

## References

* V. Jarník, *Zur metrischen Theorie der diophantischen Approximationen*, Prace Mat.-Fiz. 36
  (1928/29), 91-106.
* V. Beresnevich, F. Ramírez, S. Velani, *Metric Diophantine approximation: aspects of recent
  work*, in: Dynamics and Analytic Number Theory, LMS Lecture Note Ser. 437 (2016), Lemma 7.1.
-/

public section

open scoped NNReal ENNReal

namespace TauCeti

variable {R k : ℕ}

/-- The word of the first `n` digits of the admissible sequence built from the indices `i`. -/
private def liftWord (e : List (Fin R) → Fin k ↪o Fin R) (i : ℕ → Fin k) : ℕ → List (Fin R)
  | 0 => []
  | n + 1 => liftWord e i n ++ [e (liftWord e i n) (i n)]

/-- The admissible digit sequence built from the indices `i`. -/
private def liftDigit (e : List (Fin R) → Fin k ↪o Fin R) (i : ℕ → Fin k) (n : ℕ) : Fin R :=
  e (liftWord e i n) (i n)

/-- The integer whose base-`b` digits are the first `n` digits of `a`. -/
private def digitVal {b : ℕ} (a : ℕ → Fin b) : ℕ → ℤ
  | 0 => 0
  | n + 1 => b * digitVal a n + ((a n : ℕ) : ℤ)

private theorem digitVal_succ {b : ℕ} (a : ℕ → Fin b) (n : ℕ) :
    digitVal a (n + 1) = b * digitVal a n + ((a n : ℕ) : ℤ) := rfl

private theorem liftWord_eq_ofFn (e : List (Fin R) → Fin k ↪o Fin R) (i : ℕ → Fin k) (n : ℕ) :
    liftWord e i n = List.ofFn fun j : Fin n ↦ liftDigit e i j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ_last]
    simp only [Fin.val_castSucc, Fin.val_last, ← ih]
    -- both sides unfold to `liftWord e i n ++ [liftDigit e i n]`
    rfl

private theorem sum_ofDigitsTerm_eq_digitVal {b : ℕ} (hb : b ≠ 0) (a : ℕ → Fin b) (n : ℕ) :
    ∑ j ∈ Finset.range n, Real.ofDigitsTerm a j = (digitVal a n : ℝ) / (b : ℝ) ^ n := by
  have : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  induction n with
  | zero => simp [digitVal]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Real.ofDigitsTerm, digitVal_succ]
    push_cast
    field_simp
    ring

private theorem digitVal_le_ofDigits {b : ℕ} (hb : b ≠ 0) (a : ℕ → Fin b) (n : ℕ) :
    (digitVal a n : ℝ) * ((b : ℝ) ^ n)⁻¹ ≤ Real.ofDigits a ∧
      Real.ofDigits a ≤ ((digitVal a n : ℝ) + 1) * ((b : ℝ) ^ n)⁻¹ := by
  have h := sum_ofDigitsTerm_eq_digitVal hb a n
  rw [div_eq_mul_inv] at h
  refine ⟨h ▸ Real.sum_ofDigitsTerm_le_ofDigits a n, ?_⟩
  rw [add_mul, one_mul, ← h]
  exact Real.ofDigits_le_sum_ofDigitsTerm_add a n

/-- Equal values of the admissible prefixes force equal index prefixes, and a gap between the
former bounds the gap between the latter. -/
private theorem digitVal_sub_le_digitVal_liftDigit_sub (hkR : k ≤ R)
    (e : List (Fin R) → Fin k ↪o Fin R) (n : ℕ)
    (i i' : ℕ → Fin k) :
    (digitVal (liftDigit e i) n = digitVal (liftDigit e i') n →
      liftWord e i n = liftWord e i' n ∧ digitVal i n = digitVal i' n) ∧
    (digitVal (liftDigit e i) n < digitVal (liftDigit e i') n →
      0 < digitVal i' n - digitVal i n ∧
        digitVal i' n - digitVal i n ≤
          digitVal (liftDigit e i') n - digitVal (liftDigit e i) n) := by
  induction n generalizing i i' with
  | zero => simp [digitVal, liftWord]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih i i'
    obtain ⟨-, h2'⟩ := ih i' i
    have hd : liftDigit e i n = e (liftWord e i n) (i n) := rfl
    have hd' : liftDigit e i' n = e (liftWord e i' n) (i' n) := rfl
    have hw : liftWord e i (n + 1) = liftWord e i n ++ [liftDigit e i n] := rfl
    have hw' : liftWord e i' (n + 1) = liftWord e i' n ++ [liftDigit e i' n] := rfl
    have hb2 := (e (liftWord e i n)).strictMono.val_apply_add_sub_le (i n)
    have hb1' := (e (liftWord e i' n)).strictMono.val_le_val_apply (i' n)
    rw [← hd] at hb2
    rw [← hd'] at hb1'
    have hb1z' : ((i' n : ℕ) : ℤ) ≤ (liftDigit e i' n : ℕ) := by exact_mod_cast hb1'
    have hdR := (liftDigit e i n).isLt
    have hdR' := (liftDigit e i' n).isLt
    have hin := (i n).isLt
    have hR0 : (0 : ℤ) ≤ R := by positivity
    have hk0 : (0 : ℤ) ≤ k := by positivity
    have hkR' : (k : ℤ) ≤ R := by exact_mod_cast hkR
    have hb2z : ((liftDigit e i n : ℕ) : ℤ) + (k - (i n : ℕ)) ≤ R := by omega
    simp only [digitVal_succ, hw, hw']
    -- Compare the values of the admissible prefixes at `n`. In the two strict cases the gap
    -- only grows; in the equal case the same embedding chooses the digit at `n`.
    rcases lt_trichotomy (digitVal (liftDigit e i) n) (digitVal (liftDigit e i') n) with
      hlt | heq | hgt
    · obtain ⟨hG1, hG2⟩ := h2 hlt
      have h3 : 0 ≤ (R : ℤ) * (digitVal (liftDigit e i') n - digitVal (liftDigit e i) n - 1) :=
        mul_nonneg hR0 (by linarith)
      have h4 : (k : ℤ) * (digitVal i' n - digitVal i n - 1) ≤
          R * (digitVal (liftDigit e i') n - digitVal (liftDigit e i) n - 1) :=
        mul_le_mul hkR' (by linarith) (by linarith) hR0
      have h5 : 0 ≤ (k : ℤ) * (digitVal i' n - digitVal i n - 1) := mul_nonneg hk0 (by linarith)
      refine ⟨fun h ↦ ?_, fun _ ↦ ⟨by linarith, by linarith [hb1z']⟩⟩
      exfalso
      linarith
    · obtain ⟨hwe, hGe⟩ := h1 heq
      have he : e (liftWord e i n) = e (liftWord e i' n) := by rw [hwe]
      constructor
      · intro h
        have hdd : liftDigit e i n = liftDigit e i' n := by
          apply Fin.ext
          have : ((liftDigit e i n : ℕ) : ℤ) = liftDigit e i' n := by rw [heq] at h; linarith
          exact_mod_cast this
        have hii : i n = i' n := by
          apply (e (liftWord e i' n)).injective
          calc e (liftWord e i' n) (i n) = e (liftWord e i n) (i n) := by rw [he]
            _ = liftDigit e i' n := hdd
            _ = e (liftWord e i' n) (i' n) := rfl
        exact ⟨by rw [hwe, hdd], by rw [hGe, hii]⟩
      · intro h
        have hlt' : liftDigit e i n < liftDigit e i' n := by
          rw [Fin.lt_def]
          have : ((liftDigit e i n : ℕ) : ℤ) < liftDigit e i' n := by rw [heq] at h; linarith
          exact_mod_cast this
        have hii : i n < i' n := by
          rw [hd, hd', ← he] at hlt'
          exact (e (liftWord e i n)).lt_iff_lt.1 hlt'
        have h3 := (Fin.val_strictMono.comp (e (liftWord e i n)).strictMono).add_sub_le_nat hii.le
        simp only [Function.comp_apply] at h3
        -- `liftDigit e i' n` is by definition `e (liftWord e i' n) (i' n)`
        have h4 : ((e (liftWord e i n) (i' n) : ℕ) : ℤ) = liftDigit e i' n := by rw [he]; rfl
        have h5 : ((e (liftWord e i n) (i n) : ℕ) : ℤ) = liftDigit e i n := rfl
        have h6 : ((i n : ℕ) : ℤ) < (i' n : ℕ) := by exact_mod_cast hii
        have h3z : ((i' n : ℕ) : ℤ) - (i n : ℕ) ≤
            ((liftDigit e i' n : ℕ) : ℤ) - (liftDigit e i n : ℕ) := by rw [← h5]; omega
        rw [hGe, heq]
        constructor <;> linarith
    · have hG := h2' hgt
      have h3 : 0 ≤ (R : ℤ) * (digitVal (liftDigit e i) n - digitVal (liftDigit e i') n - 1) :=
        mul_nonneg hR0 (by linarith [hG.1, hG.2])
      have hX : (R : ℤ) * digitVal (liftDigit e i') n + ((liftDigit e i' n : ℕ) : ℤ) <
          R * digitVal (liftDigit e i) n + ((liftDigit e i n : ℕ) : ℤ) := by linarith
      exact ⟨fun h ↦ absurd h.symm hX.ne, fun h ↦ absurd h (not_lt.2 hX.le)⟩

/-- If two admissible sequences have values at distance at most `R⁻ⁿ`, their index sequences
have values at distance at most `3 k⁻ⁿ`. -/
private theorem abs_ofDigits_sub_le_of_liftDigit (hk : 2 ≤ k) (hkR : k ≤ R)
    (e : List (Fin R) → Fin k ↪o Fin R) (i i' : ℕ → Fin k) (n : ℕ)
    (h : |Real.ofDigits (liftDigit e i) - Real.ofDigits (liftDigit e i')| ≤ ((R : ℝ) ^ n)⁻¹) :
    |Real.ofDigits i - Real.ofDigits i'| ≤ 3 * ((k : ℝ) ^ n)⁻¹ := by
  have hR : R ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  obtain ⟨hx1, hx2⟩ := digitVal_le_ofDigits hR (liftDigit e i) n
  obtain ⟨hx1', hx2'⟩ := digitVal_le_ofDigits hR (liftDigit e i') n
  obtain ⟨hy1, hy2⟩ := digitVal_le_ofDigits hk0 i n
  obtain ⟨hy1', hy2'⟩ := digitVal_le_ofDigits hk0 i' n
  have hc : 0 < ((R : ℝ) ^ n)⁻¹ := by positivity
  have hd : 0 < ((k : ℝ) ^ n)⁻¹ := by positivity
  rw [abs_le] at h ⊢
  obtain ⟨hl, hu⟩ := h
  have hgap : ∀ (A B : ℤ) (y y' : ℝ), (A : ℝ) * ((R : ℝ) ^ n)⁻¹ ≤ y' →
      y ≤ ((B : ℝ) + 1) * ((R : ℝ) ^ n)⁻¹ → y' - y ≤ ((R : ℝ) ^ n)⁻¹ → A - B ≤ 2 := by
    intro A B y y' h1 h2 h3
    by_contra! hc'
    have h4 : (3 : ℝ) ≤ (A : ℝ) - B := by exact_mod_cast (show (3 : ℤ) ≤ A - B by omega)
    nlinarith [mul_le_mul_of_nonneg_right h4 hc.le]
  have hX := hgap _ _ _ _ hx1' hx2 (by linarith)
  have hX' := hgap _ _ _ _ hx1 hx2' (by linarith)
  have hG : digitVal i' n - digitVal i n ≤ 2 ∧ digitVal i n - digitVal i' n ≤ 2 := by
    obtain ⟨h1, h2⟩ := digitVal_sub_le_digitVal_liftDigit_sub hkR e n i i'
    obtain ⟨-, h2'⟩ := digitVal_sub_le_digitVal_liftDigit_sub hkR e n i' i
    rcases lt_trichotomy (digitVal (liftDigit e i) n) (digitVal (liftDigit e i') n) with
      hlt | heq | hgt
    · obtain ⟨h4, h5⟩ := h2 hlt
      constructor <;> omega
    · have := (h1 heq).2
      constructor <;> omega
    · obtain ⟨h4, h5⟩ := h2' hgt
      constructor <;> omega
  obtain ⟨hG1, hG2⟩ := hG
  have hG1' : (digitVal i' n : ℝ) - digitVal i n ≤ 2 := by exact_mod_cast hG1
  have hG2' : (digitVal i n : ℝ) - digitVal i' n ≤ 2 := by exact_mod_cast hG2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hG1' hd.le]
  · nlinarith [mul_le_mul_of_nonneg_right hG2' hd.le]

/-- The Hölder estimate: the index values differ by at most `3 k |x - x'| ^ (log k / log R)`,
where `x` and `x'` are the values of the admissible sequences. -/
private theorem abs_ofDigits_sub_le_liftDigit_rpow (hk : 2 ≤ k) (hkR : k ≤ R)
    (e : List (Fin R) → Fin k ↪o Fin R) (i i' : ℕ → Fin k) :
    |Real.ofDigits i - Real.ofDigits i'| ≤ 3 * k *
      |Real.ofDigits (liftDigit e i) - Real.ofDigits (liftDigit e i')| ^
        (Real.log k / Real.log R) := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hR1 : (1 : ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  have hR0 : (0 : ℝ) < R := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hlogR := Real.log_pos hR1
  have hs : 0 < Real.log k / Real.log R := div_pos (Real.log_pos hk1) hlogR
  have hRs : (R : ℝ) ^ (Real.log k / Real.log R) = k := by
    rw [Real.rpow_def_of_pos hR0]
    have : Real.log R * (Real.log k / Real.log R) = Real.log k := by field_simp
    rw [this, Real.exp_log hk0]
  have hpow : ∀ m : ℕ, (((R : ℝ)⁻¹) ^ m) ^ (Real.log k / Real.log R) = ((k : ℝ)⁻¹) ^ m := by
    intro m
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
      Real.rpow_mul (by positivity), Real.inv_rpow hR0.le, hRs, Real.rpow_natCast]
  have hδ1 : |Real.ofDigits (liftDigit e i) - Real.ofDigits (liftDigit e i')| ≤ 1 := by
    have := Real.ofDigits_nonneg (liftDigit e i)
    have := Real.ofDigits_nonneg (liftDigit e i')
    have := Real.ofDigits_le_one (liftDigit e i)
    have := Real.ofDigits_le_one (liftDigit e i')
    rw [abs_le]
    constructor <;> linarith
  have hkinv : (k : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk1
  rcases (abs_nonneg (Real.ofDigits (liftDigit e i) - Real.ofDigits (liftDigit e i'))).eq_or_lt
    with h0 | hpos
  · rw [← h0, Real.zero_rpow hs.ne', mul_zero]
    by_contra! hne
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < |Real.ofDigits i -
      Real.ofDigits i'| / 3) hkinv
    have := abs_ofDigits_sub_le_of_liftDigit hk hkR e i i' n (by rw [← h0]; positivity)
    rw [← inv_pow] at this
    linarith
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hpos hδ1 (inv_pos.2 hR0)
      (inv_lt_one_of_one_lt₀ hR1)
    have h4 := abs_ofDigits_sub_le_of_liftDigit hk hkR e i i' n (by rwa [← inv_pow])
    calc |Real.ofDigits i - Real.ofDigits i'| ≤ 3 * ((k : ℝ) ^ n)⁻¹ := h4
      _ = 3 * k * ((k : ℝ)⁻¹) ^ (n + 1) := by
        rw [pow_succ, ← inv_pow]
        field_simp
      _ = 3 * k * (((R : ℝ)⁻¹) ^ (n + 1)) ^ (Real.log k / Real.log R) := by rw [hpow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn1.le hs.le)
        (by positivity)

/-- **Digit sets with at least `k` admissible digits after every word.** If after every finite
word `w` of base-`R` digits at least `k` digits are admissible, the set of numbers `0.ω₀ω₁…`
whose every digit is admissible after the preceding word has Hausdorff dimension at least
`log k / log R`. -/
theorem log_div_log_le_dimH_ofDigits_prefixRestricted {R k : ℕ}
    (D : List (Fin R) → Finset (Fin R)) (hD : ∀ w, k ≤ (D w).card) :
    ENNReal.ofReal (Real.log k / Real.log R) ≤
      dimH (Real.ofDigits '' {ω : ℕ → Fin R | ∀ n, ω n ∈ D (List.ofFn fun i : Fin n ↦ ω i)}) := by
  -- If `k ≤ 1` the left side is `0`.
  rcases lt_or_ge k 2 with hk | hk
  · have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
    have h1 : Real.log k ≤ 0 := by
      exact Real.log_nonpos (Nat.cast_nonneg k) hk1
    have h2 : Real.log k / Real.log R ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg h1 (Real.log_natCast_nonneg R)
    rw [ENNReal.ofReal_of_nonpos h2]
    exact zero_le
  have hkR : k ≤ R := (hD []).trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin R))
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hR1 : (1 : ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  have hs : 0 < Real.log k / Real.log R := div_pos (Real.log_pos hk1) (Real.log_pos hR1)
  have : NeZero k := ⟨by omega⟩
  obtain ⟨e, he⟩ : ∃ e : List (Fin R) → Fin k ↪o Fin R,
      ∀ w, e w = (D w).orderEmbOfCardLe (hD w) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : (ℕ → Fin k) → ℝ, ∀ i, x i = Real.ofDigits (liftDigit e i) :=
    ⟨_, fun _ ↦ rfl⟩
  have hinv : ∀ i, x (Function.invFun x (x i)) = x i := fun i ↦ Function.invFun_eq ⟨i, rfl⟩
  have hest : ∀ i i', |Real.ofDigits (Function.invFun x (x i)) -
      Real.ofDigits (Function.invFun x (x i'))| ≤
        3 * k * |x i - x i'| ^ (Real.log k / Real.log R) := by
    intro i i'
    have h := abs_ofDigits_sub_le_liftDigit_rpow hk hkR e (Function.invFun x (x i))
      (Function.invFun x (x i'))
    rwa [← hx, ← hx, hinv, hinv] at h
  -- The map `x i ↦ Real.ofDigits i` is Hölder on the range of `x` and its image contains `[0, 1)`.
  have hr : 0 < (Real.log k / Real.log R).toNNReal := Real.toNNReal_pos.2 hs
  have hhold : HolderOnWith (3 * k) (Real.log k / Real.log R).toNNReal
      (fun t ↦ Real.ofDigits (Function.invFun x t)) (Set.range x) := by
    rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hs.le]
    -- move the power and the constant inside `ENNReal.ofReal`
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs.le, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((hest i i').trans_eq (by simp))
  have himage : Set.Ico (0 : ℝ) 1 ⊆
      (fun t ↦ Real.ofDigits (Function.invFun x t)) '' Set.range x := by
    intro z hz
    refine ⟨x (Real.digits z k), ⟨_, rfl⟩, ?_⟩
    have h := abs_ofDigits_sub_le_liftDigit_rpow hk hkR e (Function.invFun x (x (Real.digits z k)))
      (Real.digits z k)
    rw [← hx, ← hx, hinv] at h
    -- the right side vanishes, so the two index sequences have the same value
    rw [sub_self, abs_zero, Real.zero_rpow hs.ne', mul_zero, abs_nonpos_iff, sub_eq_zero] at h
    -- the image map is a lambda applied to `x (digits z k)`; `change` beta-reduces it
    change Real.ofDigits (Function.invFun x (x (Real.digits z k))) = z
    rw [h]
    exact Real.ofDigits_digits (by omega) hz
  -- Compare dimensions.
  have h1 : dimH (Set.Ico (0 : ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior]
    · simp
    · rw [interior_Ico]
      exact ⟨1 / 2, by norm_num, by norm_num⟩
  have h3 : (1 : ℝ≥0∞) ≤ dimH (Set.range x) / ((Real.log k / Real.log R).toNNReal : ℝ≥0∞) :=
    h1.symm.le.trans ((dimH_mono himage).trans (hhold.dimH_image_le hr))
  have h4 : ((Real.log k / Real.log R).toNNReal : ℝ≥0∞) ≤ dimH (Set.range x) := by
    rwa [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hr.ne'))
      (Or.inl ENNReal.coe_ne_top), one_mul] at h3
  refine h4.trans (dimH_mono ?_)
  rintro _ ⟨i, rfl⟩
  refine ⟨liftDigit e i, fun n ↦ ?_, (hx i).symm⟩
  rw [← liftWord_eq_ofFn]
  -- `liftDigit` is not reducible for `rw [he]`, so unfold it by `change`
  change e (liftWord e i n) (i n) ∈ D (liftWord e i n)
  rw [he]
  exact Finset.orderEmbOfCardLe_mem _ _ _

end TauCeti
