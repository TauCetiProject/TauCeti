/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Minimax.GaussianLocation
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# The minimax lower bound for isotonic regression

In isotonic regression one observes `Y i = θ i + ξ i`, `i < n`, with independent standard normal
errors and an unknown nondecreasing mean vector `θ`. Every estimator, randomized or not, has mean
squared error at least a constant times `n ^ (-2 / 3)` at some nondecreasing `θ` with values in
`[0, 1]`.

## Main results

* `TauCeti.rpow_div_le_minimaxRisk_isotonic`: over the nondecreasing vectors with values in
  `[0, 1]`, the minimax risk under the squared Euclidean distance is at least `n ^ (1 / 3) / 32`.
* `TauCeti.isotonic_minimax_lower`: for a universal `c > 0` and all `n`, every Markov kernel has
  worst mean squared error at least `c n ^ (-2 / 3)` over the nondecreasing `θ` with `|θ i| ≤ 1`.

## Implementation notes

The bound is Assouad's lemma on a cube of vectors that are constant on blocks. With `m` the integer
part of `n ^ (1 / 3)`, the vector of the vertex `w` of `{0, 1} ^ m` has the value `j / m` or
`(j + 1) / m` on the `j`-th block of `m ^ 2` indices, according to `w j`, and the value `1` after
the last block. The squared distance of two such vectors is the Hamming distance of the vertices.

## References

* R. J. Samworth and R. D. Shah, *Modern Statistical Methods and Theory*, Cambridge University
  Press, 2026, Example 8.9, pp. 231–232.

The use of constant blocks of length `m ^ 2` is adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), `CKSD/Nonparametric/IsotonicRegression.lean`
(`isotonicGaussianMinimaxRisk_lower_bound`), where the bound is proved for nonrandomized estimators.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti

/-! ### The cube of block-constant vectors -/

/-- The value on the `j`-th block at the vertex `w`: `j / m` or `(j + 1) / m` according to `w j` for
`j < m`, and `1` for `j ≥ m`. -/
private noncomputable def isotonicLevel {m : ℕ} (w : Fin m → Bool) (j : ℕ) : ℝ :=
  if h : j < m then (j + if w ⟨j, h⟩ then 1 else 0) / m else 1

private theorem isotonicLevel_of_le {m : ℕ} (w : Fin m → Bool) {j : ℕ} (h : m ≤ j) :
    isotonicLevel w j = 1 :=
  dite_eq_right h.not_gt

private theorem isotonicLevel_fin {m : ℕ} (w : Fin m → Bool) (j : Fin m) :
    isotonicLevel w j = (j + if w j then 1 else 0) / m :=
  dite_eq_left j.isLt

/-- The levels at the `j`-th block lie between `j / m` and `(j + 1) / m`. -/
private theorem isotonicLevel_mem_Icc {m : ℕ} (w : Fin m → Bool) (j : Fin m) :
    isotonicLevel w j ∈ Set.Icc ((j : ℝ) / m) ((j + 1 : ℕ) / m) := by
  rw [isotonicLevel_fin, Nat.cast_add_one]
  constructor <;> gcongr <;> split_ifs <;> norm_num

private theorem isotonicLevel_le_one {m : ℕ} (w : Fin m → Bool) (j : ℕ) :
    isotonicLevel w j ≤ 1 := by
  rcases lt_or_ge j m with h | h
  · exact (isotonicLevel_mem_Icc w ⟨j, h⟩).2.trans
      (div_le_one_of_le₀ (Nat.cast_le.2 (Nat.succ_le_of_lt h)) (Nat.cast_nonneg m))
  · exact (isotonicLevel_of_le w h).le

private theorem isotonicLevel_nonneg {m : ℕ} (w : Fin m → Bool) (j : ℕ) :
    0 ≤ isotonicLevel w j := by
  rcases lt_or_ge j m with h | h
  · exact le_trans (by positivity) (isotonicLevel_mem_Icc w ⟨j, h⟩).1
  · exact zero_le_one.trans_eq (isotonicLevel_of_le w h).symm

private theorem monotone_isotonicLevel {m : ℕ} (w : Fin m → Bool) :
    Monotone (isotonicLevel w) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  rcases lt_or_ge (j + 1) m with h | h
  · exact (isotonicLevel_mem_Icc w ⟨j, Nat.lt_of_succ_lt h⟩).2.trans
      (isotonicLevel_mem_Icc w ⟨j + 1, h⟩).1
  · exact (isotonicLevel_le_one w j).trans_eq (isotonicLevel_of_le w h).symm

/-- The squared distance of two block-constant vectors, with blocks of length `m ^ 2`, is the
Hamming distance of the vertices. -/
private theorem sum_isotonicLevel_sub_sq {n m : ℕ} (hmn : m ^ 3 ≤ n) (w w' : Fin m → Bool) :
    ∑ i : Fin n, (isotonicLevel w (i / m ^ 2) - isotonicLevel w' (i / m ^ 2)) ^ 2 =
      hammingDist w w' := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [isotonicLevel_of_le, Subsingleton.elim w w']
  have hm2 : 0 < m ^ 2 := by positivity
  set F : ℕ → ℝ := fun j ↦ (isotonicLevel w j - isotonicLevel w' j) ^ 2 with hF
  have hblock (j : ℕ) : ∑ i ∈ range (m ^ 2), F ((m ^ 2 * j + i) / m ^ 2) = m ^ 2 * F j := by
    rw [sum_congr rfl fun i hi ↦ by
      rw [Nat.mul_add_div hm2, Nat.div_eq_of_lt (mem_range.1 hi), add_zero], sum_const, card_range,
      nsmul_eq_mul, Nat.cast_pow]
  calc ∑ i : Fin n, F (i / m ^ 2)
    _ = ∑ i ∈ range (m ^ 2 * m), F (i / m ^ 2) := by
        rw [Fin.sum_univ_eq_sum_range fun i ↦ F (i / m ^ 2)]
        refine (sum_subset (range_subset_range.2 (by rwa [← pow_succ])) fun i _ hi ↦ ?_).symm
        -- Beyond the last block both vectors have the value `1`.
        have hi' : m ≤ i / m ^ 2 := by
          rw [Nat.le_div_iff_mul_le hm2, mul_comm]
          simpa using hi
        simp [hF, isotonicLevel_of_le _ hi']
    _ = ∑ j : Fin m, (m : ℝ) ^ 2 * F j := by
        rw [sum_range_mul_eq_sum_sum, Fin.sum_univ_eq_sum_range fun j ↦ (m : ℝ) ^ 2 * F j]
        exact sum_congr rfl fun j _ ↦ hblock j
    _ = ∑ j : Fin m, if w j ≠ w' j then 1 else 0 := by
        refine sum_congr rfl fun j _ ↦ ?_
        have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
        simp only [hF, isotonicLevel_fin, ← sub_div, add_sub_add_left_eq_sub, div_pow]
        rw [mul_div_cancel₀ _ (pow_ne_zero 2 hm')]
        cases w j <;> cases w' j <;> simp
    _ = hammingDist w w' := by rw [hammingDist, sum_boole]

/-! ### The lower bounds -/

/-- **Minimax lower bound for isotonic regression, Euclidean form.** For observations
`Y = f + ξ` with standard Gaussian noise `ξ` on `EuclideanSpace ℝ (Fin n)` and a mean `f` that is
nondecreasing with values in `[0, 1]`, the minimax risk under the squared distance loss is at least
`n ^ (1 / 3) / 32`. -/
theorem rpow_div_le_minimaxRisk_isotonic (n : ℕ) :
    ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / 32) ≤
      minimaxRisk
        (fun (f : {f : EuclideanSpace ℝ (Fin n) // Monotone f ∧ ∀ i, f i ∈ Set.Icc 0 1})
          (a : EuclideanSpace ℝ (Fin n)) ↦ ENNReal.ofReal (‖a - f.val‖ ^ 2))
        ((gaussianLocationKernel (EuclideanSpace ℝ (Fin n)) 1).comap Subtype.val
          measurable_subtypeVal) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set r : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow (Nat.one_le_cast.2 hn) (by norm_num)
  set m : ℕ := ⌊r⌋₊
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Nat.le_floor (by simpa using hr1))
  have hmr : r < m + 1 := Nat.lt_floor_add_one r
  have hmn : m ^ 3 ≤ n := by
    have h : (m : ℝ) ^ 3 ≤ r ^ 3 := by gcongr; exact Nat.floor_le (by positivity)
    rw [hr, ← Real.rpow_mul_natCast (Nat.cast_nonneg n), Nat.cast_ofNat,
      one_div_mul_cancel three_ne_zero, Real.rpow_one] at h
    exact_mod_cast h
  let θ (w : Fin m → Bool) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ isotonicLevel w (i / m ^ 2)
  have hθ (w w' : Fin m → Bool) : ‖θ w - θ w'‖ ^ 2 = hammingDist w w' := by
    rw [← sum_isotonicLevel_sub_sq hmn, EuclideanSpace.real_norm_sq_eq]
    simp only [θ, PiLp.sub_apply]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (minimaxRisk_gaussianLocationKernel_ge_of_assouad one_ne_zero (θ := θ) (c := 1) (α := 1 / 2)
      (fun w ↦ ⟨fun i j hij ↦ monotone_isotonicLevel w (Nat.div_le_div_right hij),
        fun i ↦ ⟨isotonicLevel_nonneg w _, isotonicLevel_le_one w _⟩⟩)
      (fun w w' ↦ by rw [hθ, one_mul]) fun w w' h ↦ by rw [hθ, h]; norm_num)
  have hsqrt : √((1 / 2 : ℝ) / 2) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) / 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc r / 32 ≤ 1 / 8 * m * (1 - √((1 / 2 : ℝ) / 2)) := by rw [hsqrt]; linarith
    _ ≤ _ := by rw [Fintype.card_fin]; gcongr; exact le_max_right _ _

/-- **Minimax lower bound for isotonic regression.** There is a universal `c > 0` such that for
independent observations `N(θ i, 1)`, `i < n`, every randomized estimator, that is every Markov
kernel `κ`, has worst mean squared error `n⁻¹ ∑ i, (y i - θ i) ^ 2` at least `c n ^ (-2 / 3)` over
the nondecreasing `θ` with `|θ i| ≤ 1`. For `n = 0` both sides are `0` by convention. -/
theorem isotonic_minimax_lower : ∃ c > 0, ∀ n : ℕ,
    ∀ κ : Kernel (Fin n → ℝ) (Fin n → ℝ), IsMarkovKernel κ →
      ENNReal.ofReal (c * (n : ℝ) ^ (-(2 : ℝ) / 3)) ≤
        ⨆ θ : {θ : Fin n → ℝ // Monotone θ ∧ ∀ i, |θ i| ≤ 1},
          ∫⁻ y, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, (y i - θ.val i) ^ 2)
            ∂(κ ∘ₘ Measure.pi fun i ↦ gaussianReal (θ.val i) 1) := by
  refine ⟨1 / 32, by norm_num, fun n κ hκ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpow : 1 / 32 * (n : ℝ) ^ (-(2 : ℝ) / 3) = (n : ℝ)⁻¹ * ((n : ℝ) ^ (1 / 3 : ℝ) / 32) := by
    rw [show -(2 : ℝ) / 3 = -1 + 1 / 3 by norm_num, Real.rpow_add hn0, Real.rpow_neg_one]
    ring
  have hninv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  simp_rw [hpow, ENNReal.ofReal_mul hninv, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ENNReal.mul_iSup]
  gcongr
  refine (rpow_div_le_minimaxRisk_isotonic n).trans
    ((minimaxRisk_gaussianLocationKernel_le_iSup_lintegral_pi 1 κ).trans (iSup_le fun θ ↦ ?_))
  refine le_iSup_of_le ⟨θ.val, θ.property.1, fun i ↦ ?_⟩ (by simp)
  exact abs_le.2 ⟨neg_one_lt_zero.le.trans (θ.property.2 i).1, (θ.property.2 i).2⟩

end TauCeti
