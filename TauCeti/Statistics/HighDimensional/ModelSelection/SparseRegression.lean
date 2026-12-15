/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import TauCeti.Analysis.Matrix.DesignCol
public import TauCeti.Statistics.HighDimensional.ModelSelection.Penalized

/-!
# The upper bound for sparse regression

Let `X` be a fixed `n × p` design and `f = Xβ`. For a set `m` of columns, `X.columnSpan m` is
the span of the columns indexed by `m`, and the weight `p.subsetWeight m = 2^{-|m|-1} C(p, |m|)⁻¹`
spreads the mass `2^{-k-1}` evenly over the `C(p, k)` subsets of size `k`. The weights sum to
`1 - 2^{-p-1} ≤ 1` and satisfy `log (1 / π_m) ≤ (|m| + 1) log 2 + |m| log (e p / |m|)`. With the
penalty `κ σ² (dim S_m + log (1 / π_m)) / n` of penalized model selection over all column
subsets, the oracle inequality at the support `m = supp β` gives the sparse regression upper
bound: the risk is at most `C σ² D log (e p / D)` when `β` has `D ≥ 1` nonzero coordinates. The
column span `Matrix.columnSpan` and its API live in `TauCeti.Analysis.Matrix.DesignCol`.

## Main definitions

* `Nat.subsetWeight p m`: the model weight `2^{-|m|-1} C(p, |m|)⁻¹`.

## Main results

* `Nat.sum_subsetWeight`: `∑_m π_m = 1 - 2^{-p-1}`.
* `Finset.log_one_div_subsetWeight_le`: `log (1 / π_m) ≤ (|m| + 1) log 2 + |m| log (e p / |m|)`.
* `TauCeti.integrable_and_integral_norm_starProjection_columnSpan_sub_sq_le`: the explicit upper
  bound `(8 κ + 23) σ² D log (e p / D)` for `8 ≤ κ`.
* `TauCeti.sparse_regression_upper`: the upper bound `C σ² D log (e p / D)` for the risk of
  penalized selection over column subsets.

## References

* C. Giraud, *Introduction to High-Dimensional Statistics*, 2nd ed., Chapman and Hall/CRC, 2021,
  (3.16), p. 67.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

namespace Nat

/-- The model weight `π_m = 2^{-|m|-1} C(p, |m|)⁻¹` of a set `m` of columns: the mass `2^{-k-1}`
spread evenly over the subsets of size `k`. -/
noncomputable def subsetWeight (p : ℕ) (m : Finset (Fin p)) : ℝ :=
  (2 : ℝ)⁻¹ ^ (m.card + 1) / (p.choose m.card)

theorem subsetWeight_def (p : ℕ) (m : Finset (Fin p)) :
    p.subsetWeight m = (2 : ℝ)⁻¹ ^ (m.card + 1) / (p.choose m.card) :=
  (rfl)

/-- The weights sum to `1 - 2^{-p-1}`. -/
theorem sum_subsetWeight (p : ℕ) :
    ∑ m : Finset (Fin p), p.subsetWeight m = 1 - (2 : ℝ)⁻¹ ^ (p + 1) := by
  have hgeom (N : ℕ) : ∑ k ∈ range N, (2 : ℝ)⁻¹ ^ (k + 1) = 1 - (2 : ℝ)⁻¹ ^ N := by
    simp_rw [pow_succ]
    rw [← sum_mul]
    have hhalf : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
    simpa only [hhalf] using geom_sum_mul_neg (2 : ℝ)⁻¹ N
  have h := sum_powerset_apply_card (fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1) / (p.choose k))
    (x := (univ : Finset (Fin p)))
  rw [← hgeom]
  simp only [powerset_univ, Finset.card_univ, Fintype.card_fin] at h
  simp_rw [subsetWeight_def, h, nsmul_eq_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have : (p.choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hk))).ne'
  field_simp

/-- The weights are summable, with sum at most `1`. -/
theorem summable_subsetWeight_and_tsum_le_one (p : ℕ) :
    Summable p.subsetWeight ∧ ∑' m, p.subsetWeight m ≤ 1 := by
  refine ⟨.of_finite, ?_⟩
  rw [tsum_fintype, sum_subsetWeight]
  have : 0 ≤ (2 : ℝ)⁻¹ ^ (p + 1) := by positivity
  linarith

end Nat

namespace Finset

variable {p : ℕ}

theorem subsetWeight_pos (m : Finset (Fin p)) : 0 < p.subsetWeight m := by
  have : 0 < p.choose m.card := Nat.choose_pos (by simpa using m.card_le_univ)
  rw [Nat.subsetWeight_def]
  positivity

/-- `log (1 / π_m) ≤ (|m| + 1) log 2 + |m| log (e p / |m|)`. -/
theorem log_one_div_subsetWeight_le (m : Finset (Fin p)) :
    Real.log (1 / p.subsetWeight m) ≤
      (m.card + 1) * Real.log 2 + m.card * Real.log (Real.exp 1 * p / m.card) := by
  have hk : m.card ≤ p := by simpa using m.card_le_univ
  have hC : (0 : ℝ) < p.choose m.card := by exact_mod_cast Nat.choose_pos hk
  rw [Nat.subsetWeight_def, one_div_div, inv_pow, div_inv_eq_mul, Real.log_mul hC.ne'
    (by positivity), Real.log_pow, add_comm]
  push_cast
  gcongr
  have hle : (p.choose m.card : ℝ) ≤ (Real.exp 1 / m.card * p) ^ m.card :=
    (single_le_sum (f := fun i ↦ (p.choose i : ℝ)) (fun _ _ ↦ by positivity)
      (self_mem_range_succ _)).trans (Real.sum_choose_le_exp_pow hk)
  rw [← Real.log_pow]
  refine Real.log_le_log hC (hle.trans_eq ?_)
  ring

end Finset

namespace TauCeti

variable {n p : ℕ}

/-- **The explicit upper bound for sparse regression**: for `8 ≤ κ`, penalized selection over all
column subsets with the penalty `κ σ² (dim S_m + log (1 / π_m)) / n` has integrable squared error,
with risk at most `(8 κ + 23) σ² D log (e p / D)` at `Xβ` when `β` has exactly `D ≥ 1` nonzero
coordinates. The noise scale `σ` is an arbitrary real number. -/
theorem integrable_and_integral_norm_starProjection_columnSpan_sub_sq_le
    (X : Matrix (Fin n) (Fin p) ℝ) {κ σ : ℝ} (hκ : 8 ≤ κ)
    {mh : EuclideanSpace ℝ (Fin n) → Finset (Fin p)} (hmh : Measurable mh)
    (hsel : ∀ Y m, penalizedCriterion X.columnSpan
        (fun m ↦ κ * σ ^ 2 * (Module.finrank ℝ (X.columnSpan m) +
          Real.log (1 / p.subsetWeight m)) / n) Y (mh Y) ≤
      penalizedCriterion X.columnSpan
        (fun m ↦ κ * σ ^ 2 * (Module.finrank ℝ (X.columnSpan m) +
          Real.log (1 / p.subsetWeight m)) / n) Y m)
    (β : EuclideanSpace ℝ (Fin p)) {D : ℕ} (hD : 1 ≤ D) (hβ : hammingNorm (WithLp.ofLp β) = D) :
    Integrable (fun ξ ↦
        ‖(X.columnSpan (mh (Matrix.toEuclideanLin X β + σ • ξ))).starProjection
          (Matrix.toEuclideanLin X β + σ • ξ) - Matrix.toEuclideanLin X β‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
    ∫ ξ, ‖(X.columnSpan (mh (Matrix.toEuclideanLin X β + σ • ξ))).starProjection
        (Matrix.toEuclideanLin X β + σ • ξ) - Matrix.toEuclideanLin X β‖ ^ 2
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      (8 * κ + 23) * σ ^ 2 * D * Real.log (Real.exp 1 * p / D) := by
  classical
  set m : Finset (Fin p) := {j | β j ≠ 0}
  have hm : m.card = D := hβ
  have hDp : D ≤ p := by simpa [← hβ] using hammingNorm_le_card_fintype (x := WithLp.ofLp β)
  set f := Matrix.toEuclideanLin X β
  have hf : (X.columnSpan m).starProjection f = f :=
    Submodule.starProjection_eq_self_iff.2 (X.toEuclideanLin_mem_columnSpan β fun j hj ↦ by
      simpa [m] using hj)
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set L := Real.log (Real.exp 1 * p / D)
  have hp1 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hL : 1 ≤ L := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hDp) (Real.exp_pos 1).le
  -- Without observations the squared error vanishes.
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · have hR : 0 ≤ (8 * κ + 23) * σ ^ 2 * D * L := by
      have : 0 ≤ 8 * κ + 23 := by linarith
      positivity
    simpa [Subsingleton.elim _ (0 : EuclideanSpace ℝ (Fin 0))] using hR
  obtain ⟨hsum, hsum1⟩ := Nat.summable_subsetWeight_and_tsum_le_one p
  obtain ⟨hint, hle⟩ := integrable_and_integral_norm_starProjection_sub_sq_le hn X.columnSpan
    p.subsetWeight _ f (κ := κ) hκ Finset.subsetWeight_pos hsum hsum1 (fun _ ↦ le_rfl) hmh hsel m
  refine ⟨hint, hle.trans ?_⟩
  -- Bound the penalty at the support by `4 κ σ² D log (e p / D)`.
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hdim : (Module.finrank ℝ (X.columnSpan m) : ℝ) ≤ D := by
    exact_mod_cast hm ▸ X.finrank_columnSpan_le m
  have hlogπ := m.log_one_div_subsetWeight_le
  rw [hm] at hlogπ
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpen : n * (κ * σ ^ 2 * (Module.finrank ℝ (X.columnSpan m) +
      Real.log (1 / p.subsetWeight m)) / n) ≤ 4 * κ * σ ^ 2 * D * L := by
    rw [mul_div_cancel₀ _ hnR]
    have hκ0 : 0 ≤ κ * σ ^ 2 := mul_nonneg (by linarith) (sq_nonneg σ)
    have : (Module.finrank ℝ (X.columnSpan m) : ℝ) + Real.log (1 / p.subsetWeight m) ≤
        4 * D * L := by nlinarith
    nlinarith
  have h23 : 16 * √2 ≤ 23 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hDL : 1 ≤ (D : ℝ) * L := one_le_mul_of_one_le_of_one_le hD1 hL
  rw [hf, sub_self, norm_zero]
  nlinarith [sq_nonneg σ, mul_nonneg (sq_nonneg σ) (by linarith : (0 : ℝ) ≤ D * L - 1)]

/-- **The upper bound for sparse regression** (Giraud, (3.16), by the same argument): for every
`κ > 8` there is `C` such that penalized selection over all column subsets with the penalty
`κ σ² (dim S_m + log (1 / π_m)) / n` has risk at most `C σ² D log (e p / D)` at every `Xβ` with
`β` having exactly `D` nonzero coordinates, for every `D ≥ 1` (so `1 ≤ D ≤ p`). Here
`C = 8 κ + 23`; see `integrable_and_integral_norm_starProjection_columnSpan_sub_sq_le`. -/
theorem sparse_regression_upper :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ > κ₀, ∃ C : ℝ, 0 < C ∧
      ∀ (n p D : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ)
        (mh : EuclideanSpace ℝ (Fin n) → Finset (Fin p)), 1 ≤ D → Measurable mh →
        (∀ Y m, penalizedCriterion X.columnSpan
            (fun m ↦ κ * σ ^ 2 * (Module.finrank ℝ (X.columnSpan m) +
              Real.log (1 / p.subsetWeight m)) / n) Y (mh Y) ≤
          penalizedCriterion X.columnSpan
            (fun m ↦ κ * σ ^ 2 * (Module.finrank ℝ (X.columnSpan m) +
              Real.log (1 / p.subsetWeight m)) / n) Y m) →
        ∀ β : EuclideanSpace ℝ (Fin p), hammingNorm (WithLp.ofLp β) = D →
          Integrable (fun ξ ↦
              ‖(X.columnSpan (mh (Matrix.toEuclideanLin X β + σ • ξ))).starProjection
                (Matrix.toEuclideanLin X β + σ • ξ) - Matrix.toEuclideanLin X β‖ ^ 2)
            (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
          ∫ ξ, ‖(X.columnSpan (mh (Matrix.toEuclideanLin X β + σ • ξ))).starProjection
              (Matrix.toEuclideanLin X β + σ • ξ) - Matrix.toEuclideanLin X β‖ ^ 2
            ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
            C * σ ^ 2 * D * Real.log (Real.exp 1 * p / D) :=
  ⟨8, by norm_num, fun κ hκ ↦ ⟨8 * κ + 23, by linarith,
    fun _ _ _ X _ _ hD hmh hsel β hβ ↦
      integrable_and_integral_norm_starProjection_columnSpan_sub_sq_le X hκ.le hmh hsel β hD hβ⟩⟩

end TauCeti
