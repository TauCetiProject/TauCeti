/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import TauCeti.Analysis.Matrix.DesignCol
public import TauCeti.Statistics.HighDimensional.ModelSelection.Penalized
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# The upper bound for sparse regression

Let `X` be a fixed `n × p` design and `f = Xβ`. For a set `m` of columns, `columnSpan X m` is
the span of the columns indexed by `m`, and the weight `subsetWeight p m = 2^{-|m|-1} C(p, |m|)⁻¹`
spreads the mass `2^{-k-1}` evenly over the `C(p, k)` subsets of size `k`. The weights sum to
`1 - 2^{-p-1} ≤ 1` and satisfy `log (1 / π_m) ≤ (|m| + 1) log 2 + |m| log (e p / |m|)`. With the
penalty `κ σ² (dim S_m + log (1 / π_m)) / n` of penalized model selection over all column
subsets, the oracle inequality at the support `m = supp β` gives the sparse regression upper
bound: the risk is at most `C σ² D log (e p / D)` when `β` has `D` nonzero coordinates.

## Main definitions

* `TauCeti.columnSpan X m`: the span of the columns of `X` indexed by `m`.
* `TauCeti.subsetWeight p m`: the model weight `2^{-|m|-1} C(p, |m|)⁻¹`.

## Main results

* `TauCeti.toEuclideanLin_mem_columnSpan`: `Xβ` lies in the span of the columns in the support
  of `β`.
* `TauCeti.finrank_columnSpan_le`: `dim (columnSpan X m) ≤ |m|`.
* `TauCeti.sum_subsetWeight`: `∑_m π_m = 1 - 2^{-p-1}`.
* `TauCeti.log_one_div_subsetWeight_le`: `log (1 / π_m) ≤ (|m| + 1) log 2 + |m| log (e p / |m|)`.
* `TauCeti.sparse_regression_upper`: the upper bound `C σ² D log (e p / D)` for the risk of
  penalized selection over column subsets.

## References

* C. Giraud, *Introduction to High-Dimensional Statistics*, 2nd ed., Chapman and Hall/CRC, 2021,
  (3.16), p. 67.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

namespace TauCeti

variable {n p : ℕ}

/-- The span of the columns of the design `X` indexed by `m`. -/
noncomputable def columnSpan (X : Matrix (Fin n) (Fin p) ℝ) (m : Finset (Fin p)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (X.designCol '' (m : Set (Fin p)))

theorem columnSpan_def (X : Matrix (Fin n) (Fin p) ℝ) (m : Finset (Fin p)) :
    columnSpan X m = Submodule.span ℝ (X.designCol '' (m : Set (Fin p))) :=
  (rfl)

@[simp]
theorem columnSpan_empty (X : Matrix (Fin n) (Fin p) ℝ) : columnSpan X ∅ = ⊥ := by
  simp [columnSpan_def]

theorem designCol_mem_columnSpan (X : Matrix (Fin n) (Fin p) ℝ) {m : Finset (Fin p)}
    {j : Fin p} (hj : j ∈ m) : X.designCol j ∈ columnSpan X m :=
  Submodule.subset_span ⟨j, hj, rfl⟩

theorem columnSpan_mono (X : Matrix (Fin n) (Fin p) ℝ) {m m' : Finset (Fin p)} (h : m ⊆ m') :
    columnSpan X m ≤ columnSpan X m' :=
  Submodule.span_mono (Set.image_mono (coe_subset.2 h))

/-- The column span has dimension at most the number of columns. -/
theorem finrank_columnSpan_le (X : Matrix (Fin n) (Fin p) ℝ) (m : Finset (Fin p)) :
    Module.finrank ℝ (columnSpan X m) ≤ m.card := by
  classical
  rw [columnSpan_def, ← coe_image]
  exact (finrank_span_finset_le_card _).trans card_image_le

/-- The image `Xβ` lies in the span of the columns indexed by any set containing the support of
`β`. -/
theorem toEuclideanLin_mem_columnSpan (X : Matrix (Fin n) (Fin p) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) {m : Finset (Fin p)} (hm : ∀ j ∉ m, β j = 0) :
    Matrix.toEuclideanLin X β ∈ columnSpan X m := by
  have hsum : Matrix.toEuclideanLin X β = ∑ j, β j • X.designCol j := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.designCol_apply, mul_comm]
  rw [hsum, ← sum_filter_add_sum_filter_not univ (· ∈ m)]
  refine add_mem (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
    (designCol_mem_columnSpan X (mem_filter.1 hj).2)) (Submodule.sum_mem _ fun j hj ↦ ?_)
  rw [hm j (mem_filter.1 hj).2, zero_smul]
  exact zero_mem _

/-- The model weight `π_m = 2^{-|m|-1} C(p, |m|)⁻¹` of a set `m` of columns: the mass `2^{-k-1}`
spread evenly over the subsets of size `k`. -/
noncomputable def subsetWeight (p : ℕ) (m : Finset (Fin p)) : ℝ :=
  (2 : ℝ)⁻¹ ^ (m.card + 1) / (p.choose m.card)

theorem subsetWeight_def (p : ℕ) (m : Finset (Fin p)) :
    subsetWeight p m = (2 : ℝ)⁻¹ ^ (m.card + 1) / (p.choose m.card) :=
  (rfl)

theorem subsetWeight_pos (m : Finset (Fin p)) : 0 < subsetWeight p m := by
  have : 0 < p.choose m.card := Nat.choose_pos (by simpa using m.card_le_univ)
  rw [subsetWeight_def]
  positivity

/-- The weights sum to `1 - 2^{-p-1}`. -/
theorem sum_subsetWeight (p : ℕ) :
    ∑ m : Finset (Fin p), subsetWeight p m = 1 - (2 : ℝ)⁻¹ ^ (p + 1) := by
  have hgeom (N : ℕ) : ∑ k ∈ range N, (2 : ℝ)⁻¹ ^ (k + 1) = 1 - (2 : ℝ)⁻¹ ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih]; ring
  have h := sum_powerset_apply_card (fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1) / (p.choose k))
    (x := (univ : Finset (Fin p)))
  rw [← hgeom]
  simp only [powerset_univ, card_univ, Fintype.card_fin] at h
  simp_rw [subsetWeight_def, h, nsmul_eq_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have : (p.choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hk))).ne'
  field_simp

/-- The weights are summable, with sum at most `1`. -/
theorem summable_subsetWeight_and_tsum_le_one (p : ℕ) :
    Summable (subsetWeight p) ∧ ∑' m, subsetWeight p m ≤ 1 := by
  refine ⟨.of_finite, ?_⟩
  rw [tsum_fintype, sum_subsetWeight]
  have : 0 ≤ (2 : ℝ)⁻¹ ^ (p + 1) := by positivity
  linarith

/-- `log (1 / π_m) ≤ (|m| + 1) log 2 + |m| log (e p / |m|)`. -/
theorem log_one_div_subsetWeight_le (m : Finset (Fin p)) :
    Real.log (1 / subsetWeight p m) ≤
      (m.card + 1) * Real.log 2 + m.card * Real.log (Real.exp 1 * p / m.card) := by
  have hk : m.card ≤ p := by simpa using m.card_le_univ
  have hC : (0 : ℝ) < p.choose m.card := by exact_mod_cast Nat.choose_pos hk
  rw [subsetWeight_def, one_div_div, inv_pow, div_inv_eq_mul, Real.log_mul hC.ne'
    (by positivity), Real.log_pow, add_comm]
  push_cast
  gcongr
  have hle : (p.choose m.card : ℝ) ≤ (Real.exp 1 / m.card * p) ^ m.card :=
    (single_le_sum (f := fun i ↦ (p.choose i : ℝ)) (fun _ _ ↦ by positivity)
      (self_mem_range_succ _)).trans (Real.sum_choose_le_exp_pow hk)
  rw [← Real.log_pow]
  refine Real.log_le_log hC (hle.trans_eq ?_)
  ring

/-- **The upper bound for sparse regression** (Giraud, (3.16), by the same argument): for every
`κ > 8` there is `C` such that penalized selection over all column subsets with the penalty
`κ σ² (dim S_m + log (1 / π_m)) / n` has risk at most `C σ² D log (e p / D)` at every `Xβ` with
`β` having exactly `D` nonzero coordinates. Here `C = 8 κ + 23`. -/
theorem sparse_regression_upper :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ > κ₀, ∃ C : ℝ, 0 < C ∧
      ∀ (n p D : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ)
        (mh : EuclideanSpace ℝ (Fin n) → Finset (Fin p)), 0 < n → 0 < σ → 1 ≤ D → D ≤ p →
        Measurable mh →
        (∀ Y m, penalizedCriterion (columnSpan X)
            (fun m ↦ κ * σ ^ 2 * (Module.finrank ℝ (columnSpan X m) +
              Real.log (1 / subsetWeight p m)) / n) Y (mh Y) ≤
          penalizedCriterion (columnSpan X)
            (fun m ↦ κ * σ ^ 2 * (Module.finrank ℝ (columnSpan X m) +
              Real.log (1 / subsetWeight p m)) / n) Y m) →
        ∀ β : EuclideanSpace ℝ (Fin p), hammingNorm (WithLp.ofLp β) = D →
          Integrable (fun ξ ↦
              ‖(columnSpan X (mh (Matrix.toEuclideanLin X β + σ • ξ))).starProjection
                (Matrix.toEuclideanLin X β + σ • ξ) - Matrix.toEuclideanLin X β‖ ^ 2)
            (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
          ∫ ξ, ‖(columnSpan X (mh (Matrix.toEuclideanLin X β + σ • ξ))).starProjection
              (Matrix.toEuclideanLin X β + σ • ξ) - Matrix.toEuclideanLin X β‖ ^ 2
            ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
            C * σ ^ 2 * D * Real.log (Real.exp 1 * p / D) := by
  refine ⟨8, by norm_num, fun κ hκ ↦ ⟨8 * κ + 23, by linarith, ?_⟩⟩
  intro n p D X σ mh hn hσ hD hDp hmh hsel β hβ
  classical
  set m : Finset (Fin p) := {j | β j ≠ 0}
  have hm : m.card = D := hβ
  set f := Matrix.toEuclideanLin X β
  have hf : (columnSpan X m).starProjection f = f :=
    Submodule.starProjection_eq_self_iff.2 (toEuclideanLin_mem_columnSpan X β fun j hj ↦ by
      simpa [m] using hj)
  obtain ⟨hsum, hsum1⟩ := summable_subsetWeight_and_tsum_le_one p
  obtain ⟨hint, hle⟩ := integrable_and_integral_norm_starProjection_sub_sq_le hn (columnSpan X)
    (subsetWeight p) _ f (κ := κ) hκ.le subsetWeight_pos hsum hsum1 (fun _ ↦ le_rfl) hmh hsel m
  refine ⟨hint, hle.trans ?_⟩
  -- Bound the penalty at the support by `4 κ σ² D log (e p / D)`.
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set L := Real.log (Real.exp 1 * p / D)
  have hp1 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hL : 1 ≤ L := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hDp) (Real.exp_pos 1).le
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hdim : (Module.finrank ℝ (columnSpan X m) : ℝ) ≤ D := by
    exact_mod_cast hm ▸ finrank_columnSpan_le X m
  have hlogπ := log_one_div_subsetWeight_le m
  rw [hm] at hlogπ
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpen : n * (κ * σ ^ 2 * (Module.finrank ℝ (columnSpan X m) +
      Real.log (1 / subsetWeight p m)) / n) ≤ 4 * κ * σ ^ 2 * D * L := by
    rw [mul_div_cancel₀ _ hnR]
    have hκ0 : 0 ≤ κ * σ ^ 2 := by positivity
    have : (Module.finrank ℝ (columnSpan X m) : ℝ) + Real.log (1 / subsetWeight p m) ≤
        4 * D * L := by nlinarith
    nlinarith
  have h23 : 16 * √2 ≤ 23 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hDL : 1 ≤ (D : ℝ) * L := one_le_mul_of_one_le_of_one_le hD1 hL
  rw [hf, sub_self, norm_zero]
  nlinarith [sq_nonneg σ, mul_nonneg (sq_nonneg σ) (by linarith : (0 : ℝ) ≤ D * L - 1)]

end TauCeti
