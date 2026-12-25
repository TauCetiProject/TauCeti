/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Values of power series with coefficients in `ℝ≥0∞`

A power series `f = ∑ aₙ Xⁿ` over `ℝ≥0∞` has a value `f(t) = ∑ₙ aₙ tⁿ` in `ℝ≥0∞` at every point `t`,
since every sum in `ℝ≥0∞` converges. This value is `PowerSeries.evalAt f t`. There is no convergence
hypothesis, and evaluation at `t` is multiplicative on all of `ℝ≥0∞⟦X⟧`. Generating functions with
nonnegative coefficients can thus be evaluated first and shown to be finite afterwards.

The main application is to infinite products. If `F` has constant coefficient one and
`F(X) = Z(r X) F(r X)` with `r < 1`, then `F(t) = ∏_{i ≥ 1} Z(rⁱ t)` at every `t`, and this
value is finite as soon as `Z(r t)` is. The corresponding statement for the coefficientwise topology
is `PowerSeries.WithPiTopology.hasProd_rescale_pow_of_nonneg`; it says nothing about values.

## Main results

* `PowerSeries.evalAt_mul_ennreal`: evaluation at a point of `ℝ≥0∞` is multiplicative.
* `PowerSeries.evalAt_mono` and `PowerSeries.evalAt_mono_right`: evaluation is monotone in the
  coefficients and in the point.
* `PowerSeries.hasProd_evalAt_of_eq_rescale_mul_rescale`: the infinite product for the values.
* `PowerSeries.evalAt_ne_top_of_eq_rescale_mul_rescale`: finiteness of the values.
-/

public section

open Finset Filter
open scoped ENNReal Topology

namespace PowerSeries

variable {f g : ℝ≥0∞⟦X⟧} {r t : ℝ≥0∞}

/-- Evaluation at a point of `ℝ≥0∞` is multiplicative, without any convergence hypothesis. -/
@[simp]
theorem evalAt_mul_ennreal (f g : ℝ≥0∞⟦X⟧) (t : ℝ≥0∞) :
    (f * g).evalAt t = f.evalAt t * g.evalAt t := by
  simp only [evalAt_def, smul_eq_mul, ENNReal.tsum_mul_tsum_eq_tsum_sum_antidiagonal]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_mul, sum_mul]
  exact sum_congr rfl fun p hp ↦ by rw [← mem_antidiagonal.mp hp, pow_add, mul_mul_mul_comm]

/-- Evaluation is monotone in the coefficients. -/
theorem evalAt_mono (h : ∀ n, coeff n f ≤ coeff n g) (t : ℝ≥0∞) : f.evalAt t ≤ g.evalAt t := by
  simp only [evalAt_def, smul_eq_mul]
  gcongr with n
  exact h n

/-- Evaluation is monotone in the point. -/
theorem evalAt_mono_right (f : ℝ≥0∞⟦X⟧) : Monotone (f.evalAt : ℝ≥0∞ → ℝ≥0∞) := fun s t h ↦ by
  simp only [evalAt_def, smul_eq_mul]
  gcongr

/-- The value of a power series is at least its constant coefficient. -/
theorem constantCoeff_le_evalAt (f : ℝ≥0∞⟦X⟧) (t : ℝ≥0∞) : constantCoeff f ≤ f.evalAt t := by
  simpa [evalAt_def] using le_tsum (fun n ↦ coeff n f • t ^ n) 0

/-- If the variable is multiplied by `r ≤ 1`, the part of the value coming from the nonconstant
terms is multiplied by at most `r`. -/
theorem evalAt_mul_le_add (f : ℝ≥0∞⟦X⟧) (hr : r ≤ 1) (t : ℝ≥0∞) :
    f.evalAt (r * t) ≤ constantCoeff f + r * f.evalAt t := by
  have hterm (n : ℕ) : coeff (n + 1) f • (r * t) ^ (n + 1) ≤ r * coeff (n + 1) f • t ^ (n + 1) := by
    rw [smul_eq_mul, smul_eq_mul, mul_pow, mul_left_comm]
    gcongr
    exact pow_le_of_le_one zero_le hr n.succ_ne_zero
  rw [evalAt_def, evalAt_def, tsum_eq_zero_add' CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  exact add_le_add (by simp) <| (tsum_le_tsum hterm).trans <|
    tsum_comp_le_tsum_of_injective (add_left_injective 1) fun n ↦ r * coeff n f • t ^ n

/-- The value of a power series is the supremum of the values of its truncations. -/
theorem evalAt_eq_iSup_trunc (f : ℝ≥0∞⟦X⟧) (t : ℝ≥0∞) :
    f.evalAt t = ⨆ n, (trunc n f : ℝ≥0∞⟦X⟧).evalAt t := by
  rw [evalAt_def, ENNReal.tsum_eq_iSup_nat]
  refine iSup_congr fun n ↦ ?_
  rw [evalAt_def, tsum_eq_sum (s := range n) fun m hm ↦ ?_]
  · exact sum_congr rfl fun m hm ↦ by
      rw [Polynomial.coeff_coe, coeff_trunc, ite_eq_left (mem_range.mp hm)]
  · rw [Polynomial.coeff_coe, coeff_trunc, ite_eq_right (by simpa using hm), zero_smul]

section Product

variable {F Z : ℝ≥0∞⟦X⟧}

/-- The scaling equation `F(X) = Z(r X) F(r X)` bounds the truncations of `F`. -/
private theorem evalAt_trunc_le (h : F = rescale r Z * rescale r F) (n N : ℕ) (t : ℝ≥0∞) :
    (trunc n F : ℝ≥0∞⟦X⟧).evalAt t ≤ (∏ i ∈ range N, Z.evalAt (r ^ (i + 1) * t)) *
      (trunc n F : ℝ≥0∞⟦X⟧).evalAt (r ^ N * t) := by
  have hstep (s : ℝ≥0∞) : (trunc n F : ℝ≥0∞⟦X⟧).evalAt s ≤
      Z.evalAt (r * s) * (trunc n F : ℝ≥0∞⟦X⟧).evalAt (r * s) := by
    rw [← smul_eq_mul r s, ← evalAt_rescale, ← evalAt_rescale, ← evalAt_mul_ennreal]
    refine evalAt_mono (fun m ↦ ?_) s
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hm
    · nth_rw 1 [h]
      rw [coeff_mul, coeff_mul]
      refine sum_le_sum fun p hp ↦ le_of_eq ?_
      simp only [coeff_rescale, Polynomial.coeff_coe, coeff_trunc,
        ite_eq_left (((Nat.le_add_left _ _).trans_eq (mem_antidiagonal.mp hp)).trans_lt hm)]
    · exact zero_le
  induction N with
  | zero => simp
  | succ N ih =>
    refine ih.trans ?_
    rw [prod_range_succ, mul_assoc]
    gcongr
    simpa only [pow_succ', mul_assoc] using hstep (r ^ N * t)

private theorem coeff_trunc_ne_top (hfin : ∀ n, coeff n F ≠ ∞) (n m : ℕ) :
    (trunc n F).coeff m ≠ ∞ := by
  rw [coeff_trunc]
  split_ifs
  exacts [hfin m, ENNReal.zero_ne_top]

/-- The scaling equation bounds a finite value of `F` by the partial products: the truncations of
`F` are at most `b * (1 + rᴺ C)`, with `C` finite. -/
private theorem evalAt_le_of_prod_le_of_ne_top (hr : r < 1) (hF : constantCoeff F = 1)
    (hfin : ∀ n, coeff n F ≠ ∞) (h : F = rescale r Z * rescale r F) (ht : t ≠ ∞) {b : ℝ≥0∞}
    (hb : ∀ N, ∏ i ∈ range N, Z.evalAt (r ^ (i + 1) * t) ≤ b) : F.evalAt t ≤ b := by
  rw [evalAt_eq_iSup_trunc]
  refine iSup_le fun n ↦ ?_
  set C := (trunc n F : ℝ≥0∞⟦X⟧).evalAt t with hC
  have hCtop : C ≠ ∞ := by
    rw [hC, evalAt_coe, Polynomial.aeval_eq_sum_range]
    exact ENNReal.sum_ne_top.mpr fun m _ ↦
      ENNReal.mul_ne_top (coeff_trunc_ne_top hfin n m) (ENNReal.pow_ne_top ht)
  have hle (N : ℕ) : C ≤ b * (1 + r ^ N * C) := by
    refine (evalAt_trunc_le h n N t).trans ?_
    gcongr
    · exact hb N
    · refine (evalAt_mul_le_add _ (pow_le_one₀ zero_le hr.le) t).trans ?_
      gcongr
      rw [← hF, ← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_trunc]
      split_ifs <;> simp
  refine ge_of_tendsto' (f := fun N : ℕ ↦ b * (1 + r ^ N * C)) (x := atTop) ?_ hle
  have hlim : Tendsto (fun N : ℕ ↦ 1 + r ^ N * C) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr) (.inr hCtop))
  simpa using ENNReal.Tendsto.const_mul hlim (.inl one_ne_zero)

/-- The scaling equation bounds the values of `F` by the partial products. At `t = ∞` the
truncations of `F` are limits of their values at natural numbers. -/
private theorem evalAt_le_of_prod_le (hr : r < 1) (hF : constantCoeff F = 1)
    (hfin : ∀ n, coeff n F ≠ ∞) (h : F = rescale r Z * rescale r F) {b : ℝ≥0∞}
    (hb : ∀ N, ∏ i ∈ range N, Z.evalAt (r ^ (i + 1) * t) ≤ b) : F.evalAt t ≤ b := by
  rcases ne_or_eq t ∞ with ht | rfl
  · exact evalAt_le_of_prod_le_of_ne_top hr hF hfin h ht hb
  rw [evalAt_eq_iSup_trunc]
  refine iSup_le fun n ↦ le_of_tendsto'
    (f := fun m : ℕ ↦ (trunc n F : ℝ≥0∞⟦X⟧).evalAt (m : ℝ≥0∞)) (x := atTop) ?_ fun m ↦ ?_
  · simp only [evalAt_coe, Polynomial.aeval_eq_sum_range, smul_eq_mul]
    exact tendsto_finsetSum _ fun i _ ↦ ENNReal.Tendsto.const_mul
      (((ENNReal.continuous_pow i).tendsto ∞).comp ENNReal.tendsto_nat_nhds_top)
      (.inr (coeff_trunc_ne_top hfin n i))
  · refine ((le_iSup _ n).trans_eq (evalAt_eq_iSup_trunc F m).symm).trans <|
      evalAt_le_of_prod_le_of_ne_top hr hF hfin h (ENNReal.natCast_ne_top m) fun N ↦
        (prod_le_prod fun i _ ↦ evalAt_mono_right Z ?_).trans (hb N)
    gcongr
    exact le_top

/-- **Values of an infinite product from a scaling equation.** If `F` has constant coefficient one
and finite coefficients, and `F(X) = Z(r X) F(r X)` with `r < 1`, then `F(t) = ∏_{i ≥ 1} Z(rⁱ t)` at
every `t`. Both sides may be infinite. -/
theorem hasProd_evalAt_of_eq_rescale_mul_rescale (hr : r < 1) (hF : constantCoeff F = 1)
    (hfin : ∀ n, coeff n F ≠ ∞) (h : F = rescale r Z * rescale r F) (t : ℝ≥0∞) :
    HasProd (fun i : ℕ ↦ Z.evalAt (r ^ (i + 1) * t)) (F.evalAt t) := by
  have hZ : constantCoeff Z = 1 := by simpa [hF] using (congrArg constantCoeff h).symm
  have hone (i : ℕ) : 1 ≤ Z.evalAt (r ^ (i + 1) * t) := hZ ▸ constantCoeff_le_evalAt Z _
  refine hasProd_of_isLUB_of_one_le _ hone ⟨?_, fun b hb ↦ ?_⟩
  · -- A partial product is a factor of `F(t)`, with a cofactor `F(rᴺ t) ≥ 1`.
    rintro - ⟨s, rfl⟩
    obtain ⟨N, hN⟩ := s.exists_nat_subset_range
    have hprod (N : ℕ) : F.evalAt t =
        (∏ i ∈ range N, Z.evalAt (r ^ (i + 1) * t)) * F.evalAt (r ^ N * t) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [ih, prod_range_succ, mul_assoc]
        nth_rw 1 [h]
        rw [evalAt_mul_ennreal, evalAt_rescale, evalAt_rescale, smul_eq_mul, pow_succ', mul_assoc]
    calc ∏ i ∈ s, Z.evalAt (r ^ (i + 1) * t)
        ≤ ∏ i ∈ range N, Z.evalAt (r ^ (i + 1) * t) := prod_mono_set_of_one_le hone hN
      _ ≤ F.evalAt t := by
        rw [hprod N]
        exact le_mul_of_one_le_right' (hF ▸ constantCoeff_le_evalAt F _)
  · exact evalAt_le_of_prod_le hr hF hfin h fun N ↦ hb ⟨range N, rfl⟩

/-- **Finiteness of the infinite product.** If `F` has constant coefficient one and finite
coefficients, and `F(X) = Z(r X) F(r X)` with `r < 1`, then `F(t)` is finite as soon as `Z(r t)`
is. -/
theorem evalAt_ne_top_of_eq_rescale_mul_rescale (hr : r < 1) (hF : constantCoeff F = 1)
    (hfin : ∀ n, coeff n F ≠ ∞) (h : F = rescale r Z * rescale r F)
    (hZt : Z.evalAt (r * t) ≠ ∞) : F.evalAt t ≠ ∞ := by
  have hZ : constantCoeff Z = 1 := by simpa [hF] using (congrArg constantCoeff h).symm
  lift r to NNReal using hr.ne_top
  lift Z.evalAt (r * t) to NNReal using hZt with K hK
  have hr' : (r : ℝ) < 1 := by exact_mod_cast hr
  -- The factor at `i` is at most `1 + rⁱ K`, so the partial products are at most
  -- `exp (K / (1 - r))`.
  have hfactor (i : ℕ) : Z.evalAt ((r : ℝ≥0∞) ^ (i + 1) * t) ≤
      ENNReal.ofReal (1 + (r : ℝ) ^ i * K) := by
    rw [pow_succ, mul_assoc]
    refine (evalAt_mul_le_add Z (pow_le_one₀ zero_le hr.le) _).trans (le_of_eq ?_)
    rw [hZ, ← hK, ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow r.coe_nonneg]
    simp
  have hsum := (summable_geometric_of_lt_one r.coe_nonneg hr').mul_right (K : ℝ)
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := Real.exp (∑' i : ℕ, (r : ℝ) ^ i * K)))
    (le_of_tendsto' (hasProd_evalAt_of_eq_rescale_mul_rescale hr hF hfin h t) fun s ↦ ?_)
  refine (prod_le_prod fun i _ ↦ hfactor i).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity]
  exact ENNReal.ofReal_le_ofReal ((Real.prod_one_add_le_exp_sum s fun i ↦ by positivity).trans
    (Real.exp_le_exp.mpr (hsum.sum_le_tsum s fun i _ ↦ by positivity)))

end Product

end PowerSeries
