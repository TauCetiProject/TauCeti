/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Probability.Moments.Sample.Variance
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Algebra.BigOperators.Finset.SquaredDeviation
import TauCeti.Analysis.SpecificLimits.Cesaro.Basic
import TauCeti.Topology.Order.PartialSups

/-!
# The delete-one jackknife variance

For a sample `x : Fin n → E` in a real vector space with sample mean `M = n⁻¹ ∑ⱼ x j`, the
*delete-one mean* `Mᵢ = (n - 1)⁻¹ ∑_{j ≠ i} x j` is the mean of the sample with the `i`th
observation deleted, and for a real statistic `g (M)` of the sample mean the *jackknife variance*
is

`jackknifeVariance g x = ((n - 1)/n) ∑ᵢ (g(Mᵢ) - n⁻¹ ∑ⱼ g(Mⱼ))²`.

For `n ≥ 2` the delete-one means satisfy `Mᵢ - M = (M - xᵢ)/(n - 1)` and average to `M`; at
`n = 1` the delete-one mean is `0⁻¹ · 0 = 0` and the jackknife variance is `0`. For `g = id` on
`ℝ` the jackknife variance is `s²/n`, with `s²` the sample variance.

The main result is the strong consistency of the jackknife variance of a smooth function of
means: for an i.i.d. sequence `X` in a real Banach space with law `P`, `∫ ‖x‖² dP < ∞` and
mean `m`, and `g` differentiable near `m` with derivative `Dg` continuous at `m`, almost surely
`n · jackknifeVariance g (X₀, …, X_{n-1}) → Var[Dg(m) X]`. No condition `Dg(m) ≠ 0` is needed;
when `Dg(m) = 0` the limit is `0`. The proof first establishes the deterministic statement
for a sequence whose sample means, mean squared norms and sample variances along `Dg(m)`
converge: the delete-one means are within `(‖M‖ + maxᵢ ‖xᵢ‖)/(n - 1)` of `M`, which is `o(1)`,
and the mean value inequality replaces `g(Mᵢ) - g(M)` by `Dg(m)(Mᵢ - M)` with a uniformly
small relative error.

## Main definitions

* `TauCeti.deleteOneMean x i`: the mean of the sample with the `i`th observation deleted.
* `TauCeti.jackknifeVariance g x`: the delete-one jackknife variance of `g (M)`.

## Main results

* `TauCeti.deleteOneMean_sub_finiteMean`: `Mᵢ - M = (n - 1)⁻¹ (M - xᵢ)` for `n ≥ 2`.
* `TauCeti.finiteMean_deleteOneMean`: the delete-one means average to `M` for `n ≠ 1`.
* `TauCeti.jackknifeVariance_id`: for `g = id` on `ℝ` the jackknife variance is `s²/n`.
* `TauCeti.tendsto_mul_jackknifeVariance_of_tendsto`: the deterministic consistency statement.
* `TauCeti.tendsto_mul_jackknifeVariance`: strong consistency of the jackknife variance.

## References

* J. Shao and D. Tu, *The Jackknife and Bootstrap*, Springer, 1995, Theorem 2.1, p. 25.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace TauCeti

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- The *delete-one mean* `(n - 1)⁻¹ ∑_{j ≠ i} x j` of a sample `x : Fin n → E`: the mean of the
sample with the `i`th observation deleted. For `n = 1` it is `0⁻¹ • 0 = 0`. -/
def deleteOneMean (x : Fin n → E) (i : Fin n) : E :=
  ((n : ℝ) - 1)⁻¹ • ∑ j ∈ univ.erase i, x j

/-- The defining formula of `TauCeti.deleteOneMean`. -/
theorem deleteOneMean_def (x : Fin n → E) (i : Fin n) :
    deleteOneMean x i = ((n : ℝ) - 1)⁻¹ • ∑ j ∈ univ.erase i, x j :=
  (rfl)

/-- The delete-one mean of a sample of size one is `0`. -/
@[simp]
theorem deleteOneMean_of_fin_one (x : Fin 1 → E) (i : Fin 1) : deleteOneMean x i = 0 := by
  simp [deleteOneMean_def]

/-- For `n ≥ 2`, the delete-one mean `Mᵢ` differs from the sample mean `M` by
`(n - 1)⁻¹ (M - xᵢ)`. -/
theorem deleteOneMean_sub_finiteMean (hn : 2 ≤ n) (x : Fin n → E) (i : Fin n) :
    deleteOneMean x i - finiteMean ℝ x = ((n : ℝ) - 1)⁻¹ • (finiteMean ℝ x - x i) := by
  have hn' : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : n ≠ 1))
  rw [deleteOneMean_def, sum_erase_eq_sub (mem_univ i), sum_eq_card_smul_finiteMean (R := ℝ),
    Fintype.card_fin]
  match_scalars <;> field

/-- For `n ≠ 1`, the delete-one means average to the sample mean. -/
theorem finiteMean_deleteOneMean (hn : n ≠ 1) (x : Fin n → E) :
    finiteMean ℝ (deleteOneMean x) = finiteMean ℝ x := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 0 := by omega
    simp
  have h0 : ∑ i, (finiteMean ℝ x - x i) = 0 := by
    rw [← neg_eq_zero, ← sum_neg_distrib]
    simpa only [neg_sub] using sum_sub_finiteMean (R := ℝ) x
  have hsum : ∑ i, deleteOneMean x i = ∑ _i : Fin n, finiteMean ℝ x := by
    rw [← sub_eq_zero, ← sum_sub_distrib]
    simp_rw [deleteOneMean_sub_finiteMean h, ← smul_sum, h0, smul_zero]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [finiteMean_eq_inv_smul_sum, hsum, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn0, one_smul]

/-- The *delete-one jackknife variance* `((n - 1)/n) ∑ᵢ (g(Mᵢ) - n⁻¹ ∑ⱼ g(Mⱼ))²` of the
statistic `g (M)`, where `Mᵢ = deleteOneMean x i`. It is `0` for `n ≤ 1`. -/
def jackknifeVariance (g : E → ℝ) (x : Fin n → E) : ℝ :=
  ((n : ℝ) - 1) / n *
    ∑ i, (g (deleteOneMean x i) - (n : ℝ)⁻¹ * ∑ j, g (deleteOneMean x j)) ^ 2

/-- The defining formula of `TauCeti.jackknifeVariance`. -/
theorem jackknifeVariance_def (g : E → ℝ) (x : Fin n → E) :
    jackknifeVariance g x = ((n : ℝ) - 1) / n *
      ∑ i, (g (deleteOneMean x i) - (n : ℝ)⁻¹ * ∑ j, g (deleteOneMean x j)) ^ 2 :=
  (rfl)

/-- The jackknife variance of a constant statistic is `0`. -/
@[simp]
theorem jackknifeVariance_const (c : ℝ) (x : Fin n → E) :
    jackknifeVariance (fun _ ↦ c) x = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [jackknifeVariance_def]
  simp [jackknifeVariance_def, show (n : ℝ) ≠ 0 by exact_mod_cast hn]

/-- For `g = id` on `ℝ` the jackknife variance is `s²/n`, with `s²` the sample variance. -/
theorem jackknifeVariance_id (x : Fin n → ℝ) :
    jackknifeVariance id x = sampleVariance x / n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp [jackknifeVariance_def]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn' : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : n ≠ 1))
  have hmean : (n : ℝ)⁻¹ * ∑ j, deleteOneMean x j = finiteMean ℝ x := by
    rw [← finiteMean_deleteOneMean (by omega) x, finiteMean_eq_inv_smul_sum, Fintype.card_fin,
      smul_eq_mul]
  simp only [jackknifeVariance_def, id, hmean, sampleVariance_def, Fintype.card_fin]
  have hdev (i : Fin n) : (deleteOneMean x i - finiteMean ℝ x) ^ 2 =
      ((n : ℝ) - 1)⁻¹ ^ 2 * (x i - finiteMean ℝ x) ^ 2 := by
    rw [deleteOneMean_sub_finiteMean h, smul_eq_mul]
    ring
  simp only [hdev, ← mul_sum]
  field_simp

end Algebra

section Consistency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The remainder `g(Mᵢ) - g(M) - L(Mᵢ - M)` of the first-order expansion of `g` about the
sample mean at the `i`th delete-one mean. -/
private def jackknifeRemainder {n : ℕ} (g : E → ℝ) (L : E →L[ℝ] ℝ) (y : Fin n → E) (i : Fin n) :
    ℝ :=
  g (deleteOneMean y i) - g (finiteMean ℝ y) - L (deleteOneMean y i - finiteMean ℝ y)

/-- For a sample `y` of size `n ≥ 2` and a continuous linear functional `L`,
`(n - 1) ∑ᵢ L(Mᵢ - M)²` is the sample variance of `L yᵢ`. -/
private theorem mul_sum_sq_eq_sampleVariance {n : ℕ} (hn : 2 ≤ n) (L : E →L[ℝ] ℝ)
    (y : Fin n → E) :
    ((n : ℝ) - 1) * ∑ i, L (deleteOneMean y i - finiteMean ℝ y) ^ 2 =
      sampleVariance (fun i ↦ L (y i)) := by
  have hn' : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : n ≠ 1))
  have hL : L (finiteMean ℝ y) = finiteMean ℝ (fun i ↦ L (y i)) := by
    simp only [finiteMean_eq_inv_smul_sum, map_smul, map_sum]
  simp only [deleteOneMean_sub_finiteMean hn, map_smul, map_sub, smul_eq_mul, hL,
    sampleVariance_def, Fintype.card_fin, mul_pow, ← mul_sum]
  have hsq (i : Fin n) : (finiteMean ℝ (fun i ↦ L (y i)) - L (y i)) ^ 2 =
      (L (y i) - finiteMean ℝ (fun i ↦ L (y i))) ^ 2 := by ring
  simp only [hsq]
  field_simp

/-- For a sample `y` of size `n ≥ 2` and a continuous linear functional `L`, `n` times the
jackknife variance of `g (M)` differs from the sample variance `A` of `L yᵢ` by at most
`2 √A √B + B`, where `B = (n - 1) ∑ᵢ (rᵢ - n⁻¹ ∑ⱼ rⱼ)²` for the remainders `rᵢ` of the first-order
expansion. -/
private theorem abs_natCast_mul_jackknifeVariance_sub_le {n : ℕ} (hn : 2 ≤ n) (g : E → ℝ)
    (L : E →L[ℝ] ℝ) (y : Fin n → E) :
    |(n : ℝ) * jackknifeVariance g y - sampleVariance (fun i ↦ L (y i))| ≤
      2 * √(sampleVariance (fun i ↦ L (y i))) *
        √(((n : ℝ) - 1) * ∑ i, (jackknifeRemainder g L y i -
          (n : ℝ)⁻¹ * ∑ j, jackknifeRemainder g L y j) ^ 2) +
        ((n : ℝ) - 1) * ∑ i, (jackknifeRemainder g L y i -
          (n : ℝ)⁻¹ * ∑ j, jackknifeRemainder g L y j) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hc : (0 : ℝ) ≤ n - 1 := sub_nonneg.2 (by exact_mod_cast (by omega : 1 ≤ n))
  set c : ℝ := n - 1
  set a : Fin n → ℝ := fun i ↦ L (deleteOneMean y i - finiteMean ℝ y)
  set b : Fin n → ℝ := fun i ↦ jackknifeRemainder g L y i -
    (n : ℝ)⁻¹ * ∑ j, jackknifeRemainder g L y j
  -- The linear terms sum to `0`, so `g(Mᵢ) - mean = aᵢ + bᵢ`.
  have ha : ∑ i, a i = 0 := by
    rw [← map_sum, sum_sub_distrib, sum_eq_card_smul_finiteMean (R := ℝ) (deleteOneMean y),
      finiteMean_deleteOneMean (by omega), sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      sub_self, map_zero]
  have hsum : ∑ j, g (deleteOneMean y j) =
      n * g (finiteMean ℝ y) + ∑ j, jackknifeRemainder g L y j := by
    have ha' : ∑ i, L (deleteOneMean y i - finiteMean ℝ y) = 0 := ha
    simp only [jackknifeRemainder, sum_sub_distrib, ha', sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hJ : (n : ℝ) * jackknifeVariance g y = c * ∑ i, (a i + b i) ^ 2 := by
    rw [jackknifeVariance_def, ← mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ hn0, hsum]
    refine congrArg (c * ·) (sum_congr rfl fun i _ ↦ ?_)
    simp only [a, b, jackknifeRemainder]
    field_simp
    ring
  rw [hJ, ← mul_sum_sq_eq_sampleVariance hn L y]
  -- Expand the square and bound the cross term by the Cauchy–Schwarz inequality.
  have hcs : |∑ i, a i * b i| ≤ √(∑ i, a i ^ 2) * √(∑ i, b i ^ 2) := by
    refine abs_le.2 ⟨?_, Real.sum_mul_le_sqrt_mul_sqrt univ a b⟩
    have := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i ↦ -a i) b
    simp only [neg_mul, sum_neg_distrib, neg_sq] at this
    linarith
  have hexp : c * ∑ i, (a i + b i) ^ 2 - c * ∑ i, a i ^ 2 =
      2 * (c * ∑ i, a i * b i) + c * ∑ i, b i ^ 2 := by
    simp only [add_sq, sum_add_distrib, ← mul_sum, mul_assoc]
    ring
  have hsq : √(c * ∑ i, a i ^ 2) * √(c * ∑ i, b i ^ 2) =
      c * (√(∑ i, a i ^ 2) * √(∑ i, b i ^ 2)) := by
    rw [Real.sqrt_mul hc, Real.sqrt_mul hc, mul_mul_mul_comm, Real.mul_self_sqrt hc]
  have hb : 0 ≤ c * ∑ i, b i ^ 2 := mul_nonneg hc (sum_nonneg fun i _ ↦ sq_nonneg _)
  rw [hexp, mul_assoc 2, hsq]
  calc |2 * (c * ∑ i, a i * b i) + c * ∑ i, b i ^ 2|
      ≤ 2 * (c * |∑ i, a i * b i|) + c * ∑ i, b i ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg hb, abs_mul, abs_mul, abs_two, abs_of_nonneg hc]
    _ ≤ _ := by gcongr

/-- If the sample means of `x` converge, the delete-one means of the first `n` terms converge to
their sample mean uniformly over the sample: eventually every `‖Mᵢ - M‖` is below `η`. The
distance is at most `2 (‖M‖ + max_{k ≤ n} ‖x k‖) / n`, and the terms of a Cesàro convergent
sequence are `o(n)`. -/
private theorem eventually_norm_deleteOneMean_sub_lt {x : ℕ → E} {m : E}
    (hmean : Tendsto (fun n : ℕ ↦ finiteMean ℝ (fun j : Fin n ↦ x j)) atTop (𝓝 m)) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
      ‖deleteOneMean (fun j : Fin n ↦ x j) i - finiteMean ℝ (fun j : Fin n ↦ x j)‖ < η := by
  set M : ℕ → ℝ := fun n ↦ partialSups (fun k ↦ ‖x k‖) n
  have hbound : Tendsto (fun n : ℕ ↦
      2 * (‖finiteMean ℝ (fun j : Fin n ↦ x j)‖ + M n) / n) atTop (𝓝 0) := by
    have hces : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ range n, x i) atTop (𝓝 m) := by
      simpa only [finiteMean_eq_inv_smul_sum, Fintype.card_fin,
        Fin.sum_univ_eq_sum_range (fun i ↦ x i)] using hmean
    have hterm : Tendsto (fun n : ℕ ↦ ‖x n‖ / n) atTop (𝓝 0) := by
      simpa [norm_smul, div_eq_inv_mul] using (tendsto_inv_smul_of_cesaro hces).norm
    have hm : Tendsto (fun n : ℕ ↦ ‖finiteMean ℝ (fun j : Fin n ↦ x j)‖ / n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hmean.norm.mul tendsto_inv_atTop_nhds_zero_nat
    simpa [mul_div_assoc, add_div] using (hm.add hterm.partialSups_div).const_mul 2
  filter_upwards [(tendsto_order.1 hbound).2 η hη, eventually_ge_atTop 2] with n hlt hn i
  refine lt_of_le_of_lt ?_ hlt
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  rw [deleteOneMean_sub_finiteMean hn, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn1.le)]
  have hx : ‖x i‖ ≤ M n := le_partialSups_of_le (fun k ↦ ‖x k‖) i.isLt.le
  have hinv : ((n : ℝ) - 1)⁻¹ ≤ 2 / n := by
    rw [inv_le_comm₀ hn1 (by positivity), inv_div]
    linarith
  calc ((n : ℝ) - 1)⁻¹ * ‖finiteMean ℝ (fun j : Fin n ↦ x j) - x i‖
      ≤ 2 / n * (‖finiteMean ℝ (fun j : Fin n ↦ x j)‖ + M n) := by
        gcongr
        exact (norm_sub_le _ _).trans (by gcongr)
    _ = _ := by ring

/-- Uniformly over a sample, the delete-one means `Mᵢ` satisfy the first-order expansion
`g(Mᵢ) = g(M) + Dg(m)(Mᵢ - M)` up to a relative error `ε`, eventually in `n`. -/
private theorem eventually_abs_jackknifeRemainder_le {g : E → ℝ} {x : ℕ → E} {m : E}
    (hg : ∀ᶠ y in 𝓝 m, DifferentiableAt ℝ g y) (hgc : ContinuousAt (fderiv ℝ g) m)
    (hmean : Tendsto (fun n : ℕ ↦ finiteMean ℝ (fun j : Fin n ↦ x j)) atTop (𝓝 m))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
      |jackknifeRemainder g (fderiv ℝ g m) (fun j : Fin n ↦ x j) i| ≤
        ε * ‖deleteOneMean (fun j : Fin n ↦ x j) i - finiteMean ℝ (fun j : Fin n ↦ x j)‖ := by
  obtain ⟨δ₁, hδ₁, hdiff⟩ := Metric.eventually_nhds_iff_ball.1 hg
  obtain ⟨δ₂, hδ₂, hcont⟩ := Metric.continuousAt_iff.1 hgc ε hε
  set δ := min δ₁ δ₂
  have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
  -- The mean value inequality on the ball of radius `δ` about `m`.
  have hmvt {y y' : E} (hy : y ∈ Metric.ball m δ) (hy' : y' ∈ Metric.ball m δ) :
      ‖g y' - g y - fderiv ℝ g m (y' - y)‖ ≤ ε * ‖y' - y‖ :=
    (convex_ball m δ).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz ↦ hdiff z (Metric.ball_subset_ball (min_le_left _ _) hz))
      (fun z hz ↦ by
        rw [← dist_eq_norm]
        exact (hcont (Metric.ball_subset_ball (min_le_right _ _) hz)).le) hy hy'
  filter_upwards [Metric.tendsto_nhds.1 hmean (δ / 2) (half_pos hδ0),
    eventually_norm_deleteOneMean_sub_lt hmean (half_pos hδ0)] with n hn hb i
  have hy : finiteMean ℝ (fun j : Fin n ↦ x j) ∈ Metric.ball m δ :=
    Metric.mem_ball.2 (hn.trans (half_lt_self hδ0))
  have hy' : deleteOneMean (fun j : Fin n ↦ x j) i ∈ Metric.ball m δ := by
    refine Metric.mem_ball.2 ((dist_triangle _ (finiteMean ℝ (fun j : Fin n ↦ x j)) m).trans_lt ?_)
    rw [dist_eq_norm]
    linarith [hb i, Metric.mem_ball.1 hn]
  simpa only [Real.norm_eq_abs, jackknifeRemainder] using hmvt hy hy'

/-- If the sample means and the mean squared norms of `x` converge, the scaled sum
`(n - 1) ∑ᵢ ‖Mᵢ - M‖²` is eventually bounded. -/
private theorem exists_eventually_sum_sq_norm_le {x : ℕ → E} {m : E} {s : ℝ}
    (hmean : Tendsto (fun n : ℕ ↦ finiteMean ℝ (fun j : Fin n ↦ x j)) atTop (𝓝 m))
    (hsq : Tendsto (fun n : ℕ ↦ finiteMean ℝ (fun j : Fin n ↦ ‖x j‖ ^ 2)) atTop (𝓝 s)) :
    ∃ K, ∀ᶠ n : ℕ in atTop, ((n : ℝ) - 1) * ∑ i : Fin n,
      ‖deleteOneMean (fun j : Fin n ↦ x j) i - finiteMean ℝ (fun j : Fin n ↦ x j)‖ ^ 2 ≤ K := by
  have hlim : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) / ((n : ℝ) - 1)) *
      (‖finiteMean ℝ (fun j : Fin n ↦ x j)‖ ^ 2 + finiteMean ℝ (fun j : Fin n ↦ ‖x j‖ ^ 2)))
      atTop (𝓝 (2 * 1 * (‖m‖ ^ 2 + s))) := by
    have hfactor : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
      simpa only [← sub_eq_add_neg] using tendsto_natCast_div_add_atTop (-1 : ℝ)
    exact (hfactor.const_mul 2).mul ((hmean.norm.pow 2).add hsq)
  refine ⟨2 * 1 * (‖m‖ ^ 2 + s) + 1, ?_⟩
  filter_upwards [(tendsto_order.1 hlim).2 _ (lt_add_one _), eventually_ge_atTop 2] with n hn h2
  refine le_trans ?_ hn.le
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h2
    linarith
  have hterm (i : Fin n) :
      ‖deleteOneMean (fun j : Fin n ↦ x j) i - finiteMean ℝ (fun j : Fin n ↦ x j)‖ ^ 2 ≤
        ((n : ℝ) - 1)⁻¹ ^ 2 * (2 * ‖finiteMean ℝ (fun j : Fin n ↦ x j)‖ ^ 2 + 2 * ‖x i‖ ^ 2) := by
    rw [deleteOneMean_sub_finiteMean h2, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn1.le),
      mul_pow]
    gcongr
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (finiteMean ℝ (fun j : Fin n ↦ x j)) (x i)) 2
    nlinarith [sq_nonneg (‖finiteMean ℝ (fun j : Fin n ↦ x j)‖ - ‖x i‖)]
  calc ((n : ℝ) - 1) * ∑ i : Fin n,
        ‖deleteOneMean (fun j : Fin n ↦ x j) i - finiteMean ℝ (fun j : Fin n ↦ x j)‖ ^ 2
      ≤ ((n : ℝ) - 1) * ∑ i : Fin n, ((n : ℝ) - 1)⁻¹ ^ 2 *
          (2 * ‖finiteMean ℝ (fun j : Fin n ↦ x j)‖ ^ 2 + 2 * ‖x i‖ ^ 2) := by
        gcongr with i
        exact hterm i
    _ = _ := by
        rw [finiteMean_eq_inv_smul_sum (fun j : Fin n ↦ ‖x j‖ ^ 2), smul_eq_mul, Fintype.card_fin,
          ← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_sum]
        field_simp

/-- If the sample means and the mean squared norms of `x` converge and `g` is differentiable
near `m` with `Dg` continuous at `m`, the scaled centred sum of squares
`(n - 1) ∑ᵢ (rᵢ - n⁻¹ ∑ⱼ rⱼ)²` of the remainders of the first-order expansion at the delete-one
means tends to `0`. -/
private theorem tendsto_mul_sum_sq_jackknifeRemainder {g : E → ℝ} {x : ℕ → E} {m : E} {s : ℝ}
    (hg : ∀ᶠ y in 𝓝 m, DifferentiableAt ℝ g y) (hgc : ContinuousAt (fderiv ℝ g) m)
    (hmean : Tendsto (fun n : ℕ ↦ finiteMean ℝ (fun j : Fin n ↦ x j)) atTop (𝓝 m))
    (hsq : Tendsto (fun n : ℕ ↦ finiteMean ℝ (fun j : Fin n ↦ ‖x j‖ ^ 2)) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) * ∑ i, (jackknifeRemainder g (fderiv ℝ g m)
      (fun j : Fin n ↦ x j) i - (n : ℝ)⁻¹ * ∑ j, jackknifeRemainder g (fderiv ℝ g m)
        (fun j : Fin n ↦ x j) j) ^ 2) atTop (𝓝 0) := by
  set r : (n : ℕ) → Fin n → ℝ := fun n ↦ jackknifeRemainder g (fderiv ℝ g m) (fun j ↦ x j)
  obtain ⟨K, hK⟩ := exists_eventually_sum_sq_norm_le hmean hsq
  obtain ⟨K', hK'0, hKK'⟩ : ∃ K', 0 < K' ∧ K ≤ K' :=
    ⟨|K| + 1, by positivity, (le_abs_self K).trans (lt_add_one _).le⟩
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) ≤ n - 1 := sub_nonneg.2 (by exact_mod_cast hn)
    exact ha.trans_le (mul_nonneg this (sum_nonneg fun i _ ↦ sq_nonneg _))
  set ε := √(a / (2 * K')) with hε
  have hε0 : 0 < ε := Real.sqrt_pos.2 (by positivity)
  filter_upwards [eventually_abs_jackknifeRemainder_le hg hgc hmean hε0, hK,
    eventually_ge_atTop 1] with n hn hKn h1
  have hn1 : (0 : ℝ) ≤ n - 1 := sub_nonneg.2 (by exact_mod_cast h1)
  calc ((n : ℝ) - 1) * ∑ i, (r n i - (n : ℝ)⁻¹ * ∑ j, r n j) ^ 2
      ≤ ((n : ℝ) - 1) * ∑ i, (r n i - 0) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hn1
        simpa only [card_univ, Fintype.card_fin, div_eq_inv_mul] using
          Finset.sum_sq_sub_mean_le univ (r n) 0
    _ ≤ ((n : ℝ) - 1) * ∑ i, ε ^ 2 * ‖deleteOneMean (fun j : Fin n ↦ x j) i -
          finiteMean ℝ (fun j : Fin n ↦ x j)‖ ^ 2 := by
        gcongr with i
        rw [sub_zero, ← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hn i) 2
    _ ≤ ε ^ 2 * K' := by
        rw [← mul_sum, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hKn.trans hKK') (sq_nonneg _)
    _ < a := by
        rw [hε, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, mul_div_mul_right a 2 hK'0.ne']
        exact half_lt_self ha

/-- **Consistency of the jackknife variance, deterministic form.** Let `x` be a sequence in a
real normed space whose sample means converge to `m` and whose mean squared norms converge, and
let `g` be differentiable near `m` with `Dg` continuous at `m`. If the sample variances of
`Dg(m) xᵢ` converge to `V`, then `n · jackknifeVariance g (x₀, …, x_{n-1}) → V`. -/
theorem tendsto_mul_jackknifeVariance_of_tendsto {g : E → ℝ} {x : ℕ → E} {m : E} {s V : ℝ}
    (hg : ∀ᶠ y in 𝓝 m, DifferentiableAt ℝ g y) (hgc : ContinuousAt (fderiv ℝ g) m)
    (hmean : Tendsto (fun n : ℕ ↦ finiteMean ℝ (fun j : Fin n ↦ x j)) atTop (𝓝 m))
    (hsq : Tendsto (fun n : ℕ ↦ finiteMean ℝ (fun j : Fin n ↦ ‖x j‖ ^ 2)) atTop (𝓝 s))
    (hvar : Tendsto (fun n : ℕ ↦ sampleVariance (fun j : Fin n ↦ fderiv ℝ g m (x j))) atTop
      (𝓝 V)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * jackknifeVariance g (fun j : Fin n ↦ x j)) atTop (𝓝 V) := by
  have hB := tendsto_mul_sum_sq_jackknifeRemainder hg hgc hmean hsq
  have hbound := ((hvar.sqrt.const_mul 2).mul hB.sqrt).add hB
  simp only [Real.sqrt_zero, mul_zero, add_zero] at hbound
  have hdiff : Tendsto (fun n : ℕ ↦ (n : ℝ) * jackknifeVariance g (fun j : Fin n ↦ x j) -
      sampleVariance (fun j : Fin n ↦ fderiv ℝ g m (x j))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact abs_natCast_mul_jackknifeVariance_sub_le hn g _ _
  simpa using hvar.add hdiff

/-- **Strong consistency of the jackknife variance** (Shao–Tu, Theorem 2.1). Let `X` be an
i.i.d. sequence with law `P` in a real Banach space, with finite second moment `∫ ‖x‖² dP` and
mean `m = ∫ x dP`, and let `g` be differentiable near `m` with `Dg` continuous at `m`. Then
almost surely `n · jackknifeVariance g (X₀, …, X_{n-1}) → Var[Dg(m) X]`. When `Dg(m) = 0` the
limit is `0`. -/
theorem tendsto_mul_jackknifeVariance [CompleteSpace E] [MeasurableSpace E] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (P : Measure E) (X : ℕ → Ω → E)
    (hiid : IsIndependentIdenticallyDistributed μ X P) (h2 : MemLp id 2 P) (g : E → ℝ)
    (hg : ∀ᶠ y in 𝓝 (∫ x, x ∂P), DifferentiableAt ℝ g y)
    (hgc : ContinuousAt (fderiv ℝ g) (∫ x, x ∂P)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ) * jackknifeVariance g (fun i : Fin n ↦ X i ω)) atTop
      (𝓝 Var[fun x ↦ fderiv ℝ g (∫ y, y ∂P) x; P]) := by
  have := hiid.isProbabilityMeasure 0
  set L := fderiv ℝ g (∫ y, y ∂P)
  have hint : Integrable id P := h2.integrable one_le_two
  have hL2 : MemLp (fun x ↦ L x) 2 P := L.comp_memLp' h2
  -- The strong law for `x`, `‖x‖²`, `L x` and `(L x)²`, in the form of sample means.
  have hfin (ω : Ω) (n : ℕ) :
      finiteMean ℝ (fun j : Fin n ↦ X j ω) = (n : ℝ)⁻¹ • ∑ i ∈ range n, X i ω := by
    rw [finiteMean_eq_inv_smul_sum, Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun i ↦ X i ω)]
  have hsl {s : E → ℝ} (hs : Integrable s P) : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ finiteMean ℝ
      (fun j : Fin n ↦ s (X j ω))) atTop (𝓝 (∫ x, s x ∂P)) := by
    filter_upwards [ae_tendsto_sampleMean_of_iid hiid hs] with ω hω
    simpa only [finiteMean_eq_inv_smul_sum, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun i ↦ s (X i ω))] using hω
  filter_upwards [ae_tendsto_sampleMean_of_iid hiid hint, hsl h2.norm.integrable_sq,
    hsl (hL2.integrable one_le_two), hsl hL2.integrable_sq] with ω h1 hsq hL hLsq
  refine tendsto_mul_jackknifeVariance_of_tendsto (x := fun i ↦ X i ω) hg hgc
    (h1.congr fun n ↦ (hfin ω n).symm) hsq ?_
  have hfactor : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    simpa only [← sub_eq_add_neg] using tendsto_natCast_div_add_atTop (-1 : ℝ)
  rw [variance_eq_sub hL2]
  simpa only [sampleVariance_eq_mul_finiteMean_sub, Fintype.card_fin, Pi.pow_apply, one_mul] using
    hfactor.mul (hLsq.sub (hL.pow 2))

end Consistency

end TauCeti
