/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.HighDimensional.SparseRecovery.RestrictedIsometry
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Complex.Exponential
import TauCeti.Probability.Moments.SubGaussian.IsotropicRows

/-!
# Restricted isometry and exact recovery for sub-Gaussian designs

Let the `n × p` design `X` have independent entries, each sub-Gaussian with variance proxy `K²`
and of second moment `1`. Once `n ≥ C δ⁻² s log (e p / s)`, the rescaled design `n^{-1/2} X` has
the restricted isometry property of order `s` with constant `δ`, except on an event of
probability at most `2 exp (-c δ² n)`, for constants `C, c > 0` depending only on `K`. At order
`2s` with `δ = 1/4` this gives the restricted nullspace property for every set of at most `s`
coordinates, so that basis pursuit recovers every vector with at most `s` nonzero coordinates
from its noiseless measurements, with probability at least `1 - 2 exp (-c n)` once
`n ≥ C s log (e p / s)`.

The proof applies the Gram-matrix concentration of independent isotropic sub-Gaussian rows to
the column submatrix `X_T` on each set `T` of at most `s` columns, and takes the union bound over
the `∑_{i ≤ s} C(p, i) ≤ (e p / s)^s` such sets.

## Main results

* `TauCeti.rip_of_subgaussian`: the restricted isometry property of `n^{-1/2} X` of order `s`
  with constant `δ ∈ (0, 1)`, with probability at least `1 - 2 exp (-c δ² n)`, once
  `C δ⁻² s log (e p / s) ≤ n` and `s ≤ p`.
* `TauCeti.basisPursuit_of_subgaussian`: with probability at least `1 - 2 exp (-c n)`, every
  vector supported on a set of at most `s` coordinates is the unique basis pursuit solution for
  its measurements, once `C s log (e p / s) ≤ n` and `s ≤ p`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Thm 9.2 (p. 273). The proof here differs from theirs: on each support it applies the
  Gram-matrix bound for matrices with independent isotropic sub-Gaussian rows (R. Vershynin,
  *High-Dimensional Probability*, 2018, Thm 4.6.1).
* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019, §7.2, for exact recovery from the restricted nullspace property.
-/

public section

open MeasureTheory ProbabilityTheory Real Matrix Finset
open scoped NNReal Matrix.Norms.L2Operator

namespace TauCeti

/-- For a design with independent entries as in `rip_of_subgaussian`, the Gram deviation of the
column submatrix on `T` exceeds the threshold of `measureReal_gram_sub_smul_one_gt_le_of_entries`
with probability at most `2 exp (-t²)`. -/
private lemma measureReal_gram_submatrix_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ} {K : ℝ≥0}
    (hindep : iIndepFun (fun ij : Fin n × Fin p ↦ fun ω ↦ X ω ij.1 ij.2) μ)
    (hsub : ∀ i j, HasSubgaussianMGF (fun ω ↦ X ω i j) (K ^ 2) μ)
    (hvar : ∀ i j, ∫ ω, X ω i j ^ 2 ∂μ = 1) (T : Finset (Fin p)) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 12288 * (K : ℝ) ^ 2 * (√(n : ℝ) * (√(T.card : ℝ) + t) + (√(T.card : ℝ) + t) ^ 2) <
      ‖((X ω).submatrix id (Subtype.val : T → Fin p))ᵀ *
        (X ω).submatrix id (Subtype.val : T → Fin p) - (n : ℝ) • 1‖} ≤ 2 * exp (-(t ^ 2)) := by
  have hent : iIndepFun (fun ij : Fin n × T ↦ fun ω ↦
      (X ω).submatrix id (Subtype.val : T → Fin p) ij.1 ij.2) μ :=
    hindep.precomp (g := fun ij : Fin n × T ↦ (ij.1, ij.2.val)) fun a b h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Subtype.ext h.2)
  simpa only [Fintype.card_fin, Fintype.card_coe] using
    hent.measureReal_gram_sub_smul_one_gt_le_of_entries (fun i j ↦ hsub i j.val)
      (fun i j ↦ hvar i j.val) ht

/-- If every column submatrix `X_T` on at most `s` columns has `‖X_Tᵀ X_T - n • 1‖ ≤ δ n`, then
the rescaled design `n^{-1/2} X` has the restricted isometry property of order `s` with
constant `δ`. -/
private lemma hasRIP_inv_sqrt_smul {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix (Fin n) ι ℝ) (hn : (0 : ℝ) < n) {s : ℕ} {δ : ℝ}
    (h : ∀ T : Finset ι, T.card ≤ s →
      ‖(X.submatrix id (Subtype.val : T → ι))ᵀ * X.submatrix id (Subtype.val : T → ι) -
        (n : ℝ) • 1‖ ≤ δ * n) :
    HasRIP ((√(n : ℝ))⁻¹ • X) s δ := by
  refine hasRIP_of_forall_norm_transpose_mul_sub_one_le fun T hT ↦ ?_
  set B := X.submatrix id (Subtype.val : T → ι)
  -- The Gram matrix of the rescaled submatrix is `n⁻¹ Bᵀ B`.
  have hsmul : ((√(n : ℝ))⁻¹ • X).submatrix id (Subtype.val : T → ι) = (√(n : ℝ))⁻¹ • B := rfl
  rw [hsmul, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, inv_pow,
    sq_sqrt hn.le,
    show (n : ℝ)⁻¹ • (Bᵀ * B) - 1 = (n : ℝ)⁻¹ • (Bᵀ * B - (n : ℝ) • 1) by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hn.ne', one_smul],
    norm_smul, norm_inv, Real.norm_of_nonneg hn.le, inv_mul_le_iff₀ hn, mul_comm]
  exact h T hT

/-- The union bound over the supports of size at most `s`: if the threshold of
`measureReal_gram_submatrix_gt_le` at deviation `t` is at most `δ n` for supports of size `s`, then
`n^{-1/2} X` has the restricted isometry property of order `s` with constant `δ`, except on an
event of probability at most `(e p / s)^s · 2 exp (-t²)`. -/
private lemma measureReal_hasRIP_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p s : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ} {K : ℝ≥0} {δ t : ℝ}
    (hindep : iIndepFun (fun ij : Fin n × Fin p ↦ fun ω ↦ X ω ij.1 ij.2) μ)
    (hsub : ∀ i j, HasSubgaussianMGF (fun ω ↦ X ω i j) (K ^ 2) μ)
    (hvar : ∀ i j, ∫ ω, X ω i j ^ 2 ∂μ = 1) (hn : (0 : ℝ) < n) (hsp : s ≤ p) (ht : 0 ≤ t)
    (hthr : 12288 * (K : ℝ) ^ 2 * (√(n : ℝ) * (√(s : ℝ) + t) + (√(s : ℝ) + t) ^ 2) ≤ δ * n) :
    1 - (exp 1 / s * p) ^ s * (2 * exp (-(t ^ 2))) ≤
      μ.real {ω | HasRIP ((√(n : ℝ))⁻¹ • X ω) s δ} := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let bad (T : Finset (Fin p)) : Set Ω := {ω | 12288 * (K : ℝ) ^ 2 *
      (√(n : ℝ) * (√(T.card : ℝ) + t) + (√(T.card : ℝ) + t) ^ 2) <
    ‖((X ω).submatrix id (Subtype.val : T → Fin p))ᵀ *
      (X ω).submatrix id (Subtype.val : T → Fin p) - (n : ℝ) • 1‖}
  -- Outside the bad events of the supports of size at most `s`, the design has the property,
  -- since the threshold grows with the size of the support.
  have hcover : Set.univ ⊆ {ω | HasRIP ((√(n : ℝ))⁻¹ • X ω) s δ} ∪
      ⋃ i ∈ range (s + 1), ⋃ T ∈ powersetCard i (univ : Finset (Fin p)), bad T := by
    intro ω _
    by_cases h : ∀ T : Finset (Fin p), T.card ≤ s → ω ∉ bad T
    · refine Or.inl (hasRIP_inv_sqrt_smul (X ω) hn fun T hT ↦ ?_)
      have hB := h T hT
      simp only [bad, Set.mem_ofPred_eq, not_lt] at hB
      refine hB.trans (le_trans ?_ hthr)
      have : √(T.card : ℝ) ≤ √(s : ℝ) := sqrt_le_sqrt (by exact_mod_cast hT)
      gcongr
    · push Not at h
      obtain ⟨T, hT, hω⟩ := h
      refine Or.inr (Set.mem_iUnion₂.2 ⟨T.card, mem_range.2 (Nat.lt_succ_of_le hT), ?_⟩)
      exact Set.mem_iUnion₂.2 ⟨T, mem_powersetCard.2 ⟨subset_univ T, rfl⟩, hω⟩
  have hbad : μ.real (⋃ i ∈ range (s + 1), ⋃ T ∈ powersetCard i (univ : Finset (Fin p)), bad T)
      ≤ (exp 1 / s * p) ^ s * (2 * exp (-(t ^ 2))) := by
    calc _ ≤ ∑ i ∈ range (s + 1), ∑ T ∈ powersetCard i (univ : Finset (Fin p)), μ.real (bad T) :=
          (measureReal_biUnion_finset_le _ _).trans
            (sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ i ∈ range (s + 1), ∑ T ∈ powersetCard i (univ : Finset (Fin p)),
            2 * exp (-(t ^ 2)) :=
          sum_le_sum fun _ _ ↦ sum_le_sum fun T _ ↦
            measureReal_gram_submatrix_gt_le hindep hsub hvar T ht
      _ = (∑ i ∈ range (s + 1), (p.choose i : ℝ)) * (2 * exp (-(t ^ 2))) := by
          simp [sum_mul]
      _ ≤ (exp 1 / s * p) ^ s * (2 * exp (-(t ^ 2))) := by
          gcongr; exact sum_choose_le_exp_pow hsp
  have hunion := (measureReal_mono (μ := μ) hcover (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  rw [probReal_univ] at hunion
  linarith

/-- The choice of the deviation in `rip_of_subgaussian`: if `32 a² L ≤ δ² n` with `s ≤ L`,
`a ≥ 1` and `0 < δ < 1`, then `t = δ √n / (2a) - √s` is nonnegative, puts the threshold
`a (√n (√s + t) + (√s + t)²)` below `δ n`, and has `L - t² ≤ -δ² n / (32 a²)`. -/
private lemma rip_deviation_bounds {a δ n s L t : ℝ} (ha : 1 ≤ a) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hn : 0 < n) (hs : 0 ≤ s) (hsL : s ≤ L) (hL : 32 * a ^ 2 * L ≤ δ ^ 2 * n)
    (ht : t = δ * √n / (2 * a) - √s) :
    0 ≤ t ∧ a * (√n * (√s + t) + (√s + t) ^ 2) ≤ δ * n ∧
      L - t ^ 2 ≤ -(δ ^ 2 * n / (32 * a ^ 2)) := by
  have ha0 : 0 < a := by linarith
  set u := δ * √n / (2 * a) with hu_def
  have hu : √s + t = u := by rw [ht]; ring
  have hu2 : u ^ 2 = δ ^ 2 * n / (4 * a ^ 2) := by
    rw [hu_def, div_pow, mul_pow, sq_sqrt hn.le]; ring
  -- `√s ≤ u / 2`, since `16 a² s ≤ δ² n`.
  have hsqrt : √s ≤ u / 2 := by
    rw [sqrt_le_left (by positivity), div_pow, hu2, div_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsL (by positivity : (0 : ℝ) ≤ 32 * a ^ 2)]
  have hut : u / 2 ≤ t := by linarith
  refine ⟨by linarith [sqrt_nonneg s], ?_, ?_⟩
  · -- `a √n u = δ n / 2` and `a u² = δ² n / (4a) ≤ δ n / 2`.
    have hnu : √n * u = δ * n / (2 * a) := by
      rw [hu_def, ← mul_div_assoc, mul_left_comm, ← sq, sq_sqrt hn.le]
    have h1 : a * (δ * n / (2 * a)) = δ * n / 2 := by field_simp
    have h2 : a * (δ ^ 2 * n / (4 * a ^ 2)) ≤ δ * n / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [mul_pos hδ hn, mul_pos (mul_pos hδ hn) ha0]
    rw [hu, mul_add, hnu, hu2]
    linarith
  · have ht2 : δ ^ 2 * n / (16 * a ^ 2) ≤ t ^ 2 := by
      calc δ ^ 2 * n / (16 * a ^ 2) = (u / 2) ^ 2 := by rw [div_pow, hu2, div_div]; ring_nf
        _ ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) hut 2
    have hL' : L ≤ δ ^ 2 * n / (32 * a ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h16 : δ ^ 2 * n / (16 * a ^ 2) = 2 * (δ ^ 2 * n / (32 * a ^ 2)) := by field_simp; ring
    linarith

/-- **Restricted isometry of sub-Gaussian designs** (Foucart–Rauhut, Thm 9.2). There are
constants `C, c > 0` depending only on `K` such that, if the design `X` has independent entries,
each sub-Gaussian with variance proxy `K²` and of second moment `1`, `0 < δ < 1`, `s ≤ p` and
`C δ⁻² s log (e p / s) ≤ n`, then `n^{-1/2} X` has the restricted isometry property of order `s`
with constant `δ` with probability at least `1 - 2 exp (-c δ² n)`. -/
theorem rip_of_subgaussian (K : ℝ≥0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n p s : ℕ)
        (X : Ω → Matrix (Fin n) (Fin p) ℝ) (δ : ℝ),
        iIndepFun (fun ij : Fin n × Fin p ↦ fun ω ↦ X ω ij.1 ij.2) μ →
        (∀ i j, HasSubgaussianMGF (fun ω ↦ X ω i j) (K ^ 2) μ) →
        (∀ i j, ∫ ω, X ω i j ^ 2 ∂μ = 1) →
        0 < δ → δ < 1 → s ≤ p → C / δ ^ 2 * s * log (exp 1 * p / s) ≤ n →
        1 - 2 * exp (-c * δ ^ 2 * n) ≤ μ.real {ω | HasRIP ((√(n : ℝ))⁻¹ • X ω) s δ} := by
  set a : ℝ := 12288 * ((K : ℝ) ^ 2 + 1) with ha_def
  have ha : 1 ≤ a := by rw [ha_def]; nlinarith [sq_nonneg (K : ℝ)]
  refine ⟨32 * a ^ 2, 1 / (32 * a ^ 2), by positivity, by positivity, ?_⟩
  intro Ω _ μ n p s X δ hindep hsub hvar hδ hδ1 hsp hn
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  -- At order `0` only the zero vector is sparse, and the property always holds.
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have huniv : {ω | HasRIP ((√(n : ℝ))⁻¹ • X ω) 0 δ} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω ↦ (hasRIP_def _ _ _).2 fun x hx ↦ ?_
      obtain rfl : x = 0 := by
        ext j; simpa using congrFun (hammingNorm_eq_zero.1 (Nat.le_zero.1 hx)) j
      simp
    rw [huniv, probReal_univ]
    linarith [exp_pos (-(1 / (32 * a ^ 2)) * δ ^ 2 * n)]
  -- With `L = s log (e p / s) ≥ s`, the sample size condition reads `32 a² L ≤ δ² n`.
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hps : (s : ℝ) ≤ p := by exact_mod_cast hsp
  have hp : (0 : ℝ) < p := hs'.trans_le hps
  have hL₁ : 1 ≤ log (exp 1 * p / s) := by
    rw [mul_div_assoc, log_mul (exp_pos 1).ne' (div_pos hp hs').ne', log_exp]
    linarith [log_nonneg ((one_le_div hs').2 hps)]
  set L : ℝ := s * log (exp 1 * p / s) with hL_def
  have hsL : (s : ℝ) ≤ L := by rw [hL_def]; nlinarith
  have hnL : 32 * a ^ 2 * L ≤ δ ^ 2 * n := by
    have hδ0 : δ ≠ 0 := hδ.ne'
    calc 32 * a ^ 2 * L = δ ^ 2 * (32 * a ^ 2 / δ ^ 2 * s * log (exp 1 * p / s)) := by
          rw [hL_def]; field_simp
      _ ≤ δ ^ 2 * n := mul_le_mul_of_nonneg_left hn (sq_nonneg δ)
  have hn0 : (0 : ℝ) < n := by nlinarith [(by positivity : 0 < 32 * a ^ 2 * L)]
  obtain ⟨ht, hthr, hexp⟩ :=
    rip_deviation_bounds (t := δ * √(n : ℝ) / (2 * a) - √(s : ℝ)) ha hδ hδ1 hn0 hs'.le hsL hnL rfl
  have hK : 12288 * (K : ℝ) ^ 2 ≤ a := by rw [ha_def]; linarith
  refine le_trans ?_ (measureReal_hasRIP_ge hindep hsub hvar hn0 hsp ht
    ((mul_le_mul_of_nonneg_right hK (by positivity)).trans hthr))
  -- `(e p / s)^s = exp L`, and `L - t² ≤ -δ² n / (32 a²)`.
  rw [← exp_log (pow_pos (mul_pos (div_pos (exp_pos 1) hs') hp) s), log_pow,
    div_mul_eq_mul_div, ← hL_def, mul_left_comm, ← exp_add]
  have : -(1 / (32 * a ^ 2)) * δ ^ 2 * n = -(δ ^ 2 * n / (32 * a ^ 2)) := by ring
  rw [this]
  gcongr
  linarith

/-- **Exact recovery from sub-Gaussian designs.** There are constants `C, c > 0` depending only
on `K` such that, if the design `X` has independent entries, each sub-Gaussian with variance
proxy `K²` and of second moment `1`, `s ≤ p` and `C s log (e p / s) ≤ n`, then with probability
at least `1 - 2 exp (-c n)` every vector supported on a set of at most `s` coordinates is the
unique basis pursuit solution for its measurements. -/
theorem basisPursuit_of_subgaussian (K : ℝ≥0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n p s : ℕ)
        (X : Ω → Matrix (Fin n) (Fin p) ℝ),
        iIndepFun (fun ij : Fin n × Fin p ↦ fun ω ↦ X ω ij.1 ij.2) μ →
        (∀ i j, HasSubgaussianMGF (fun ω ↦ X ω i j) (K ^ 2) μ) →
        (∀ i j, ∫ ω, X ω i j ^ 2 ∂μ = 1) →
        s ≤ p → C * s * log (exp 1 * p / s) ≤ n →
        1 - 2 * exp (-c * n) ≤ μ.real {ω | ∀ S : Finset (Fin p), S.card ≤ s →
          ∀ β : EuclideanSpace ℝ (Fin p), (∀ j ∉ S, β j = 0) →
            ∀ b, IsBasisPursuitSolution (X ω) (toEuclideanLin (X ω) β) b ↔ b = β} := by
  obtain ⟨C, c, hC, hc, hrip⟩ := rip_of_subgaussian K
  refine ⟨32 * C, c / 16, by positivity, by positivity, ?_⟩
  intro Ω _ μ n p s X hindep hsub hvar hsp hn
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  -- Apply `rip_of_subgaussian` at order `r = min (2s) p` with `δ = 1/4`; at order `p` every
  -- vector is sparse, so this is the restricted isometry property of order `2s`.
  set r := min (2 * s) p with hr_def
  have hrp : r ≤ p := min_le_right _ _
  have hrn : C / (1 / 4) ^ 2 * r * log (exp 1 * p / r) ≤ n := by
    refine le_trans ?_ hn
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp [hr_def]
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have hsr : (s : ℝ) ≤ r := by exact_mod_cast le_min (by omega) hsp
    have hr2s : (r : ℝ) ≤ 2 * s := by exact_mod_cast min_le_left (2 * s) p
    have hrp' : (r : ℝ) ≤ p := by exact_mod_cast hrp
    have hr0 : (0 : ℝ) < r := hs'.trans_le hsr
    have hlog : 0 ≤ log (exp 1 * p / r) := by
      refine log_nonneg ?_
      rw [le_div_iff₀ hr0, one_mul]
      nlinarith [add_one_le_exp (1 : ℝ)]
    have hp : (0 : ℝ) < p := hr0.trans_le hrp'
    have hmono : log (exp 1 * p / r) ≤ log (exp 1 * p / s) :=
      log_le_log (div_pos (by positivity) hr0)
        (div_le_div_of_nonneg_left (by positivity) hs' hsr)
    calc C / (1 / 4) ^ 2 * r * log (exp 1 * p / r) = 16 * C * (r * log (exp 1 * p / r)) := by
          ring
      _ ≤ 16 * C * (2 * s * log (exp 1 * p / s)) := by gcongr
      _ = 32 * C * s * log (exp 1 * p / s) := by ring
  have hR := hrip μ n p r X (1 / 4) hindep hsub hvar (by norm_num) (by norm_num) hrp hrn
  refine le_trans (le_of_eq ?_) (hR.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)))
  · ring_nf
  have h2s : HasRIP ((√(n : ℝ))⁻¹ • X ω) (2 * s) (1 / 4) :=
    (hasRIP_def _ _ _).2 fun x hx ↦ (hasRIP_def _ _ _).1 hω x
      (le_min hx (hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin p)))
  intro S hS β hβ b
  exact (hasRestrictedNullspace_iff_basisPursuit (X ω) S).1
    (hasRestrictedNullspace_of_rip (X ω) (by norm_num) h2s S hS) β hβ b

end TauCeti
