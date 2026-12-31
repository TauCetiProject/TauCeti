/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.RestrictedIsometry
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.InnerProductSpace.CoveringNumber
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.RestrictedIsometry.Net
import TauCeti.Analysis.SpecialFunctions.Choose
import TauCeti.Probability.RandomProjection.Gaussian

/-!
# The restricted isometry property from a concentration inequality

Let `B` be a random `m × N` matrix such that, for each fixed vector `x`, the squared length
`‖B x‖²` is close to `‖x‖²` with high probability:
`P(|‖B x‖² - ‖x‖²| > t ‖x‖²) ≤ 2 exp (-c t² m)` for `0 < t < 1`, with `c > 0`. Nothing else is
assumed about `B`: its entries need not be independent. Then `B` nearly preserves the lengths of all
`s`-sparse vectors at once: for `s ≤ N`, `0 < δ < 1` and `ε > 0` its restricted isometry constant
`δₛ` is at most `δ`, except with probability at most `ε`, as soon as

`m ≥ (2 / (3c)) δ⁻² (s (9 + 2 log (N / s)) + 2 log (2 / ε))`.

The proof has two union bounds. On a fixed set `S` of columns, the deviation of `‖B x‖²` on the unit
vectors supported on `S` is controlled by its values on a finite net
(`Matrix.restrictedGramDeviation_le_of_isCover`), which has at most `(1 + 2 / η) ^ #S` points. Then
one sums over the sets `S` of `s` columns, of which there are at most `(e N / s) ^ s`.

For a matrix `A` with independent standard Gaussian entries, `B = m^{-1/2} A` satisfies the
hypothesis with `c = 1/12`, by the distributional Johnson–Lindenstrauss lemma.

## Main results

* `TauCeti.measureReal_lt_restrictedGramDeviation_le`: the bound on one set `S` of columns, from a
  tail bound at the unit vectors supported on `S`.
* `TauCeti.measureReal_lt_restrictedIsometryConstant_le_of_restrictedGramDeviation`: the union
  bound over the sets of `s` columns, from a tail bound for the Gram deviation of each.
* `TauCeti.measureReal_lt_restrictedIsometryConstant_le`: the bound for `δₛ`, from a tail bound at
  the `s`-sparse unit vectors.
* `TauCeti.measureReal_lt_restrictedIsometryConstant_le_of_concentration`: the restricted isometry
  property from the concentration inequality, with explicit constants.
* `TauCeti.measureReal_lt_restrictedIsometryConstant_le_of_gaussian`: the restricted isometry
  property of `m^{-1/2} A` for a matrix `A` with independent standard Gaussian entries.
* `TauCeti.exists_restrictedIsometryConstant_le`: for `s ≤ N` and `δ > 0`, some real `m × N` matrix
  has `δₛ ≤ δ` as soon as `m > 8 δ⁻² (s (9 + 2 log (N / s)) + 2 log 2)`.

`TauCeti.rip_of_subgaussian` is the corresponding statement for matrices with independent
sub-Gaussian entries, with constants that are not explicit.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Thm 9.9 (p. 276) and Thm 9.11 (p. 278).
* R. Baraniuk, M. Davenport, R. DeVore and M. Wakin, *A simple proof of the restricted isometry
  property for random matrices*, Constr. Approx. 28 (2008), 253–263.
-/

public section

open MeasureTheory ProbabilityTheory Real Matrix Finset
open scoped NNReal

namespace TauCeti

variable {Ω m ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype m] [Fintype ι]
  [DecidableEq ι]

/-- **Gram deviation on one set of columns.** Let `B` be a random matrix and `S` a set of columns.
Let `t ≥ 0` and `p ≥ 0`. If for every unit vector `x` supported on `S` the probability that `‖B x‖²`
differs from `1` by more than `t` is at most `p`, then for `0 < η < 1/2` the probability that the
Gram matrix
`B_Sᵀ B_S` differs from the identity by more than `(1 - 2η)⁻¹ t` is at most `(1 + 2 / η) ^ #S * p`
(Foucart–Rauhut, proof of Thm 9.9). -/
theorem measureReal_lt_restrictedGramDeviation_le [IsFiniteMeasure μ] {B : Ω → Matrix m ι ℝ}
    {S : Finset ι} {η : ℝ≥0} (hη0 : η ≠ 0) (hη : η < 1 / 2) {t p : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p)
    (h : ∀ x : EuclideanSpace ℝ ι, ‖x‖ = 1 → (∀ i ∉ S, x i = 0) →
      μ.real {ω | t < |‖toEuclideanLin (B ω) x‖ ^ 2 - 1|} ≤ p) :
    μ.real {ω | (1 - 2 * (η : ℝ))⁻¹ * t < (B ω).restrictedGramDeviation S} ≤
      (1 + 2 / (η : ℝ)) ^ #S * p := by
  obtain ⟨N, hN, hcover, hcard⟩ := exists_finset_isCover_coordinateSphere (𝕜 := ℝ) S hη0
  rw [Module.finrank_self, one_mul] at hcard
  have hsub : {ω | (1 - 2 * (η : ℝ))⁻¹ * t < (B ω).restrictedGramDeviation S} ⊆
      ⋃ x ∈ N, {ω | t < |‖toEuclideanLin (B ω) x‖ ^ 2 - 1|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    refine hω.not_ge ((B ω).restrictedGramDeviation_le_of_isCover S hη
      (fun x hx ↦ ⟨(hN hx).1.le, (hN hx).2⟩) hcover ht fun x hx ↦ ?_)
    simpa [(hN hx).1] using hnot x hx
  calc _ ≤ ∑ x ∈ N, μ.real {ω | t < |‖toEuclideanLin (B ω) x‖ ^ 2 - 1|} :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ #N * p := by
        simpa using sum_le_card_nsmul N _ p fun x hx ↦ h x (hN hx).1 (hN hx).2
    _ ≤ (1 + 2 / (η : ℝ)) ^ #S * p := mul_le_mul_of_nonneg_right hcard hp

/-- **Union bound over supports.** Let `B` be a random matrix with `N ≥ s` columns. If for every
set `S` of `s` columns the Gram deviation `‖B_Sᵀ B_S - 1‖` exceeds `r` with probability at most `p`,
then the restricted isometry constant `δₛ` of `B` exceeds `r` with probability at most
`(e N / s) ^ s * p`. -/
theorem measureReal_lt_restrictedIsometryConstant_le_of_restrictedGramDeviation
    {B : Ω → Matrix m ι ℝ} {s : ℕ} (hs : s ≤ Fintype.card ι) {r p : ℝ}
    (h : ∀ S : Finset ι, #S = s → μ.real {ω | r < (B ω).restrictedGramDeviation S} ≤ p) :
    μ.real {ω | r < (B ω).restrictedIsometryConstant s} ≤
      (exp 1 / s * Fintype.card ι) ^ s * p := by
  obtain ⟨S₀, -, hS₀⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (by simpa using hs)
  have hp : 0 ≤ p := measureReal_nonneg.trans (h S₀ hS₀)
  -- `δₛ` exceeds `r` exactly when the Gram deviation of some set of `s` columns does.
  have hset : {ω | r < (B ω).restrictedIsometryConstant s} =
      ⋃ S ∈ powersetCard s (univ : Finset ι), {ω | r < (B ω).restrictedGramDeviation S} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_powersetCard_univ, exists_prop, ← not_le,
      restrictedIsometryConstant_le_iff_of_le_card hs, not_forall]
  have hchoose : ((Fintype.card ι).choose s : ℝ) ≤ (exp 1 / s * Fintype.card ι) ^ s :=
    (Nat.choose_le_exp_one_mul_div_pow _ s).trans_eq (by ring)
  calc _ ≤ ∑ S ∈ powersetCard s (univ : Finset ι),
          μ.real {ω | r < (B ω).restrictedGramDeviation S} :=
        hset ▸ measureReal_biUnion_finset_le _ _
    _ ≤ #(powersetCard s (univ : Finset ι)) * p := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun S hS ↦ h S (mem_powersetCard_univ.1 hS)
    _ ≤ _ := by
        rw [card_powersetCard, card_univ]
        gcongr

/-- **Restricted isometry constants from a tail bound at each sparse vector.** Let `B` be a random
matrix with `N ≥ s` columns, and let `t ≥ 0` and `p ≥ 0`. If for every `s`-sparse unit vector `x`
the probability that `‖B x‖²`
differs from `1` by more than `t` is at most `p`, then for `0 < η < 1/2` the probability that the
restricted isometry constant `δₛ` of `B` exceeds `(1 - 2η)⁻¹ t` is at most
`(e N / s) ^ s * ((1 + 2 / η) ^ s * p)`. -/
theorem measureReal_lt_restrictedIsometryConstant_le [IsFiniteMeasure μ] {B : Ω → Matrix m ι ℝ}
    {s : ℕ} (hs : s ≤ Fintype.card ι) {η : ℝ≥0} (hη0 : η ≠ 0) (hη : η < 1 / 2) {t p : ℝ}
    (ht : 0 ≤ t) (hp : 0 ≤ p)
    (h : ∀ x : EuclideanSpace ℝ ι, ‖x‖ = 1 → hammingNorm (WithLp.ofLp x) ≤ s →
      μ.real {ω | t < |‖toEuclideanLin (B ω) x‖ ^ 2 - 1|} ≤ p) :
    μ.real {ω | (1 - 2 * (η : ℝ))⁻¹ * t < (B ω).restrictedIsometryConstant s} ≤
      (exp 1 / s * Fintype.card ι) ^ s * ((1 + 2 / (η : ℝ)) ^ s * p) := by
  refine measureReal_lt_restrictedIsometryConstant_le_of_restrictedGramDeviation hs fun S hS ↦ ?_
  rw [← hS]
  refine measureReal_lt_restrictedGramDeviation_le hη0 hη ht hp fun x hx hxS ↦ h x hx ?_
  rw [← hS, hammingNorm]
  refine card_le_card fun i hi ↦ ?_
  by_contra hiS
  exact (mem_filter.1 hi).2 (hxS i hiS)

/-- `33 ≤ e ^ (7 / 2)`, where `33 = 1 + 2 / η` is the base of the net bound for `η = 1/16`. -/
private lemma thirtyThree_le_exp : (33 : ℝ) ≤ exp (7 / 2) := by
  refine le_of_sq_le_sq ?_ (exp_pos _).le
  rw [← exp_natCast_mul, show ((2 : ℕ) : ℝ) * (7 / 2) = (7 : ℕ) * 1 by norm_num, exp_natCast_mul]
  calc (33 : ℝ) ^ 2 ≤ 2.718 ^ 7 := by norm_num
    _ ≤ exp 1 ^ 7 := by gcongr; linarith [exp_one_gt_d9]

/-- The choice of the sample size: the lower bound on `m` in
`measureReal_lt_restrictedIsometryConstant_le_of_concentration` makes the union bound over the
supports and the `1/16`-nets, at deviation `7 δ / 8`, at most `ε`. -/
private lemma exp_pow_mul_pow_mul_exp_le {c δ ε m N : ℝ} {s : ℕ} (hc : 0 < c) (hδ : 0 < δ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hs : 1 ≤ s) (hsN : s ≤ N)
    (hm : 2 / (3 * c) / δ ^ 2 * (s * (9 + 2 * log (N / s)) + 2 * log (2 / ε)) ≤ m) :
    (exp 1 / s * N) ^ s * (33 ^ s * (2 * exp (-c * (7 / 8 * δ) ^ 2 * m))) ≤ ε := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hN : 0 < N := hs0.trans_le hsN
  have hL : 0 ≤ log (N / s) := log_nonneg ((one_le_div hs0).2 hsN)
  have hl : 0 ≤ log (2 / ε) := log_nonneg ((one_le_div hε0).2 (by linarith))
  set X := s * (9 + 2 * log (N / s)) + 2 * log (2 / ε)
  have hX0 : 0 ≤ X := by positivity
  -- The sample size condition reads `2 X / 3 ≤ c δ² m`, and `(7 / 8)² ≥ 3 / 4`.
  have hcm : 2 / 3 * X ≤ c * δ ^ 2 * m := by
    calc 2 / 3 * X = c * δ ^ 2 * (2 / (3 * c) / δ ^ 2 * X) := by field_simp
      _ ≤ c * δ ^ 2 * m := by gcongr
  have h1 : (exp 1 / s * N) ^ s = exp (s * (1 + log (N / s))) := by
    rw [exp_natCast_mul, exp_add, exp_log (by positivity)]
    ring
  have h2 : (33 : ℝ) ^ s ≤ exp (s * (7 / 2)) := by
    rw [exp_natCast_mul]
    gcongr
    exact thirtyThree_le_exp
  have h3 : (2 : ℝ) = ε * exp (log (2 / ε)) := by
    rw [exp_log (by positivity)]
    field_simp
  calc (exp 1 / s * N) ^ s * (33 ^ s * (2 * exp (-c * (7 / 8 * δ) ^ 2 * m)))
      ≤ exp (s * (1 + log (N / s))) * (exp (s * (7 / 2)) *
          (ε * exp (log (2 / ε)) * exp (-c * (7 / 8 * δ) ^ 2 * m))) := by
        rw [h1, ← h3]
        gcongr
    _ = ε * exp (s * (1 + log (N / s)) + s * (7 / 2) + log (2 / ε) +
          -c * (7 / 8 * δ) ^ 2 * m) := by
        simp only [exp_add]
        ring
    _ ≤ ε * 1 := by
        gcongr
        rw [exp_le_one_iff]
        linarith
    _ = ε := mul_one ε

/-- **The restricted isometry property from concentration** (Foucart–Rauhut, Thm 9.11). Let `B` be
a random `m × N` matrix such that `P(|‖B x‖² - ‖x‖²| > t ‖x‖²) ≤ 2 exp (-c t² m)` for every vector
`x` and every `0 < t < 1`, with `c > 0`. If `s ≤ N`, `0 < δ < 1`, `ε > 0` and
`m ≥ (2 / (3c)) δ⁻² (s (9 + 2 log (N / s)) + 2 log (2 / ε))`, then the restricted isometry
constant `δₛ` of `B` exceeds `δ` with probability at most `ε`. -/
theorem measureReal_lt_restrictedIsometryConstant_le_of_concentration [IsProbabilityMeasure μ]
    {B : Ω → Matrix m ι ℝ} {c : ℝ} (hc : 0 < c)
    (hconc : ∀ (x : EuclideanSpace ℝ ι) (t : ℝ), 0 < t → t < 1 →
      μ.real {ω | t * ‖x‖ ^ 2 < |‖toEuclideanLin (B ω) x‖ ^ 2 - ‖x‖ ^ 2|} ≤
        2 * exp (-c * t ^ 2 * Fintype.card m))
    {s : ℕ} (hs : s ≤ Fintype.card ι) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε)
    (hm : 2 / (3 * c) / δ ^ 2 *
      (s * (9 + 2 * log (Fintype.card ι / s)) + 2 * log (2 / ε)) ≤ Fintype.card m) :
    μ.real {ω | δ < (B ω).restrictedIsometryConstant s} ≤ ε := by
  -- The bound is trivial for `ε ≥ 1`, and at order `0`, where the constant is `0`.
  rcases le_or_gt 1 ε with hε1 | hε1
  · exact measureReal_le_one.trans hε1
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simpa [hδ0.not_gt] using hε.le
  -- Take a `1/16`-net, for which `1 - 2η = 7/8`, and the deviation `t = 7 δ / 8`.
  have hmain := measureReal_lt_restrictedIsometryConstant_le (μ := μ) (B := B) hs
    (η := 1 / 16) (by norm_num) (by rw [← NNReal.coe_lt_coe]; norm_num) (t := 7 / 8 * δ)
    (p := 2 * exp (-c * (7 / 8 * δ) ^ 2 * Fintype.card m)) (by positivity) (by positivity)
    fun x hx _ ↦ by simpa [hx] using hconc x (7 / 8 * δ) (by positivity) (by linarith)
  have hη : (1 - 2 * (((1 / 16 : ℝ≥0)) : ℝ))⁻¹ * (7 / 8 * δ) = δ := by
    push_cast
    ring
  have hnet : 1 + 2 / (((1 / 16 : ℝ≥0)) : ℝ) = 33 := by
    push_cast
    norm_num
  rw [hη, hnet] at hmain
  exact hmain.trans
    (exp_pow_mul_pow_mul_exp_le hc hδ0 hε hε1.le hs0 (by exact_mod_cast hs) hm)

/-- **The restricted isometry property of Gaussian matrices.** Let `A` be an `m × N` matrix with
independent standard Gaussian entries. If `s ≤ N`, `0 < δ < 1`, `ε > 0` and
`m ≥ 8 δ⁻² (s (9 + 2 log (N / s)) + 2 log (2 / ε))`, then the restricted isometry constant `δₛ`
of `m^{-1/2} A` exceeds `δ` with probability at most `ε`. -/
theorem measureReal_lt_restrictedIsometryConstant_le_of_gaussian {A : Ω → Matrix m ι ℝ}
    (hind : iIndepFun (fun (p : m × ι) ω ↦ A ω p.1 p.2) μ)
    (hlaw : ∀ p : m × ι, HasLaw (fun ω ↦ A ω p.1 p.2) (gaussianReal 0 1) μ)
    {s : ℕ} (hs : s ≤ Fintype.card ι) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε)
    (hm : 8 / δ ^ 2 *
      (s * (9 + 2 * log (Fintype.card ι / s)) + 2 * log (2 / ε)) ≤ Fintype.card m) :
    μ.real {ω | δ < ((√(Fintype.card m : ℝ))⁻¹ • A ω).restrictedIsometryConstant s} ≤ ε := by
  have := hind.isProbabilityMeasure
  refine measureReal_lt_restrictedIsometryConstant_le_of_concentration (c := 1 / 12)
    (by norm_num) (fun x t ht0 ht1 ↦ ?_) hs hδ0 hδ1 hε (by convert hm using 3; norm_num)
  have hx : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := (EuclideanSpace.dotProduct_ofLp_self x).symm
  have hAx (ω : Ω) : ‖toEuclideanLin ((√(Fintype.card m : ℝ))⁻¹ • A ω) x‖ ^ 2 =
      (Fintype.card m : ℝ)⁻¹ * ((A ω *ᵥ x.ofLp) ⬝ᵥ (A ω *ᵥ x.ofLp)) := by
    rw [map_smul, LinearMap.smul_apply, norm_smul, mul_pow, norm_inv,
      Real.norm_of_nonneg (sqrt_nonneg _), inv_pow, sq_sqrt (Nat.cast_nonneg _),
      ← EuclideanSpace.dotProduct_ofLp_self, ofLp_toLpLin]
  simp only [hx, hAx]
  refine (Probability.gaussian_jl_tail x.ofLp ht0.le hind hlaw).trans ?_
  -- For `t ≤ 1`, `(t² / 2 - t³ / 3) / 2 ≥ t² / 12`.
  gcongr 2 * exp ?_
  have hm0 : (0 : ℝ) ≤ Fintype.card m := Nat.cast_nonneg _
  have ht : t ^ 2 / 12 ≤ (t ^ 2 / 2 - t ^ 3 / 3) / 2 := by nlinarith [sq_nonneg t]
  nlinarith [mul_le_mul_of_nonneg_left ht hm0]

variable (m ι) in
/-- **Existence of matrices with small restricted isometry constants.** If `s ≤ N`, `δ > 0` and
`m > 8 δ⁻² (s (9 + 2 log (N / s)) + 2 log 2)`, then some real `m × N` matrix has restricted isometry
constant `δₛ ≤ δ`. -/
theorem exists_restrictedIsometryConstant_le {s : ℕ} (hs : s ≤ Fintype.card ι) {δ : ℝ}
    (hδ0 : 0 < δ)
    (hm : 8 / δ ^ 2 * (s * (9 + 2 * log (Fintype.card ι / s)) + 2 * log 2) < Fintype.card m) :
    ∃ A : Matrix m ι ℝ, A.restrictedIsometryConstant s ≤ δ := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · -- For `δ ≥ 1` the zero matrix will do.
    refine ⟨0, (hasRIP_iff_restrictedIsometryConstant_le hδ0.le).1
      ((hasRIP_def _ s δ).2 fun x _ ↦ ?_)⟩
    simp only [map_zero, LinearMap.zero_apply, norm_zero]
    constructor <;> nlinarith [sq_nonneg ‖x‖]
  -- The strict inequality leaves room for a failure probability `ε = exp (-r) < 1`.
  set X := s * (9 + 2 * log (Fintype.card ι / s)) + 2 * log 2
  set r := (δ ^ 2 / 8 * Fintype.card m - X) / 2 with hr
  have hr0 : 0 < r := by
    have h : 8 / δ ^ 2 * X = X / (δ ^ 2 / 8) := by field_simp
    rw [h, div_lt_iff₀' (by positivity)] at hm
    linarith
  have hlog : log (2 / exp (-r)) = log 2 + r := by
    rw [log_div two_ne_zero (exp_pos _).ne', log_exp, sub_neg_eq_add]
  -- Draw the entries from the product of standard Gaussian laws.
  let P : Measure (m × ι → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hbad := measureReal_lt_restrictedIsometryConstant_le_of_gaussian (μ := P)
    (A := fun ω ↦ Matrix.of fun i j ↦ ω (i, j)) (iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun q ↦ (measurePreserving_eval (fun _ : m × ι ↦ gaussianReal 0 1) q).hasLaw)
    hs hδ0 hδ1 (exp_pos (-r)) (by
      rw [hlog, show s * (9 + 2 * log (Fintype.card ι / s)) + 2 * (log 2 + r) =
        δ ^ 2 / 8 * Fintype.card m by rw [hr]; ring]
      exact le_of_eq (by field_simp))
  by_contra! h
  simp only [h, Set.ofPred_true, probReal_univ] at hbad
  exact (exp_lt_one_iff.2 (neg_lt_zero.2 hr0)).not_ge hbad

end TauCeti
