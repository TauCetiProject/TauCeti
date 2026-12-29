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
import TauCeti.Analysis.Matrix.RestrictedIsometry.SingularValues
import TauCeti.Analysis.SpecialFunctions.Choose
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import TauCeti.Probability.RandomMatrices.Ginibre.LowerTail

/-!
# The restricted isometry property of Gaussian matrices

Let `A` be an `m × N` matrix with independent standard Gaussian entries. For `s ≤ N`, `η > 0`
and `ε > 0`, if

`m ≥ 2 η⁻² (s log (e N / s) + log (2 / ε))`,

then the restricted isometry constant `δₛ` of `m^{-1/2} A` exceeds `2 (1 + γ) η + (1 + γ)² η²`, with
`γ = (2 log (e N / s))^{-1/2}`, with probability at most `ε`. In particular `δₛ ≤ δ`, except with
probability at most `ε`, as soon as `m ≥ 2 C² δ⁻² (s log (e N / s) + log (2 / ε))`, where
`C = 2 (1 + 2^{-1/2}) + (1 + 2^{-1/2})² ≈ 6.33` (so `2 C² ≈ 80.1`) and `0 < δ ≤ C`.

On one set `S` of `s` columns, `m^{-1/2} A_S` is a scaled `m × s` standard Gaussian matrix. Its
largest singular value exceeds `1 + √(s / m) + η`, and its smallest falls below
`1 - √(s / m) - η`, each with probability at most `exp (-m η² / 2)`; outside these events the Gram
deviation `‖m⁻¹ A_Sᵀ A_S - 1‖` is at most `2 u + u²` with `u = √(s / m) + η`
(`TauCeti.measureReal_lt_restrictedGramDeviation_le_of_gaussian`). A union bound over the at most
`(e N / s) ^ s` sets of `s` columns, with `√(s / m) ≤ γ η`, gives the theorem. Unlike the bound
from the concentration inequality,
`TauCeti.measureReal_lt_restrictedIsometryConstant_le_of_gaussian`, this route needs no net.

## Main results

* `TauCeti.measureReal_lt_restrictedGramDeviation_le_of_gaussian`: the tail of the Gram deviation
  of one set of columns of a scaled Gaussian matrix.
* `TauCeti.gaussian_restrictedIsometryConstant_tail`: the explicit restricted isometry property of
  Gaussian matrices.
* `TauCeti.gaussian_restrictedIsometryConstant_le`: the simplified form, `δₛ ≤ δ` with probability
  at least `1 - ε` for `m ≥ 2 C² δ⁻² (s log (e N / s) + log (2 / ε))`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Thm 9.27 (p. 292) and Remark 9.28 (pp. 292–293). There `m < N` and `η, ε, δ < 1` are
  also assumed; the proofs here do not need them.
-/

public section

open MeasureTheory ProbabilityTheory Real Matrix Finset EuclideanSpace
open scoped Matrix.Norms.L2Operator

namespace TauCeti

/-- The entries of `A` in the columns of `S`, for `A` with independent standard Gaussian entries,
form a standard Gaussian vector in `EuclideanSpace ℝ (m × S)`. -/
private lemma hasLaw_toLp_submatrix {Ω m ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype m] {A : Ω → Matrix m ι ℝ}
    (hind : iIndepFun (fun (p : m × ι) ω ↦ A ω p.1 p.2) μ)
    (hlaw : ∀ p : m × ι, HasLaw (fun ω ↦ A ω p.1 p.2) (gaussianReal 0 1) μ) (S : Finset ι) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun q : m × S ↦ A ω q.1 q.2)
      (stdGaussian (EuclideanSpace ℝ (m × S))) μ := by
  have hinj : Function.Injective fun q : m × S ↦ (q.1, (q.2 : ι)) := fun q q' h ↦ by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Subtype.ext h.2)
  exact HasLaw.toLp_stdGaussian ((hind.precomp hinj).hasLaw_pi fun q ↦ hlaw (q.1, (q.2 : ι)))

variable {Ω m ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype m] [Fintype ι]
  [DecidableEq ι]

/-- If `0 ≤ a < 1 + u` and `1 - u < b`, then `max (a² - 1) (1 - b²) ≤ 2 u + u²`. -/
private lemma max_sq_sub_one_le {a b u : ℝ} (ha : 0 ≤ a) (hau : a < 1 + u) (hbu : 1 - u < b) :
    max (a ^ 2 - 1) (1 - b ^ 2) ≤ 2 * u + u ^ 2 := by
  refine max_le ?_ ?_
  · nlinarith [mul_lt_mul'' hau hau ha ha]
  · rcases le_or_gt u 1 with h | h
    · nlinarith [mul_lt_mul'' hbu hbu (by linarith) (by linarith)]
    · nlinarith [sq_nonneg b]

omit [Fintype ι] in
/-- **The Gram deviation of one set of columns of a Gaussian matrix.** Let `A` be an `m × N` matrix
with independent standard Gaussian entries and `S` a set of columns. For `t ≥ 0` and
`u = √(#S / m) + t`, the Gram deviation `‖m⁻¹ A_Sᵀ A_S - 1‖` of the columns of `m^{-1/2} A` in `S`
exceeds `2 u + u²` with probability at most `2 exp (-m t² / 2)`. -/
theorem measureReal_lt_restrictedGramDeviation_le_of_gaussian {A : Ω → Matrix m ι ℝ}
    (hind : iIndepFun (fun (p : m × ι) ω ↦ A ω p.1 p.2) μ)
    (hlaw : ∀ p : m × ι, HasLaw (fun ω ↦ A ω p.1 p.2) (gaussianReal 0 1) μ)
    (S : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 2 * (√(#S / Fintype.card m : ℝ) + t) + (√(#S / Fintype.card m : ℝ) + t) ^ 2 <
        ((√(Fintype.card m : ℝ))⁻¹ • A ω).restrictedGramDeviation S} ≤
      2 * exp (-(Fintype.card m : ℝ) * t ^ 2 / 2) := by
  have := hind.isProbabilityMeasure
  set M : ℝ := (Fintype.card m : ℝ)
  set r := √((#S : ℝ) / M)
  have hr : 0 ≤ r := sqrt_nonneg _
  rcases S.eq_empty_or_nonempty with rfl | hS
  · -- On the empty set of columns the Gram deviation is `0`, and the event is empty.
    have hpos : ¬ (2 * (r + t) + (r + t) ^ 2 < 0) := not_lt.2 (by positivity)
    simp only [restrictedGramDeviation_empty, NNReal.coe_zero, hpos, Set.ofPred_false,
      measureReal_empty]
    positivity
  have : Nonempty S := hS.coe_sort
  -- The columns in `S` form an `m × #S` matrix of independent standard Gaussians.
  set X : Ω → EuclideanSpace ℝ (m × S) := fun ω ↦ WithLp.toLp 2 fun q ↦ A ω q.1 q.2
  have hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (m × S))) μ :=
    hasLaw_toLp_submatrix hind hlaw S
  have hsub (ω : Ω) : ((√M)⁻¹ • A ω).submatrix id (Subtype.val : S → ι) =
      (√(Fintype.card m : ℝ))⁻¹ • toMatrix (X ω) := by
    ext i j
    simp [X, M]
  have hcard : (Fintype.card S : ℝ) = #S := by simp
  -- Outside the two singular value events the Gram deviation is at most `2 u + u²`.
  have hevent : {ω | 2 * (r + t) + (r + t) ^ 2 <
      (((√M)⁻¹ • A ω).restrictedGramDeviation S : ℝ)} ⊆
      X ⁻¹' {x | 1 + √((Fintype.card S : ℝ) / Fintype.card m) + t ≤
        (toEuclideanLin ((√(Fintype.card m : ℝ))⁻¹ • toMatrix x)).singularValues 0} ∪
      X ⁻¹' {x | (toEuclideanLin ((√(Fintype.card m : ℝ))⁻¹ • toMatrix x)).singularValues
        (Fintype.card S - 1) ≤ 1 - √((Fintype.card S : ℝ) / Fintype.card m) - t} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_le, hcard] at hnot
    simp only [Set.mem_ofPred_eq] at hω
    obtain ⟨hup, hlo⟩ := hnot
    have hdev := ((√M)⁻¹ • A ω).restrictedGramDeviation_le_max S
    rw [hsub, LinearMap.minimalStretch_def, finrank_euclideanSpace] at hdev
    generalize toEuclideanLin ((√(Fintype.card m : ℝ))⁻¹ • toMatrix (X ω)) = T at hup hlo hdev
    exact hω.not_ge (hdev.trans (max_sq_sub_one_le (T.singularValues_nonneg 0)
      (by linarith) (by linarith)))
  -- Each of the two events has probability at most `exp (-m t² / 2)`.
  have hpre (T : Set (EuclideanSpace ℝ (m × S))) :
      μ.real (X ⁻¹' T) ≤ (stdGaussian (EuclideanSpace ℝ (m × S))).real T := by
    rw [← hX.map_eq]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hX.aemeasurable T)
  calc _ ≤ μ.real (X ⁻¹' _) + μ.real (X ⁻¹' _) :=
        (measureReal_mono hevent).trans (measureReal_union_le _ _)
    _ ≤ exp (-M * t ^ 2 / 2) + exp (-M * t ^ 2 / 2) :=
        add_le_add ((hpre _).trans (Probability.singularValues_toMatrix_upper_tail_of_fintype ht))
          ((hpre _).trans (Probability.singularValues_toMatrix_lower_tail_of_fintype ht))
    _ = 2 * exp (-M * t ^ 2 / 2) := by ring

/-- `log (e N / s) ≥ 1` for `0 < s ≤ N`. -/
private lemma one_le_log_exp_one_mul_div {s N : ℝ} (hs : 0 < s) (hsN : s ≤ N) :
    1 ≤ log (exp 1 * N / s) := by
  have hN := hs.trans_le hsN
  rw [le_log_iff_exp_le (by positivity), mul_div_assoc]
  exact le_mul_of_one_le_right (exp_pos 1).le ((one_le_div hs).2 hsN)

/-- The choice of the sample size in `TauCeti.gaussian_restrictedIsometryConstant_tail`: it makes
the union bound over the sets of `s` columns at most `ε`, and `√(s / m) ≤ γ η`. -/
private lemma sample_size_bounds {s : ℕ} {N M η ε : ℝ} (hs : 1 ≤ s) (hsN : (s : ℝ) ≤ N)
    (hη : 0 < η) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm : 2 / η ^ 2 * (s * log (exp 1 * N / s) + log (2 / ε)) ≤ M) :
    (exp 1 * N / s) ^ s * (2 * exp (-M * η ^ 2 / 2)) ≤ ε ∧
      √(s / M) ≤ (√(2 * log (exp 1 * N / s)))⁻¹ * η := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hN : 0 < N := hs0.trans_le hsN
  set L := log (exp 1 * N / s)
  have hL : 1 ≤ L := one_le_log_exp_one_mul_div hs0 hsN
  have hl : 0 < log (2 / ε) := log_pos (by rw [lt_div_iff₀ hε0]; linarith)
  -- The sample size condition reads `s L + log (2 / ε) ≤ M η² / 2`.
  have hX : s * L + log (2 / ε) ≤ M * η ^ 2 / 2 := by
    have h := hm
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
    linarith
  refine ⟨?_, ?_⟩
  · have h1 : (exp 1 * N / s) ^ s = exp (s * L) := by
      rw [exp_natCast_mul, exp_log (by positivity)]
    calc (exp 1 * N / s) ^ s * (2 * exp (-M * η ^ 2 / 2))
        = ε * exp (s * L + log (2 / ε) + -M * η ^ 2 / 2) := by
          rw [exp_add, exp_add, exp_log (by positivity), h1]
          field_simp
      _ ≤ ε * 1 := by
          gcongr
          rw [exp_le_one_iff]
          linarith
      _ = ε := mul_one ε
  · have hM : 0 < M := by
      by_contra! hM
      nlinarith [sq_nonneg η]
    calc √(s / M) ≤ √(η ^ 2 / (2 * L)) := by
          refine sqrt_le_sqrt ?_
          rw [div_le_div_iff₀ hM (by positivity)]
          nlinarith
      _ = (√(2 * L))⁻¹ * η := by
          rw [sqrt_div (sq_nonneg η), sqrt_sq hη.le, div_eq_inv_mul]

/-- **The restricted isometry property of Gaussian matrices** (Foucart–Rauhut, Thm 9.27). Let `A`
be an `m × N` matrix with independent standard Gaussian entries. If `s ≤ N`, `η > 0`, `ε > 0` and
`m ≥ 2 η⁻² (s log (e N / s) + log (2 / ε))`, then the restricted isometry constant `δₛ` of
`m^{-1/2} A` exceeds `2 (1 + γ) η + (1 + γ)² η²`, where `γ = (2 log (e N / s))^{-1/2}`, with
probability at most `ε`. -/
theorem gaussian_restrictedIsometryConstant_tail {A : Ω → Matrix m ι ℝ}
    (hind : iIndepFun (fun (p : m × ι) ω ↦ A ω p.1 p.2) μ)
    (hlaw : ∀ p : m × ι, HasLaw (fun ω ↦ A ω p.1 p.2) (gaussianReal 0 1) μ)
    {s : ℕ} (hs : s ≤ Fintype.card ι) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hm : 2 / η ^ 2 * (s * log (exp 1 * Fintype.card ι / s) + log (2 / ε)) ≤ Fintype.card m) :
    μ.real {ω | 2 * (1 + (√(2 * log (exp 1 * Fintype.card ι / s)))⁻¹) * η +
        (1 + (√(2 * log (exp 1 * Fintype.card ι / s)))⁻¹) ^ 2 * η ^ 2 <
        ((√(Fintype.card m : ℝ))⁻¹ • A ω).restrictedIsometryConstant s} ≤ ε := by
  have := hind.isProbabilityMeasure
  set γ := (√(2 * log (exp 1 * Fintype.card ι / s)))⁻¹
  have hγ : 0 ≤ γ := inv_nonneg.2 (sqrt_nonneg _)
  -- The bound is trivial for `ε ≥ 1`, and at order `0`, where the constant is `0`.
  rcases le_or_gt 1 ε with hε1 | hε1
  · exact measureReal_le_one.trans hε1
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · have hpos : ¬ (2 * (1 + γ) * η + (1 + γ) ^ 2 * η ^ 2 < 0) := not_lt.2 (by positivity)
    simp only [restrictedIsometryConstant_zero, hpos, Set.ofPred_false, measureReal_empty]
    exact hε.le
  set M : ℝ := (Fintype.card m : ℝ)
  set u := √((s : ℝ) / M) + η
  obtain ⟨hunion, hroot⟩ := sample_size_bounds (s := s) (M := M) hs0
    (by exact_mod_cast hs) hη hε hε1 hm
  -- `2 u + u² ≤ 2 (1 + γ) η + (1 + γ)² η²`, since `0 ≤ u ≤ (1 + γ) η`.
  have hu : 2 * u + u ^ 2 ≤ 2 * (1 + γ) * η + (1 + γ) ^ 2 * η ^ 2 := by
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ (1 + γ) * η := by linarith
    nlinarith [mul_le_mul hu1 hu1 hu0 (hu0.trans hu1)]
  -- If `δₛ` is large, some set of `s` columns has a large Gram deviation.
  have hsub : {ω | 2 * (1 + γ) * η + (1 + γ) ^ 2 * η ^ 2 <
      ((√M)⁻¹ • A ω).restrictedIsometryConstant s} ⊆
      ⋃ S ∈ powersetCard s (univ : Finset ι),
        {ω | 2 * (√(#S / M) + η) + (√(#S / M) + η) ^ 2 <
          (((√M)⁻¹ • A ω).restrictedGramDeviation S : ℝ)} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, mem_powersetCard_univ, Set.mem_ofPred_eq, not_exists,
      not_lt] at hnot hω
    refine hω.not_ge ((restrictedIsometryConstant_le_iff_of_le_card hs).2 fun S hS ↦ ?_)
    have := hnot S hS
    rw [hS] at this
    exact this.trans hu
  calc _ ≤ ∑ S ∈ powersetCard s (univ : Finset ι),
          μ.real {ω | 2 * (√(#S / M) + η) + (√(#S / M) + η) ^ 2 <
            (((√M)⁻¹ • A ω).restrictedGramDeviation S : ℝ)} :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ #(powersetCard s (univ : Finset ι)) * (2 * exp (-M * η ^ 2 / 2)) := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun S _ ↦
          measureReal_lt_restrictedGramDeviation_le_of_gaussian hind hlaw S hη.le
    _ ≤ (exp 1 * Fintype.card ι / s) ^ s * (2 * exp (-M * η ^ 2 / 2)) := by
        rw [card_powersetCard, card_univ]
        gcongr
        exact Nat.choose_le_exp_one_mul_div_pow _ _
    _ ≤ ε := hunion

/-- **The simplified Gaussian bound** (Foucart–Rauhut, Remark 9.28). Let `A` be an `m × N` matrix
with independent standard Gaussian entries, and let `C = 2 (1 + 2^{-1/2}) + (1 + 2^{-1/2})²`. If
`s ≤ N`, `0 < δ ≤ C`, `ε > 0` and `m ≥ 2 C² δ⁻² (s log (e N / s) + log (2 / ε))`, then the
restricted isometry constant `δₛ` of `m^{-1/2} A` exceeds `δ` with probability at most `ε`. -/
theorem gaussian_restrictedIsometryConstant_le {A : Ω → Matrix m ι ℝ}
    (hind : iIndepFun (fun (p : m × ι) ω ↦ A ω p.1 p.2) μ)
    (hlaw : ∀ p : m × ι, HasLaw (fun ω ↦ A ω p.1 p.2) (gaussianReal 0 1) μ)
    {s : ℕ} (hs : s ≤ Fintype.card ι) {δ ε : ℝ} (hδ : 0 < δ)
    (hδC : δ ≤ 2 * (1 + (√2)⁻¹) + (1 + (√2)⁻¹) ^ 2) (hε : 0 < ε)
    (hm : 2 * (2 * (1 + (√2)⁻¹) + (1 + (√2)⁻¹) ^ 2) ^ 2 / δ ^ 2 *
      (s * log (exp 1 * Fintype.card ι / s) + log (2 / ε)) ≤ Fintype.card m) :
    μ.real {ω | δ < ((√(Fintype.card m : ℝ))⁻¹ • A ω).restrictedIsometryConstant s} ≤ ε := by
  have := hind.isProbabilityMeasure
  -- At order `0` the constant is `0` and the event is empty.
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp only [restrictedIsometryConstant_zero, not_lt.2 hδ.le, Set.ofPred_false,
      measureReal_empty]
    exact hε.le
  -- Apply the explicit bound with `η = δ / C ≤ 1`, for which `γ ≤ 2^{-1/2}`.
  set C := 2 * (1 + (√2)⁻¹) + (1 + (√2)⁻¹) ^ 2
  have hC : 0 < C := by positivity
  set η := δ / C
  have hη : 0 < η := div_pos hδ hC
  have hη1 : η ≤ 1 := (div_le_one hC).2 hδC
  set γ := (√(2 * log (exp 1 * Fintype.card ι / s)))⁻¹
  have hγ : γ ≤ (√2)⁻¹ := by
    have hL := one_le_log_exp_one_mul_div (N := Fintype.card ι) (s := s) (by exact_mod_cast hs0)
      (by exact_mod_cast hs)
    exact inv_anti₀ (by positivity) (sqrt_le_sqrt (by linarith))
  have hbound : 2 * (1 + γ) * η + (1 + γ) ^ 2 * η ^ 2 ≤ δ := by
    have hη2 : η ^ 2 ≤ η := by nlinarith
    calc 2 * (1 + γ) * η + (1 + γ) ^ 2 * η ^ 2
        ≤ 2 * (1 + (√2)⁻¹) * η + (1 + (√2)⁻¹) ^ 2 * η := by gcongr
      _ = C * η := by ring
      _ = δ := mul_div_cancel₀ δ hC.ne'
  refine (measureReal_mono (fun ω hω ↦ hbound.trans_lt hω) (measure_ne_top _ _)).trans
    (gaussian_restrictedIsometryConstant_tail hind hlaw hs hη hε (le_of_eq_of_le ?_ hm))
  rw [div_pow, div_div_eq_mul_div]

end TauCeti
