/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Minimax.GaussianLocation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.InformationTheory.Hamming
import TauCeti.Statistics.HighDimensional.Minimax.SparseRegressionPacking

/-!
# The minimax lower bound for sparse regression

Let `X` be a linear design with `p` columns such that `clo ‖β‖ ≤ ‖X β‖ ≤ chi ‖β‖` for every `β`
with at most `2 D` nonzero coordinates. In the Gaussian model `Y = f + σ ξ` with `f = X β` for a
`β` with exactly `D` nonzero coordinates, the minimax risk for the loss `‖f̂ - f‖²` is at least
`c (clo / chi)² σ² D log (p / (5 D))` with the universal constant `c = 1 / (128 log 2)`.

The proof has two regimes. If `(D / 2) log (p / (5 D)) ≥ 4 log 2`, Fano's method is applied to
the images `X (a ω)` of a packing `ω` of the `D`-sparse binary vectors, with
`a² = σ² log (p / (5 D)) / (4 chi²)`: the images are separated by `clo² a² D`, their divergence
to the law at `0` is at most a quarter of the logarithm of their number, and there are at least
`16` of them, which gives the risk `(clo / chi)² σ² D log (p / (5 D)) / 32`. Otherwise
`D log (p / (5 D)) < 8 log 2`, and Le Cam's two-point method is applied to `X β₀` and
`X (β₀ + (σ / chi) eⱼ)` with `j` in the support of `β₀`, of divergence at most `1 / 2`, which
gives the risk `(clo / chi)² σ² / 16`.

## Main results

* `LinearMap.ofReal_le_minimaxRisk_sparse_image`: the lower bound for a linear design between
  Euclidean spaces, with the constant `1 / (128 log 2)`.
* `TauCeti.sparse_regression_lower`: the lower bound for a matrix design with a universal
  constant.

## References

* C. Giraud, *Introduction to High-Dimensional Statistics*, 2nd ed., Chapman and Hall/CRC, 2021,
  Theorem 3.5, p. 64, where the constant is `e / (4 (2 e + 1)²)` and the proof uses Birgé's
  lemma in place of Fano's method.
-/

public section

namespace TauCeti

open Function in
/-- For `1 ≤ D ≤ card ι` and `0 ≤ t` there are two vectors with exactly `D` nonzero coordinates
that differ by `t` in one coordinate. -/
private theorem exists_hammingNorm_eq_sub_eq_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℕ} (hD1 : 1 ≤ D) (hD : D ≤ Fintype.card ι) {t : ℝ} (ht : 0 ≤ t) :
    ∃ (β₀ β₁ : EuclideanSpace ℝ ι) (j : ι), hammingNorm (WithLp.ofLp β₀) = D ∧
      hammingNorm (WithLp.ofLp β₁) = D ∧ β₁ - β₀ = EuclideanSpace.single j t := by
  obtain ⟨C, ⟨x, hx⟩, hmem, -, -⟩ := exists_sparse_packing hD
  obtain ⟨h01, hxD⟩ := hmem x hx
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.1 (hammingNorm_ne_zero_iff.1 (by omega))
  have hj1 : x j = 1 := (h01 j).resolve_left hj
  refine ⟨WithLp.toLp 2 x, WithLp.toLp 2 (x + Pi.single j t), j, hxD, ?_, ?_⟩
  · rw [← hxD]
    refine hammingNorm_eq_hammingNorm_of_support_eq (Set.ext fun i ↦ ?_)
    rcases eq_or_ne i j with rfl | hij
    · simp only [mem_support, Pi.add_apply, Pi.single_eq_same, hj1]
      exact iff_of_true (by positivity) one_ne_zero
    · simp only [mem_support, Pi.add_apply, Pi.single_eq_of_ne hij, add_zero]
  · rw [← WithLp.toLp_sub, add_sub_cancel_left]
    rfl

end TauCeti

namespace LinearMap

open TauCeti MeasureTheory ProbabilityTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (X : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) {D : ℕ} {clo chi σ : ℝ}

/-- If `log (p / (5 D))` is positive then `0 < D` and `5 D < p`. -/
private theorem pos_and_five_mul_lt_of_log_pos {p : ℝ} {D : ℕ}
    (h : 0 < Real.log (p / (5 * D))) (hp : 0 ≤ p) : (0 : ℝ) < D ∧ 5 * D < p := by
  have hD : (0 : ℝ) < D := by
    rcases Nat.eq_zero_or_pos D with rfl | h'
    · simp at h
    · exact_mod_cast h'
  have h1 := (Real.log_pos_iff (by positivity)).1 h
  rw [lt_div_iff₀ (by positivity), one_mul] at h1
  exact ⟨hD, h1⟩

/-- The arithmetic of the Fano regime. -/
private theorem sparse_fano_arith {clo chi σ L d ℓ a : ℝ} (hchi : 0 < chi) (hσ : σ ≠ 0)
    (hL : 0 ≤ L) (hd : 0 ≤ d) (h1 : d / 2 * L ≤ ℓ) (h2 : 4 * Real.log 2 ≤ ℓ)
    (ha : a ^ 2 = σ ^ 2 * L / (4 * chi ^ 2)) :
    (clo / chi) ^ 2 * σ ^ 2 * d * L / 32 ≤
      (√(clo ^ 2 * a ^ 2 * d) / 2) ^ 2 *
        (1 - (chi ^ 2 * a ^ 2 * d / (2 * σ ^ 2) + Real.log 2) / ℓ) := by
  have hℓ : 0 < ℓ := lt_of_lt_of_le (by positivity) h2
  have hY : (chi ^ 2 * a ^ 2 * d / (2 * σ ^ 2) + Real.log 2) / ℓ ≤ 1 / 2 := by
    rw [div_le_iff₀ hℓ, ha]
    have : chi ^ 2 * (σ ^ 2 * L / (4 * chi ^ 2)) * d / (2 * σ ^ 2) = d / 2 * L / 4 := by
      field_simp
    linarith
  have hs : (√(clo ^ 2 * a ^ 2 * d) / 2) ^ 2 = clo ^ 2 * a ^ 2 * d / 4 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  rw [ha] at hY
  rw [hs, ha]
  calc (clo / chi) ^ 2 * σ ^ 2 * d * L / 32
      = clo ^ 2 * (σ ^ 2 * L / (4 * chi ^ 2)) * d / 4 * (1 / 2) := by
        field_simp
        ring
    _ ≤ _ := by
        gcongr
        linarith

/-- The Fano regime of the lower bound for sparse regression. -/
private theorem ofReal_le_minimaxRisk_sparse_of_log_ge (hclo : 0 < clo) (hchi : 0 < chi)
    (hσ : σ ≠ 0)
    (hX : ∀ β : EuclideanSpace ℝ ι, hammingNorm (WithLp.ofLp β) ≤ 2 * D →
      clo * ‖β‖ ≤ ‖X β‖ ∧ ‖X β‖ ≤ chi * ‖β‖)
    (hlog : 4 * Real.log 2 ≤ D / 2 * Real.log (Fintype.card ι / (5 * D))) :
    ENNReal.ofReal ((clo / chi) ^ 2 * σ ^ 2 * D * Real.log (Fintype.card ι / (5 * D)) / 32) ≤
      minimaxRisk
        (fun (f : {f : EuclideanSpace ℝ κ // ∃ β : EuclideanSpace ℝ ι,
            hammingNorm (WithLp.ofLp β) = D ∧ f = X β}) (a : EuclideanSpace ℝ κ) ↦
          ENNReal.ofReal (‖a - f.val‖ ^ 2))
        ((gaussianLocationKernel (EuclideanSpace ℝ κ) σ).comap Subtype.val
          measurable_subtypeVal) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL : 0 < Real.log (Fintype.card ι / (5 * D)) := by
    by_contra h
    nlinarith [not_lt.1 h, (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  obtain ⟨hD, hlt⟩ := pos_and_five_mul_lt_of_log_pos hL (Nat.cast_nonneg _)
  have hDp : D ≤ Fintype.card ι := by
    have : (D : ℝ) ≤ Fintype.card ι := by linarith
    exact_mod_cast this
  have hL4 : Real.log (Fintype.card ι / (5 * D)) ≤ Real.log (Fintype.card ι / (4 * D)) :=
    Real.log_le_log (div_pos (by linarith) (by positivity)) (by gcongr; norm_num)
  set L := Real.log (Fintype.card ι / (5 * D))
  have ha2 : (σ * √L / (2 * chi)) ^ 2 = σ ^ 2 * L / (4 * chi ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hL.le]
    ring
  obtain ⟨C, -, hmem, hsep, hcard⟩ := X.exists_sparse_image_packing hDp
    (a := σ * √L / (2 * chi))
    (div_ne_zero (mul_ne_zero hσ (Real.sqrt_ne_zero'.2 hL)) (by positivity)) hclo
    (fun b hb ↦ (hX b hb).1) fun b hb ↦ (hX b (by omega)).2
  have hℓ : D / 2 * L ≤ Real.log C.card := le_trans (by gcongr) hcard
  have hC : 2 ≤ C.card := by
    by_contra h
    have : Real.log C.card ≤ 0 :=
      Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast (by omega : C.card ≤ 1))
    linarith
  refine le_trans (ENNReal.ofReal_le_ofReal
    (sparse_fano_arith (clo := clo) hchi hσ hL.le hD.le hℓ (hlog.trans hℓ) ha2))
    (minimaxRisk_gaussianLocationKernel_ge_of_fano hσ
      (fun f hf ↦ (hmem f hf).1.imp fun b hb ↦ ⟨hb.1, hb.2.symm⟩) hC (by positivity)
      (fun f hf g hg hfg ↦ ?_) 0 fun f hf ↦ by simpa using (hmem f hf).2)
  beta_reduce
  rw [mul_div_cancel₀ _ two_ne_zero, dist_eq_norm]
  exact (Real.sqrt_le_sqrt (hsep hf hg hfg).le).trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- The two-point regime of the lower bound for sparse regression. -/
private theorem ofReal_le_minimaxRisk_sparse_two_point (hclo : 0 ≤ clo) (hchi : 0 < chi)
    (hσ : σ ≠ 0)
    (hX : ∀ β : EuclideanSpace ℝ ι, hammingNorm (WithLp.ofLp β) ≤ 2 * D →
      clo * ‖β‖ ≤ ‖X β‖ ∧ ‖X β‖ ≤ chi * ‖β‖)
    (hD1 : 1 ≤ D) (hD : D ≤ Fintype.card ι) :
    ENNReal.ofReal ((clo / chi) ^ 2 * σ ^ 2 / 16) ≤
      minimaxRisk
        (fun (f : {f : EuclideanSpace ℝ κ // ∃ β : EuclideanSpace ℝ ι,
            hammingNorm (WithLp.ofLp β) = D ∧ f = X β}) (a : EuclideanSpace ℝ κ) ↦
          ENNReal.ofReal (‖a - f.val‖ ^ 2))
        ((gaussianLocationKernel (EuclideanSpace ℝ κ) σ).comap Subtype.val
          measurable_subtypeVal) := by
  classical
  obtain ⟨β₀, β₁, j, h₀, h₁, hsub⟩ :=
    exists_hammingNorm_eq_sub_eq_single hD1 hD (t := |σ| / chi) (by positivity)
  have hs := hX (EuclideanSpace.single j (|σ| / chi))
    ((hammingNorm_single_le_one j _).trans (by omega))
  rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity), mul_div_cancel₀ _ hchi.ne'] at hs
  have hdist : dist (X β₀) (X β₁) = ‖X (EuclideanSpace.single j (|σ| / chi))‖ := by
    rw [dist_comm, dist_eq_norm, ← map_sub, hsub]
  have hsqrt : √((1 / 2 : ℝ) / 2) = 1 / 2 := by
    rw [show ((1 / 2 : ℝ) / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (minimaxRisk_gaussianLocationKernel_ge_of_klDiv hσ ⟨β₀, h₀, rfl⟩ ⟨β₁, h₁, rfl⟩
      (s := clo * (|σ| / chi) / 2) (α := 1 / 2) (by positivity)
      (by rw [hdist]; linarith [hs.1]) ?_)
  · rw [hsqrt]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    rw [← sq_abs σ]
    ring
  · rw [← dist_eq_norm, hdist, div_le_iff₀ (by positivity)]
    calc ‖X (EuclideanSpace.single j (|σ| / chi))‖ ^ 2 ≤ |σ| ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hs.2 2
      _ = 1 / 2 * (2 * σ ^ 2) := by rw [sq_abs]; ring

/-- **The minimax lower bound for sparse regression.** Let `X` be a linear design with
`clo ‖β‖ ≤ ‖X β‖ ≤ chi ‖β‖` for every `β` with at most `2 D` nonzero coordinates, `0 ≤ clo`.
In the Gaussian model `Y = f + σ ξ` with `f = X β` for a `β` with exactly `D` nonzero
coordinates, the minimax risk for the squared distance is at least
`(clo / chi) ^ 2 σ ^ 2 D log (p / (5 D)) / (128 log 2)`, where `p` is the number of columns. The
bound is `0` when `p ≤ 5 D`. -/
theorem ofReal_le_minimaxRisk_sparse_image (hclo : 0 ≤ clo)
    (hX : ∀ β : EuclideanSpace ℝ ι, hammingNorm (WithLp.ofLp β) ≤ 2 * D →
      clo * ‖β‖ ≤ ‖X β‖ ∧ ‖X β‖ ≤ chi * ‖β‖) (σ : ℝ) :
    ENNReal.ofReal ((128 * Real.log 2)⁻¹ * (clo / chi) ^ 2 * σ ^ 2 * D *
        Real.log (Fintype.card ι / (5 * D))) ≤
      minimaxRisk
        (fun (f : {f : EuclideanSpace ℝ κ // ∃ β : EuclideanSpace ℝ ι,
            hammingNorm (WithLp.ofLp β) = D ∧ f = X β}) (a : EuclideanSpace ℝ κ) ↦
          ENNReal.ofReal (‖a - f.val‖ ^ 2))
        ((gaussianLocationKernel (EuclideanSpace ℝ κ) σ).comap Subtype.val
          measurable_subtypeVal) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases le_or_gt (Real.log (Fintype.card ι / (5 * D))) 0 with hL | hL
  · exact (ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hL)).trans_le zero_le
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  rcases hclo.eq_or_lt with rfl | hclo
  · simp
  obtain ⟨hD, hlt⟩ := pos_and_five_mul_lt_of_log_pos hL (Nat.cast_nonneg _)
  have hD1 : 1 ≤ D := by exact_mod_cast hD
  have hDp : D ≤ Fintype.card ι := by
    have : (D : ℝ) ≤ Fintype.card ι := by linarith
    exact_mod_cast this
  obtain ⟨j⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hchi : 0 < chi := by
    have h := hX (EuclideanSpace.single j 1) ((hammingNorm_single_le_one j _).trans (by omega))
    rw [PiLp.norm_single, norm_one, mul_one, mul_one] at h
    linarith [h.1, h.2]
  have hc : (128 * Real.log 2)⁻¹ ≤ 1 / 32 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [Real.log_two_gt_d9]
  by_cases hlog : 4 * Real.log 2 ≤ D / 2 * Real.log (Fintype.card ι / (5 * D))
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (ofReal_le_minimaxRisk_sparse_of_log_ge X hclo hchi hσ hX hlog)
    have hA : 0 ≤ (clo / chi) ^ 2 * σ ^ 2 * D * Real.log (Fintype.card ι / (5 * D)) := by
      positivity
    linarith [mul_le_mul_of_nonneg_right hc hA]
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (ofReal_le_minimaxRisk_sparse_two_point X hclo.le hchi hσ hX hD1 hDp)
    have hDL : D * Real.log (Fintype.card ι / (5 * D)) ≤ 8 * Real.log 2 := by linarith
    calc (128 * Real.log 2)⁻¹ * (clo / chi) ^ 2 * σ ^ 2 * D * Real.log (Fintype.card ι / (5 * D))
        = (128 * Real.log 2)⁻¹ * ((clo / chi) ^ 2 * σ ^ 2) *
            (D * Real.log (Fintype.card ι / (5 * D))) := by ring
      _ ≤ (128 * Real.log 2)⁻¹ * ((clo / chi) ^ 2 * σ ^ 2) * (8 * Real.log 2) := by gcongr
      _ = (clo / chi) ^ 2 * σ ^ 2 / 16 := by
        field_simp
        norm_num

end LinearMap

namespace TauCeti

open MeasureTheory ProbabilityTheory

/-- **The minimax lower bound for sparse regression** (Giraud, Theorem 3.5, with a universal
constant). There is a universal `c > 0` such that, for every `n × p` design `X` with
`clo ‖β‖ ≤ ‖X β‖ ≤ chi ‖β‖` on the vectors with at most `2 Dmax` nonzero coordinates and every
`D ≤ Dmax`, the minimax risk for the loss `‖f̂ - f‖²` in the model `Y = f + σ ξ`, with `f = X β`
for a `β` with exactly `D` nonzero coordinates, is at least
`c (clo / chi)² σ² D log (p / (5 D))`. -/
theorem sparse_regression_lower :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n p D Dmax : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (clo chi σ : ℝ), 0 < clo → 0 < σ →
        (∀ β : EuclideanSpace ℝ (Fin p), hammingNorm (WithLp.ofLp β) ≤ 2 * Dmax →
          clo * ‖β‖ ≤ ‖Matrix.toEuclideanLin X β‖ ∧ ‖Matrix.toEuclideanLin X β‖ ≤ chi * ‖β‖) →
        5 * Dmax ≤ p → 1 ≤ D → D ≤ Dmax →
        ENNReal.ofReal (c * (clo / chi) ^ 2 * σ ^ 2 * D * Real.log (p / (5 * D))) ≤
          minimaxRisk
            (fun (f : {f : EuclideanSpace ℝ (Fin n) // ∃ β : EuclideanSpace ℝ (Fin p),
                hammingNorm (WithLp.ofLp β) = D ∧ f = Matrix.toEuclideanLin X β})
              (a : EuclideanSpace ℝ (Fin n)) ↦ ENNReal.ofReal (‖a - f.val‖ ^ 2))
            ((gaussianLocationKernel (EuclideanSpace ℝ (Fin n)) σ).comap Subtype.val
              measurable_subtypeVal) := by
  refine ⟨(128 * Real.log 2)⁻¹, inv_pos.2 (mul_pos (by norm_num) (Real.log_pos one_lt_two)),
    fun n p D Dmax X clo chi σ hclo _ hX _ _ hD ↦ ?_⟩
  have h := (Matrix.toEuclideanLin X).ofReal_le_minimaxRisk_sparse_image hclo.le
    (fun β hβ ↦ hX β (hβ.trans (Nat.mul_le_mul_left 2 hD))) σ
  rwa [Fintype.card_fin] at h

end TauCeti
