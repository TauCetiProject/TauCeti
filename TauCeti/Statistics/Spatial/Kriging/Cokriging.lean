/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Spatial.Kriging.Simple

/-!
# Simple cokriging

An affine predictor from a family of observations `Y ∘ e`, for a map `e : ι' → ι` of finite
index types, is also an affine predictor from `Y`, with the weights of `e⁻¹(i)` summed at `i`.
Hence a best affine predictor from `Y` predicts at least as well as every affine predictor from
`Y ∘ e`; for injective `e` that is every subfamily of the observations.

In simple cokriging several fields `Z k : T → Ω → ℝ`, indexed by `k : κ`, are observed, `Z k` at
the sites `x k : ι k → T`, and `Z k₀ x₀` is predicted from all observations together. This is
best affine prediction from the family indexed by `Σ k, ι k`, that is simple kriging of the field
`(k, t) ↦ Z k t` on `κ × T`. The best predictors are characterized by the block system
`∑ₗ 𝐂ₖₗ λₗ = 𝐜ₖ₀` in the cross-covariance matrices `𝐂ₖₗ = (Cov(Z k (x k i), Z l (x l j)))ᵢⱼ` and
the covariance vectors `𝐜ₖ₀ = (Cov(Z k (x k i), Z k₀ x₀))ᵢ`, together with the intercept
`c = E Z k₀ x₀ − ∑ₗ λₗᵀ 𝐦ₗ`, which is `0` for centred fields. Predicting from the observations of
`Z k₀` alone is the subfamily `Sigma.mk k₀`, so the cokriging predictor has mean squared error at
most that of simple kriging from `Z k₀` alone.

## Main results

* `TauCeti.affineMSE_comp`: the mean squared error of an affine predictor from `Y ∘ e` is that of
  the affine predictor from `Y` with summed weights.
* `TauCeti.IsBestAffinePredictor.affineMSE_le_comp`: a best affine predictor from `Y` has mean
  squared error at most that of every affine predictor from `Y ∘ e`.
* `TauCeti.isBestAffinePredictor_cokriging_iff`: the cokriging block system characterizes the
  best affine predictors of `Z k₀ x₀` from the observations of all the fields.

## References

* J.-P. Chilès and P. Delfiner, *Geostatistics: Modeling Spatial Uncertainty*, 2nd ed., Wiley,
  2012, §5.3.1, (5.1)–(5.2), p. 303.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Comp

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- **Affine predictors from a reindexed family**: the affine predictor `c + ∑ⱼ w'ⱼ Y (e j)` from
`Y ∘ e` is the affine predictor from `Y` whose weight at `i` is the sum of the weights `w'ⱼ` over
`e j = i`, so the two have the same mean squared error. -/
theorem affineMSE_comp [DecidableEq ι] (Y : ι → Ω → ℝ) (ψ : Ω → ℝ) (e : ι' → ι) (c : ℝ)
    (w' : ι' → ℝ) :
    affineMSE P (Y ∘ e) ψ c w' = affineMSE P Y ψ c fun i ↦ ∑ j with e j = i, w' j := by
  simp only [affineMSE_def, Function.comp_apply, Finset.sum_mul]
  congr! 4 with ω
  -- Group the terms `w'ⱼ Y (e j)` according to the value of `e j`.
  rw [← Finset.sum_fiberwise Finset.univ e fun j ↦ w' j * Y (e j) ω]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [(Finset.mem_filter.1 hj).2]

/-- **More observations predict better**: a best affine predictor from `Y` has mean squared error
at most that of every affine predictor from `Y ∘ e`, for any map `e` of finite index types; for
injective `e` this compares with every subfamily of the observations. -/
theorem IsBestAffinePredictor.affineMSE_le_comp {Y : ι → Ω → ℝ} {ψ : Ω → ℝ} {c : ℝ}
    {w : ι → ℝ} (h : IsBestAffinePredictor P Y ψ c w) (e : ι' → ι) (c' : ℝ) (w' : ι' → ℝ) :
    affineMSE P Y ψ c w ≤ affineMSE P (Y ∘ e) ψ c' w' := by
  classical
  rw [affineMSE_comp]
  exact isBestAffinePredictor_iff_forall_le.1 h _ _

end Comp

section Cokriging

variable [IsProbabilityMeasure P] {T κ : Type*} {ι : κ → Type*} [Fintype κ]
  [∀ k, Fintype (ι k)]

/-- **Simple cokriging**: for fields `Z k`, `k : κ`, with `Z k` observed at the sites
`x k : ι k → T`, and a predictand `Z k₀ x₀`, all square integrable under a probability measure,
`c + ∑ₗ ∑ⱼ λₗⱼ Z l (x l j)` is a best affine predictor of `Z k₀ x₀` from all the observations if
and only if the weights solve the block system
`∑ₗ ∑ⱼ Cov(Z k (x k i), Z l (x l j)) λₗⱼ = Cov(Z k (x k i), Z k₀ x₀)` for every `k` and `i`, and
`c = E Z k₀ x₀ − ∑ₗ ∑ⱼ λₗⱼ E Z l (x l j)`. -/
theorem isBestAffinePredictor_cokriging_iff {Z : κ → T → Ω → ℝ} {x : ∀ k, ι k → T}
    (hZ : ∀ k i, MemLp (Z k (x k i)) 2 P) {k₀ : κ} {x₀ : T} (h₀ : MemLp (Z k₀ x₀) 2 P) (c : ℝ)
    (w : (Σ k, ι k) → ℝ) :
    IsBestAffinePredictor P (fun p : Σ k, ι k ↦ Z p.1 (x p.1 p.2)) (Z k₀ x₀) c w ↔
      (∀ k i, ∑ l, ∑ j, cov[Z k (x k i), Z l (x l j); P] * w ⟨l, j⟩ =
          cov[Z k (x k i), Z k₀ x₀; P]) ∧
        c = P[Z k₀ x₀] - ∑ l, ∑ j, w ⟨l, j⟩ * P[Z l (x l j)] := by
  rw [isBestAffinePredictor_iff_of_memLp (Y := fun p : Σ k, ι k ↦ Z p.1 (x p.1 p.2))
    (fun p ↦ hZ p.1 p.2) h₀, funext_iff, Sigma.forall]
  simp only [mulVec, dotProduct, Fintype.sum_sigma, obsCov_apply, id]

end Cokriging

end TauCeti
