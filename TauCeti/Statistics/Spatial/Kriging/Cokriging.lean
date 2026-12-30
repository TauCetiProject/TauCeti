/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Spatial.Kriging.Simple

/-!
# Simple cokriging

In simple cokriging several fields `Z k : T → Ω → ℝ`, indexed by `k : κ`, are observed, `Z k` at
the sites `x k : ι k → T`, and `Z k₀ x₀` is predicted from all observations together. This is
best affine prediction from the family indexed by `Σ k, ι k`, that is simple kriging of the field
`(k, t) ↦ Z k t` on `κ × T`. The best predictors are characterized by the block system
`∑ₗ 𝐂ₖₗ λₗ = 𝐜ₖ₀` in the cross-covariance matrices `𝐂ₖₗ = (Cov(Z k (x k i), Z l (x l j)))ᵢⱼ` and
the covariance vectors `𝐜ₖ₀ = (Cov(Z k (x k i), Z k₀ x₀))ᵢ`, together with the intercept
`c = E Z k₀ x₀ − ∑ₗ λₗᵀ 𝐦ₗ`, which is `0` for centred fields. Predicting from the observations of
`Z k₀` alone is the subfamily `Sigma.mk k₀`, so `TauCeti.IsBestAffinePredictor.affineMSE_le_comp`
bounds the cokriging mean squared error by that of simple kriging from `Z k₀` alone.

## Main results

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

end TauCeti
