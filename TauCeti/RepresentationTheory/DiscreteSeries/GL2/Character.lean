/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt
public import TauCeti.RepresentationTheory.DiscreteSeries.GL2.Compatible
import TauCeti.Analysis.Fourier.RiemannLebesgue
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet

/-!
# The character of the discrete series of `GL₂(ℝ)` on the elliptic torus

The rotation `r_θ` acts on the weight vector `v_ℓ` of `D_k(μ)` by `e^{iℓθ}`, so its trace on
`D_k(μ)` is formally the sum of `e^{iℓθ}` over the two weight tails `ℓ ≥ k` and `ℓ ≤ -k`,
`ℓ ≡ k mod 2`. The series is not summable at any `θ`, since its terms have absolute value `1`. Its
symmetric partial sums are

```text
(sin ((k - 1 + 2 j) θ) - sin ((k - 1) θ)) / sin θ,
```

with `j` tending to infinity, and the oscillating term disappears after integration against a
function `f` for which `f / sin` is integrable, by the Riemann--Lebesgue lemma. The trace is
therefore the function `- sin ((k - 1) θ) / sin θ`, the negative of the character of the
`(k - 1)`-dimensional irreducible representation of `SU(2)`.

## Main results

* `TauCeti.sin_mul_sum_discreteSeriesWeights`: the symmetric partial sums.
* `TauCeti.hasSum_finrank_compactWeightSpace_discreteSeriesGKModule_mul_integral`: the trace of
  `D_k(μ)` on the rotations, integrated against `f`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §§5–6.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

namespace TauCeti

/-- **The symmetric partial sums of the two weight tails of `D_k`**: multiplied by `sin θ`, the sum
of `e^{iℓθ}` over the weights `ℓ` of `D_k` with `|ℓ| ≤ N` is
`sin ((k - 1 + 2 j) θ) - sin ((k - 1) θ)`, where `j` is the number of positive weights up to `N`. -/
theorem sin_mul_sum_discreteSeriesWeights {k : ℕ} (hk : 1 ≤ k) (θ : ℂ) (N : ℕ)
    [DecidablePred (· ∈ discreteSeriesWeights k)] :
    Complex.sin θ * ∑ ℓ ∈ Icc (-(N : ℤ)) N,
        (if ℓ ∈ discreteSeriesWeights k then Complex.exp (ℓ * (θ * Complex.I)) else 0) =
      Complex.sin (((k : ℂ) - 1 + 2 * ((N + 2 - k) / 2 : ℕ)) * θ) -
        Complex.sin (((k : ℂ) - 1) * θ) := by
  induction N with
  | zero =>
    have h : (0 + 2 - k) / 2 = 0 := by omega
    have h0 : ¬ (0 : ℤ) ∈ discreteSeriesWeights k := by simp; omega
    rw [Nat.cast_zero, neg_zero, Icc_self, sum_singleton, ite_eq_right h0, h]
    simp
  | succ N ih =>
    push_cast
    rw [sum_Icc_succ_eq_add_endpoints, mul_add, ih]
    have hs : -((N : ℤ) + 1) ∈ discreteSeriesWeights k ↔ (N : ℤ) + 1 ∈ discreteSeriesWeights k :=
      neg_mem_discreteSeriesWeights_iff
    by_cases h : (N : ℤ) + 1 ∈ discreteSeriesWeights k
    · rw [ite_eq_left h, ite_eq_left (hs.2 h)]
      rw [mem_discreteSeriesWeights, abs_of_nonneg (by omega)] at h
      obtain ⟨a, ha⟩ : ∃ a, N + 1 = k + 2 * a := ⟨(N + 1 - k) / 2, by omega⟩
      have h1 : (N + 2 - k) / 2 = a := by omega
      have h2 : (N + 1 + 2 - k) / 2 = a + 1 := by omega
      have h3 : (N : ℂ) + 1 = k + 2 * a := by exact_mod_cast ha
      have h4 : (k : ℂ) - 1 + 2 * ((a + 1 : ℕ) : ℂ) = (N + 1) + 1 := by
        push_cast; linear_combination -h3
      have h5 : (k : ℂ) - 1 + 2 * a = (N + 1) - 1 := by linear_combination -h3
      have hcos : Complex.exp (((N + 1 : ℤ) : ℂ) * (θ * Complex.I)) +
          Complex.exp (((-(N + 1) : ℤ) : ℂ) * (θ * Complex.I)) =
          2 * Complex.cos (((N : ℂ) + 1) * θ) := by
        have h6 : ((N + 1 : ℤ) : ℂ) * (θ * Complex.I) = (N + 1) * θ * Complex.I := by
          push_cast; ring
        have h7 : ((-(N + 1) : ℤ) : ℂ) * (θ * Complex.I) = -((N + 1) * θ) * Complex.I := by
          push_cast; ring
        rw [h6, h7, Complex.two_cos]
      rw [h1, h2, h4, h5, add_mul _ 1, sub_mul _ 1, one_mul, Complex.sin_add, Complex.sin_sub, hcos]
      ring
    · rw [ite_eq_right h, ite_eq_right (hs.not.2 h)]
      rw [mem_discreteSeriesWeights, abs_of_nonneg (by omega)] at h
      have : (N + 1 + 2 - k) / 2 = (N + 2 - k) / 2 := by omega
      simp [this]

/-- **The character of `D_k(μ)` on the rotations** is `- sin ((k - 1) θ) / sin θ`. Precisely, for a
function `f` with `f / sin` integrable, the symmetric sum over the compact weights `ℓ` of `D_k(μ)`,
with their multiplicities, of the integrals of `f θ e^{iℓθ}` is the integral of
`- f θ sin ((k - 1) θ) / sin θ`. -/
theorem hasSum_finrank_compactWeightSpace_discreteSeriesGKModule_mul_integral {k : ℕ} (hk : 1 ≤ k)
    (μ : ℂ) {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable (fun θ ↦ f θ / Real.sin θ) volume a b) :
    HasSum (fun ℓ : ℤ ↦
        (Module.finrank ℂ ((discreteSeriesGKModule k μ).compactWeightSpace ℓ) : ℂ) *
          ∫ θ in a..b, f θ * Complex.exp (ℓ * (θ * Complex.I)))
      (-∫ θ in a..b, f θ * (Real.sin (((k : ℝ) - 1) * θ) / Real.sin θ : ℝ))
      (SummationFilter.symmetricIcc ℤ) := by
  classical
  have hf' : IntervalIntegrable f volume a b := by
    refine (hf.mul_continuousOn (g := fun θ ↦ (Real.sin θ : ℂ)) (by fun_prop)).congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Real.ae_sin_ne 0)] with θ hθ
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hθ)
  have hsum (c : ℝ) : IntervalIntegrable (fun θ ↦ Real.sin (c * θ) • (f θ / Real.sin θ)) volume
      a b := by
    refine (hf.continuousOn_mul (g := fun θ ↦ (Real.sin (c * θ) : ℂ)) (by fun_prop)).congr_ae ?_
    exact .of_forall fun θ ↦ (Complex.real_smul).symm
  rw [SummationFilter.hasSum_symmetricIcc_iff]
  have hlim : Tendsto (fun N : ℕ ↦ (k : ℝ) - 1 + 2 * ((N + 2 - k) / 2 : ℕ)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun N : ℕ ↦ (N : ℝ) - 1) (fun N ↦ ?_)
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have : N ≤ k + 2 * ((N + 2 - k) / 2) := by omega
    have : (N : ℝ) ≤ k + 2 * ((N + 2 - k) / 2 : ℕ) := by exact_mod_cast this
    linarith
  have h := (hf.tendsto_integral_sin_mul_smul_atTop.comp hlim).sub_const
    (∫ θ in a..b, Real.sin (((k : ℝ) - 1) * θ) • (f θ / Real.sin θ))
  rw [zero_sub] at h
  convert! h using 2 with N
  · rw [Function.comp_apply, ← intervalIntegral.integral_sub (hsum _) (hsum _)]
    have h1 (ℓ : ℤ) :
        (Module.finrank ℂ ((discreteSeriesGKModule k μ).compactWeightSpace ℓ) : ℂ) *
          ∫ θ in a..b, f θ * Complex.exp (ℓ * (θ * Complex.I)) =
        ∫ θ in a..b, f θ * (if ℓ ∈ discreteSeriesWeights k then
          Complex.exp (ℓ * (θ * Complex.I)) else 0) := by
      rw [GKModule.finrank_compactWeightSpace_discreteSeriesGKModule]
      split_ifs <;> simp
    simp_rw [h1]
    rw [← intervalIntegral.integral_finsetSum fun ℓ _ ↦ hf'.mul_continuousOn (by
      split_ifs <;> fun_prop)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Real.ae_sin_ne 0] with θ hθ _
    have hθ' : Complex.sin θ ≠ 0 := by exact_mod_cast hθ
    have := sin_mul_sum_discreteSeriesWeights hk θ N
    rw [← mul_sum, Complex.real_smul, Complex.real_smul]
    push_cast
    have h2 (S : ℂ) : f θ * S = Complex.sin θ * S * (f θ / Complex.sin θ) := by field_simp
    rw [← sub_mul, ← this]
    exact h2 _
  · refine congrArg _ (intervalIntegral.integral_congr fun θ _ ↦ ?_)
    simp only [Complex.real_smul]
    push_cast
    ring

end TauCeti
