/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.Operations

/-!
# Coefficientwise ideal membership for multivariate power series

If every coefficient of `f : MvPowerSeries σ R` lies in a left ideal `I` and every coefficient
of `g : MvPowerSeries σ R` lies in an ideal `J`, then every coefficient of `f * g` lies in `I * J`
(`MvPowerSeries.coeff_mul_mem_mul`). In particular, `f * g` vanishes when `I * J = ⊥`
(`MvPowerSeries.mul_eq_zero_of_coeff_mem`), and left multiplication by an arbitrary series preserves
membership of coefficients in any left ideal (`MvPowerSeries.coeff_mul_mem_of_right`).

When the coefficients of a series `G` pairwise multiply to zero, the ideal they span has square
zero (`MvPowerSeries.span_range_coeff_mul_self_eq_bot`).

## Main results

* `MvPowerSeries.coeff_mul_mem_mul`: if the coefficients of `f` lie in `I` and those of `g` lie in
  `J`, then the coefficients of `f * g` lie in `I * J`.
* `MvPowerSeries.mul_eq_zero_of_coeff_mem`: if `I * J = ⊥`, then the product of a series with
  coefficients in `I` and a series with coefficients in `J` vanishes.
* `MvPowerSeries.coeff_mul_mem_of_right`: if every coefficient of `g` lies in a left ideal `I`,
  then so does every coefficient of `f * g`.
* `MvPowerSeries.span_range_coeff_mul_self_eq_bot`: if the coefficients of `G` pairwise multiply
  to zero, then the ideal they generate has square zero.
-/

public section

namespace MvPowerSeries

variable {σ R : Type*}

/-- If every coefficient of `f` lies in an ideal `I` and every coefficient of `g` lies in an ideal
`J`, then every coefficient of `f * g` lies in `I * J`. -/
theorem coeff_mul_mem_mul [Semiring R] {I J : Ideal R} {f g : MvPowerSeries σ R}
    (hf : ∀ d, coeff d f ∈ I) (hg : ∀ d, coeff d g ∈ J) (d : σ →₀ ℕ) :
    coeff d (f * g) ∈ I * J := by
  classical
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun pq _ ↦ Ideal.mul_mem_mul (hf pq.1) (hg pq.2)

/-- If `I * J = ⊥`, every coefficient of `f` lies in `I`, and every coefficient of `g` lies in `J`,
then `f * g = 0`. -/
theorem mul_eq_zero_of_coeff_mem [Semiring R] {I J : Ideal R} (hIJ : I * J = ⊥)
    {f g : MvPowerSeries σ R} (hf : ∀ d, coeff d f ∈ I) (hg : ∀ d, coeff d g ∈ J) :
    f * g = 0 := by
  ext d
  rw [map_zero, ← Ideal.mem_bot, ← hIJ]
  exact coeff_mul_mem_mul hf hg d

/-- If every coefficient of `g` lies in a left ideal `I`, then every coefficient of `f * g` lies
in `I`. -/
theorem coeff_mul_mem_of_right [Semiring R] {I : Ideal R} {f g : MvPowerSeries σ R}
    (hg : ∀ d, coeff d g ∈ I) (d : σ →₀ ℕ) : coeff d (f * g) ∈ I := by
  simpa only [Ideal.top_mul] using coeff_mul_mem_mul (fun _ ↦ Submodule.mem_top) hg d

/-- If the coefficients of a multivariate power series pairwise multiply to zero, then the ideal
they generate has square zero. -/
theorem span_range_coeff_mul_self_eq_bot [CommSemiring R] {G : MvPowerSeries σ R}
    (hG : ∀ d e, coeff d G * coeff e G = 0) :
    Ideal.span (Set.range fun d ↦ coeff d G) *
      Ideal.span (Set.range fun d ↦ coeff d G) = ⊥ := by
  refine Ideal.span_mul_span_eq_bot_iff.mpr ?_
  rintro _ ⟨d, rfl⟩ _ ⟨e, rfl⟩
  exact hG d e

end MvPowerSeries
