/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Completion.Plethysm

/-!
# The plethystic exponential as an exponential

Let `R` be a commutative `ℚ`-algebra and `B = ⨁ₙ Bₙ` an `ℕ`-graded commutative `R`-algebra with a
pre-λ structure whose positive λ-operations scale degrees, and let `g` be an element of its
completion `B̂` with term of degree `0` equal to `0`. The plethysm `f ↦ f[g]` of the completion
`Λ̂_R` of the symmetric functions is an algebra homomorphism `Λ̂_R → B̂` whose `N`-jets only depend
on `N`-jets. So it commutes with the exponential `TauCeti.gradedCompletion.exp`
(`TauCeti.gradedCompletion.map_exp_of_jet_congr`), and the relations `Ω = exp (Σ_(k ≥ 1) pₖ / k)`
and `Σₙ eₙ = exp (Σ_(k ≥ 1) (-1)^(k - 1) pₖ / k)` in `Λ̂_R` give

`Ω[g] = exp (Σ_(k ≥ 1) pₖ[g] / k)` and `(Σₙ eₙ)[g] = exp (Σ_(k ≥ 1) (-1)^(k - 1) pₖ[g] / k)`.

The sums in the exponentials are the plethysms with `g` of the formal sums `Σ_(k ≥ 1) cₖ pₖ` of
`Λ̂_R`. Such a plethysm has term of degree `d` equal to `Σ_(1 ≤ k ≤ d) cₖ (pₖ[g])_d`, a finite sum
because `pₖ[g]` has no terms of degree less than `k`. The main case is `B̂ = Λ̂_A` for a
`ℚ`-algebra `A` with a pre-λ structure, with `g` in the ideal `Λ̂⁺` of elements without term of
degree `0`.

## Main results

* `TauCeti.CompletedSymmetricFunction.plethysm_exp`: over a `ℚ`-algebra, `(exp f)[g] = exp (f[g])`
  for `f` without term of degree `0`.
* `TauCeti.CompletedSymmetricFunction.coeff_plethysm_mk_smul_stablePsum`: the term of degree `d`
  of `(Σ_(k ≥ 1) cₖ pₖ)[g]` is `Σ_(k ≤ d) cₖ (pₖ[g])_d`, with `p₀` read as `0`.
* `TauCeti.CompletedSymmetricFunction.plethysticExp_eq_exp`: `Ω[g] = exp (Σ_(k ≥ 1) pₖ[g] / k)`.
* `TauCeti.CompletedSymmetricFunction.plethysm_esymmSum_eq_exp`:
  `(Σₙ eₙ)[g] = exp (Σ_(k ≥ 1) (-1)^(k - 1) pₖ[g] / k)`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2, (2.10) and (2.10'): the logarithmic derivatives of `H(t)` and `E(t)`, which
  integrate to `H(t) = exp (Σ_(k ≥ 1) pₖ tᵏ / k)` and the corresponding formula for `E(t)`.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*, Section 2: the plethystic exponential.
-/

public noncomputable section

open _root_.DirectSum

open PowerSeries hiding jet jet_eq_jet_iff trunc trunc_apply

namespace TauCeti

open PreLambdaStructure gradedCompletion

namespace CompletedSymmetricFunction

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {ℬ : ℕ → Submodule R B}
  [GradedAlgebra ℬ] {Λ : PreLambdaStructure B}
  (hΛ : ∀ k ≠ 0, ∀ i, ∀ x ∈ ℬ i, Λ.lambda k x ∈ ℬ (k * i))

/-- **The terms of `(Σ_(k ≥ 1) cₖ pₖ)[g]`**: its term of degree `d` is `Σ_(k ≤ d) cₖ (pₖ[g])_d`,
with `p₀` read as `0` (`TauCeti.SymmetricFunction.psumOrZero`). -/
theorem coeff_plethysm_mk_smul_stablePsum {g : gradedCompletion ℬ}
    (hg : coeff 0 (g : PowerSeries B) = 0) (c : ℕ → R) (d : ℕ) :
    coeff d (plethysm hΛ g hg (mk fun k => if hk : k = 0 then 0 else c k • stablePsum R hk) :
        PowerSeries B) =
      ∑ k ∈ Finset.range (d + 1), c k • coeff d (SymmetricFunction.plethysm R
        (isDegreeLocal_of_lambda_mem ℬ hΛ).gradedCompletion g (SymmetricFunction.psumOrZero R k) :
          PowerSeries B) := by
  simp only [coeff_plethysm, trunc_apply, coeff_mk, map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [hk, DirectSum.of_smul]

variable [Algebra ℚ R]

/-- **Plethysm commutes with the exponential**: over a `ℚ`-algebra, `(exp f)[g] = exp (f[g])` for
`f` without term of degree `0`. -/
@[simp]
theorem plethysm_exp {g : gradedCompletion ℬ} (hg : coeff 0 (g : PowerSeries B) = 0)
    (f : CompletedSymmetricFunction R) (hf : HasSubst (f : PowerSeries (SymmetricFunction R)))
    (hf₀ : coeff 0 (f : PowerSeries (SymmetricFunction R)) = 0) :
    plethysm hΛ g hg (gradedCompletion.exp f hf) =
      gradedCompletion.exp (plethysm hΛ g hg f) (.of_constantCoeff_zero' (by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_plethysm hΛ hg hf₀])) :=
  map_exp_of_jet_congr (fun N f f' h => by
    rw [jet_plethysm hΛ hg (jet_toGradedCompletion_trunc N f),
      jet_plethysm hΛ hg ((jet_toGradedCompletion_trunc N f).trans h)]) f hf hf₀ _

/-- **The plethystic exponential is an exponential**: over a `ℚ`-algebra,
`Ω[g] = exp (Σ_(k ≥ 1) pₖ[g] / k)`, the sum being the plethysm with `g` of the formal sum
`Σ_(k ≥ 1) pₖ / k`, whose terms are given by
`TauCeti.CompletedSymmetricFunction.coeff_plethysm_mk_smul_stablePsum`. -/
theorem plethysticExp_eq_exp {g : gradedCompletion ℬ} (hg : coeff 0 (g : PowerSeries B) = 0) :
    plethysticExp hΛ g hg = gradedCompletion.exp (plethysm hΛ g hg (mk fun k =>
      if hk : k = 0 then 0 else algebraMap ℚ R (k : ℚ)⁻¹ • stablePsum R hk))
      (.of_constantCoeff_zero' (by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_plethysm hΛ hg (by simp)])) := by
  rw [plethysticExp_def, hsymmSum_eq_exp]
  exact plethysm_exp hΛ hg _ _ (by simp)

/-- **`(Σₙ eₙ)[g] = exp (Σ_(k ≥ 1) (-1)^(k - 1) pₖ[g] / k)`** over a `ℚ`-algebra, the sum being
the plethysm with `g` of the formal sum `Σ_(k ≥ 1) (-1)^(k - 1) pₖ / k`, whose terms are given by
`TauCeti.CompletedSymmetricFunction.coeff_plethysm_mk_smul_stablePsum`. -/
theorem plethysm_esymmSum_eq_exp {g : gradedCompletion ℬ}
    (hg : coeff 0 (g : PowerSeries B) = 0) :
    plethysm hΛ g hg (esymmSum R) = gradedCompletion.exp (plethysm hΛ g hg (mk fun k =>
      if hk : k = 0 then 0 else algebraMap ℚ R ((-1) ^ (k + 1) / k) • stablePsum R hk))
      (.of_constantCoeff_zero' (by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_plethysm hΛ hg (by simp)])) := by
  rw [esymmSum_eq_exp]
  exact plethysm_exp hΛ hg _ _ (by simp)

end CompletedSymmetricFunction

end TauCeti
