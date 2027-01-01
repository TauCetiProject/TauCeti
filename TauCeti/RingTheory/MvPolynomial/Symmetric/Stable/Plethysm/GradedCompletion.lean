/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Graded.Completion
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Degree.Basic

/-!
# Plethysm in the completion of a graded ring

Let `B = ⨁ₙ Bₙ` be an `ℕ`-graded commutative ring with a pre-λ structure that is local in the
degree, and give its completion `B̂` (`TauCeti.gradedCompletion`) the λ-operations
`TauCeti.PreLambdaStructure.IsDegreeLocal.gradedCompletion`. For a symmetric function `f` and `g`
in `B̂`, the plethysm `f[g]` is computed degree by degree: its term of degree `d` is the component
of degree `d` of `f[g₀ + ⋯ + g_d]` in `B`. If moreover the positive λ-operations scale degrees, `f`
has degree `n` and `g` has no terms of degree less than `d`, then `f[g]` has no terms of degree
less than `n * d`. For `d = 1` this makes the sum `Σₙ fₙ[g]` over the homogeneous components of an
element `f` of the completion of the symmetric functions meaningful degree by degree.

## Main results

* `TauCeti.SymmetricFunction.plethysm_gradedCompletion_toGradedCompletion`: plethysm in the
  completion extends plethysm in `B`.
* `TauCeti.SymmetricFunction.jet_plethysm_gradedCompletion_eq`: the terms of `f[g]` of degree less
  than `N` only depend on those of `g`.
* `TauCeti.SymmetricFunction.coeff_plethysm_gradedCompletion`: the term of degree `d` of `f[g]` is
  the component of degree `d` of `f[g₀ + ⋯ + g_d]`.
* `TauCeti.SymmetricFunction.coeff_plethysm_gradedCompletion_eq_zero_of_lt`: `f[g]` has no terms
  of degree less than `n * d`, for `f` of degree `n` and `g` without terms of degree less than `d`.
* `TauCeti.SymmetricFunction.coeff_plethysm_gradedCompletion_eq_zero_of_coeff_zero`: the case
  `d = 1`, `f[g]` has no terms of degree less than `n` when `g` has no term of degree `0`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
-/

public section

open _root_.DirectSum

open PowerSeries hiding jet jet_eq_jet_iff trunc

namespace TauCeti

open PreLambdaStructure gradedCompletion

namespace SymmetricFunction

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {ℬ : ℕ → Submodule R B}
  [GradedAlgebra ℬ] {Λ : PreLambdaStructure B}

/-- **Plethysm on the completion extends plethysm on the graded ring**: `f` applied to the image of
`a` in the completion is the image of `f[a]`. -/
@[simp]
theorem plethysm_gradedCompletion_toGradedCompletion (hΛ : Λ.IsDegreeLocal ℬ) (a : B)
    (f : SymmetricFunction R) :
    plethysm R hΛ.gradedCompletion (toGradedCompletion ℬ a) f =
      toGradedCompletion ℬ (plethysm R Λ a f) := by
  rw [← hΛ.coe_toGradedCompletionHom]
  exact (hΛ.toGradedCompletionHom.map_plethysm (fun r => by
    rw [hΛ.coe_toGradedCompletionHom, AlgHom.commutes]) a f).symm

/-- **Plethysm on the completion is local in the degree**: the terms of `f[g]` of degree less than
`N` only depend on the terms of `g` of degree less than `N`. -/
theorem jet_plethysm_gradedCompletion_eq (hΛ : Λ.IsDegreeLocal ℬ) {N : ℕ}
    {g g' : gradedCompletion ℬ} (h : jet ℬ N g = jet ℬ N g') (f : SymmetricFunction R) :
    jet ℬ N (plethysm R hΛ.gradedCompletion g f) =
      jet ℬ N (plethysm R hΛ.gradedCompletion g' f) := by
  obtain ⟨p, rfl⟩ := esymmAlgHom_surjective R f
  have hlambda (k : ℕ) : jet ℬ N (hΛ.gradedCompletion.lambda k g) =
      jet ℬ N (hΛ.gradedCompletion.lambda k g') := by
    rw [hΛ.jet_gradedCompletion_lambda (jet_toGradedCompletion_trunc N g),
      hΛ.jet_gradedCompletion_lambda ((jet_toGradedCompletion_trunc N g).trans h)]
  simp only [plethysm_esymmAlgHom, MvPolynomial.map_aeval, hlambda]

/-- **Plethysm on the completion**: the term of degree `d` of `f[g]` is the component of degree `d`
of `f[g₀ + ⋯ + g_d]`. -/
theorem coeff_plethysm_gradedCompletion (hΛ : Λ.IsDegreeLocal ℬ) (d : ℕ) (g : gradedCompletion ℬ)
    (f : SymmetricFunction R) :
    coeff d (plethysm R hΛ.gradedCompletion g f : PowerSeries B) =
      (decompose ℬ (plethysm R Λ (trunc ℬ (d + 1) g) f) d : B) := by
  rw [← coeff_toGradedCompletion, ← plethysm_gradedCompletion_toGradedCompletion hΛ]
  exact jet_eq_jet_iff.1 (jet_plethysm_gradedCompletion_eq hΛ
    (jet_toGradedCompletion_trunc (d + 1) g).symm f) d d.lt_succ_self

/-- **Plethysm on the completion multiplies lower degree bounds**: let the positive λ-operations
of `B` scale degrees. If `g` has no terms of degree less than `d`, then `f[g]` has no terms of
degree less than `n * d`, for every symmetric function `f` of degree `n`. -/
theorem coeff_plethysm_gradedCompletion_eq_zero_of_lt
    (hΛ : ∀ k ≠ 0, ∀ i, ∀ x ∈ ℬ i, Λ.lambda k x ∈ ℬ (k * i)) {d : ℕ} {g : gradedCompletion ℬ}
    (hg : ∀ m < d, coeff m (g : PowerSeries B) = 0) {n : ℕ} {f : SymmetricFunction R}
    (hf : f ∈ summand R (fun k => stableSymmetricSubmodule R k) n) {k : ℕ} (hk : k < n * d) :
    coeff k (plethysm R (isDegreeLocal_of_lambda_mem ℬ hΛ).gradedCompletion g f :
      PowerSeries B) = 0 := by
  rw [coeff_plethysm_gradedCompletion]
  exact decompose_plethysm_eq_zero_of_lt ℬ hΛ (fun m hm => by
    rw [coe_decompose_trunc, hg m hm, ite_self]) hf hk

/-- **Plethysm with an element without term of degree `0`**: let the positive λ-operations of `B`
scale degrees. If `g` has no term of degree `0`, then `f[g]` has no terms of degree less than `n`,
for every symmetric function `f` of degree `n`. -/
theorem coeff_plethysm_gradedCompletion_eq_zero_of_coeff_zero
    (hΛ : ∀ k ≠ 0, ∀ i, ∀ x ∈ ℬ i, Λ.lambda k x ∈ ℬ (k * i)) {g : gradedCompletion ℬ}
    (hg : coeff 0 (g : PowerSeries B) = 0) {n : ℕ} {f : SymmetricFunction R}
    (hf : f ∈ summand R (fun k => stableSymmetricSubmodule R k) n) {k : ℕ} (hk : k < n) :
    coeff k (plethysm R (isDegreeLocal_of_lambda_mem ℬ hΛ).gradedCompletion g f :
      PowerSeries B) = 0 :=
  coeff_plethysm_gradedCompletion_eq_zero_of_lt hΛ (fun m hm => by rwa [Nat.lt_one_iff.1 hm]) hf
    (by rwa [mul_one])

end SymmetricFunction

end TauCeti
