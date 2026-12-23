/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Completion.Plethysm
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.OneSub

/-!
# The substitutions `X ↦ tX` and `X ↦ X(1 - t)` in the completion

Let `A` be a special λ-ring, `X = p₁` and `t` a line element of `A`. In the completion `Λ̂_A`,
the alphabets `tX` and `X(1 - t)` are homogeneous of degree `1`, so plethysm with them maps each
degree to itself: the term of degree `d` of `f[a]` is `f_d[a]` for `a` of degree `1`
(`TauCeti.CompletedSymmetricFunction.coeff_plethysm_toGradedCompletion_of_mem_one`). This computes
the plethysm with these alphabets degree by degree:

* the term of degree `d` of `f[tX]` is `tᵈ f_d`, so that as a power series over `Λ_A`, `f[tX]` is
  `f` with its variable rescaled by `t`;
* the term of degree `d` of `f[X(1 - t)]` is `f_d[X(1 - t)]`, the image of `f_d` under the
  substitution `TauCeti.SymmetricFunction.mulOneSub t` of `Λ_A`.

For the plethystic exponential `Ω[g] = Σₙ hₙ[g]` and for `(ω Ω)[g]`, where
`ω Ω = Σₙ eₙ` (`TauCeti.CompletedSymmetricFunction.omega_hsymmSum`), the terms of degree `n` of
`Ω[tX]`, `(ω Ω)[tX]` and `Ω[X(1 - t)]` are `tⁿ hₙ`, `tⁿ eₙ` and `Σ_(i+j=n) (-t)ʲ hᵢ eⱼ`. As power
series over `Λ_A`, `Ω = H(T)` and `ω Ω = E(T)` are the generating series of the `hₙ` and the `eₙ`
(`TauCeti.CompletedSymmetricFunction.coe_hsymmSum`,
`TauCeti.CompletedSymmetricFunction.coe_esymmSum`), so `Ω[tX]` and `(ω Ω)[tX]` are `H(tT)` and
`E(tT)`.

## Main results

* `TauCeti.CompletedSymmetricFunction.coeff_plethysm_smul_stablePsum_one_of_isLine`,
  `TauCeti.CompletedSymmetricFunction.coe_plethysm_smul_stablePsum_one_of_isLine`: the
  term of degree `d` of `f[tX]` is `tᵈ f_d`, so `f[tX]` is `f` with its variable rescaled by `t`.
* `TauCeti.CompletedSymmetricFunction.coeff_plethysticExp_smul_stablePsum_one_of_isLine`,
  `TauCeti.CompletedSymmetricFunction.coeff_plethysm_esymmSum_smul_stablePsum_one_of_isLine`:
  the terms of degree `n` of `Ω[tX]` and `(ω Ω)[tX]` are `tⁿ hₙ` and `tⁿ eₙ`.
* `TauCeti.CompletedSymmetricFunction.coeff_plethysm_one_sub_smul_stablePsum_one_of_isLine`:
  the term of degree `d` of `f[X(1 - t)]` is `f_d[X(1 - t)]`.
* `TauCeti.CompletedSymmetricFunction.coeff_plethysticExp_one_sub_smul_stablePsum_one_of_isLine`:
  the term of degree `n` of `Ω[X(1 - t)]` is `Σ_(i+j=n) (-t)ʲ hᵢ eⱼ`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*, J. Algebraic Combin. 33 (2011).
-/

public noncomputable section

open _root_.DirectSum Finset

open PowerSeries hiding jet jet_eq_jet_iff trunc trunc_apply

namespace TauCeti

open PreLambdaStructure gradedCompletion

namespace CompletedSymmetricFunction

variable {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}

/-! ### The alphabet `tX` -/

/-- **Plethysm with `tX`**: for a line element `t` of a special λ-ring `A`, the term of degree `d`
of `f[tX]` is `tᵈ f_d`. -/
theorem coeff_plethysm_smul_stablePsum_one_of_isLine (hs : Λ.IsSpecial) {t : A}
    (ht : Λ.IsLine t) (f : CompletedSymmetricFunction A) (d : ℕ) :
    coeff d (plethysm (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
      (toGradedCompletion _ (t • of _ 1 (stablePsum A one_ne_zero)))
      (coeff_zero_toGradedCompletion_smul_stablePsum_one t) f :
        PowerSeries (SymmetricFunction A)) =
      t ^ d • coeff d (f : PowerSeries (SymmetricFunction A)) := by
  obtain ⟨x, hx⟩ := mem_summand.1 ((mem_gradedCompletion_iff _).1 f.property d)
  rw [coeff_plethysm_toGradedCompletion_of_mem_one _
      (Submodule.smul_mem _ t (of_mem_summand 1 _)), ← hx, Algebra.smul_def t,
    SymmetricFunction.plethysm_mul_of_isLine (isSpecial_symmetricFunction hs)
      (isLine_symmetricFunction_algebraMap ht),
    SymmetricFunction.plethysm_stablePsum_one hs.isLine_one, AlgHom.id_apply, ← map_pow,
    Algebra.smul_def]

/-- **Plethysm with `tX` rescales the variable**: for a line element `t` of a special λ-ring `A`,
`f[tX]` is the power series `f` over `Λ_A` with its variable `T` replaced by `t T`. -/
theorem coe_plethysm_smul_stablePsum_one_of_isLine (hs : Λ.IsSpecial) {t : A}
    (ht : Λ.IsLine t) (f : CompletedSymmetricFunction A) :
    (plethysm (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
      (toGradedCompletion _ (t • of _ 1 (stablePsum A one_ne_zero)))
      (coeff_zero_toGradedCompletion_smul_stablePsum_one t) f :
        PowerSeries (SymmetricFunction A)) =
      rescale (algebraMap A (SymmetricFunction A) t) (f : PowerSeries (SymmetricFunction A)) :=
  PowerSeries.ext fun d => by
    rw [coeff_plethysm_smul_stablePsum_one_of_isLine hs ht, coeff_rescale, ← map_pow,
      Algebra.smul_def]

/-- **The terms of `Ω[tX]`**: for a line element `t` of a special λ-ring `A`, the term of degree
`n` of the plethystic exponential `Ω[tX]` is `tⁿ hₙ`. -/
theorem coeff_plethysticExp_smul_stablePsum_one_of_isLine (hs : Λ.IsSpecial) {t : A}
    (ht : Λ.IsLine t) (n : ℕ) :
    coeff n (plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
      (toGradedCompletion _ (t • of _ 1 (stablePsum A one_ne_zero)))
      (coeff_zero_toGradedCompletion_smul_stablePsum_one t) :
        PowerSeries (SymmetricFunction A)) =
      t ^ n • of _ n (stableHsymm A n) := by
  rw [plethysticExp_def, coeff_plethysm_smul_stablePsum_one_of_isLine hs ht,
    coeff_hsymmSum]

/-- **The terms of `(ω Ω)[tX]`**: for a line element `t` of a special λ-ring `A`, the term of
degree `n` of `(Σₙ eₙ)[tX]` is `tⁿ eₙ`. Here `Σₙ eₙ = ω Ω`
(`TauCeti.CompletedSymmetricFunction.omega_hsymmSum`). -/
theorem coeff_plethysm_esymmSum_smul_stablePsum_one_of_isLine (hs : Λ.IsSpecial)
    {t : A} (ht : Λ.IsLine t) (n : ℕ) :
    coeff n (plethysm (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
      (toGradedCompletion _ (t • of _ 1 (stablePsum A one_ne_zero)))
      (coeff_zero_toGradedCompletion_smul_stablePsum_one t) (esymmSum A) :
        PowerSeries (SymmetricFunction A)) =
      t ^ n • of _ n (stableEsymm A n) := by
  rw [coeff_plethysm_smul_stablePsum_one_of_isLine hs ht, coeff_esymmSum]

/-! ### The alphabet `X(1 - t)` -/

/-- **Plethysm with `X(1 - t)`**: for a line element `t` of a special λ-ring `A`, the term of
degree `d` of `f[X(1 - t)]` is the image `f_d[X(1 - t)]` of `f_d` under the substitution
`TauCeti.SymmetricFunction.mulOneSub t` of `Λ_A`. -/
theorem coeff_plethysm_one_sub_smul_stablePsum_one_of_isLine (hs : Λ.IsSpecial)
    {t : A} (ht : Λ.IsLine t) (f : CompletedSymmetricFunction A) (d : ℕ) :
    coeff d (plethysm (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
      (toGradedCompletion _ ((1 - t) • of _ 1 (stablePsum A one_ne_zero)))
      (coeff_zero_toGradedCompletion_smul_stablePsum_one (1 - t)) f :
        PowerSeries (SymmetricFunction A)) =
      SymmetricFunction.mulOneSub t (coeff d (f : PowerSeries (SymmetricFunction A))) := by
  rw [coeff_plethysm_toGradedCompletion_of_mem_one _
      (Submodule.smul_mem _ (1 - t) (of_mem_summand 1 _)), Algebra.smul_def (1 - t), map_sub,
    map_one, ← SymmetricFunction.plethysm_mulOneSub_of_isLine (isSpecial_symmetricFunction hs)
      (isLine_symmetricFunction_algebraMap ht),
    SymmetricFunction.plethysm_stablePsum_one hs.isLine_one, AlgHom.id_apply]

/-- **The terms of `Ω[X(1 - t)]`**: for a line element `t` of a special λ-ring `A`, the term of
degree `n` of the plethystic exponential `Ω[X(1 - t)]` is `Σ_(i+j=n) (-t)ʲ hᵢ eⱼ`. -/
theorem coeff_plethysticExp_one_sub_smul_stablePsum_one_of_isLine (hs : Λ.IsSpecial)
    {t : A} (ht : Λ.IsLine t) (n : ℕ) :
    coeff n (plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
      (toGradedCompletion _ ((1 - t) • of _ 1 (stablePsum A one_ne_zero)))
      (coeff_zero_toGradedCompletion_smul_stablePsum_one (1 - t)) :
        PowerSeries (SymmetricFunction A)) =
      ∑ p ∈ antidiagonal n, (-t) ^ p.2 • (of _ p.1 (stableHsymm A p.1) *
        of _ p.2 (stableEsymm A p.2) : SymmetricFunction A) := by
  rw [plethysticExp_def, coeff_plethysm_one_sub_smul_stablePsum_one_of_isLine hs ht,
    coeff_hsymmSum, SymmetricFunction.mulOneSub_of_stableHsymm]

end CompletedSymmetricFunction

end TauCeti
