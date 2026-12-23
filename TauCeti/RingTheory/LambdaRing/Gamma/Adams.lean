/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Gamma.Basic
public import TauCeti.RingTheory.LambdaRing.Special

import TauCeti.Algebra.Polynomial.Coeff.Basic
import TauCeti.RingTheory.LambdaRing.Gamma.ZerothQuotient
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Gamma
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Universal
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# The Adams operations on the γ-graded quotients

Let `Λ` be a special λ-ring structure on `R` and `I` an ideal of `R` such that `ψᵏ r ≡ r` modulo
`F¹` for every `r`, where `Fⁿ` is the γ-filtration of `I`. The main example is the kernel of an
augmentation `ε : R → H` onto a binomial λ-ring, such as the rank on `K₀`. Then `ψᵏ` preserves the
γ-filtration and acts on the `n`th graded quotient `Fⁿ / Fⁿ⁺¹` as multiplication by `kⁿ`:

```text
ψᵏ x ≡ kⁿ x  (mod Fⁿ⁺¹)        for x ∈ Fⁿ.
```

For `x ∈ I` and `n = 1` the congruence `ψᵏ x ≡ k x` modulo `F²` holds in every pre-λ ring
(`TauCeti.PreLambdaStructure.adams_sub_natCast_mul_mem_gammaFiltration_two`); for larger `n`
specialness is needed.

Consequently `∏_{m ≤ i < n} (ψᵏ - kⁱ)` maps `Fᵐ` into `Fⁿ`. When `Fⁿ = 0`, this is a polynomial with
the distinct roots `kᵐ, …, kⁿ⁻¹` (for `k ≥ 2`) that annihilates `ψᵏ` on `Fᵐ`, which is what splits
`Fᵐ ⊗ ℚ` into the eigenspaces of `ψᵏ`, the *Adams weights*.

The congruence reduces to `ψᵏ (γⁱ x) ≡ kⁱ γⁱ x` modulo `Fⁱ⁺¹` for `x ∈ I`. Write
`sₘ` for the `m`th Adams operation of the γ-structure. If `x` is a sum of elements `uⱼ - 1` with
`uⱼ` line elements, then `sₘ x = ∑ (uⱼ - 1)ᵐ`, and `ψᵏ` replaces `uⱼ - 1` by
`uⱼᵏ - 1 = (1 + (uⱼ - 1))ᵏ - 1`. Hence `ψᵏ (sₘ x)` is the combination of the `sₙ x` whose
coefficients are those of the polynomial `((1 + T)ᵏ - 1)ᵐ = kᵐ Tᵐ + ⋯`, an identity that holds for
every `x` in a special λ-ring. Newton's identities express `i γⁱ x` through the `sₘ x`, and the
factor `i` is cancelled in the free special λ-ring on one generator, the ring of symmetric
functions, whose homogeneous components are torsion-free.

## Main results

* `TauCeti.PreLambdaStructure.IsLine.gamma_adams`: `sₙ l = (l - 1)ⁿ - (-1)ⁿ` for a line element `l`.
* `TauCeti.PreLambdaStructure.IsSpecial.adams_gamma_adams`: `ψᵏ (sₘ x) = ∑ₙ cₙ sₙ x`, where `cₙ` are
  the coefficients of `((1 + T)ᵏ - 1)ᵐ`.
* `TauCeti.PreLambdaStructure.IsSpecial.adams_gamma_adams_sub_pow_mul_mem`: its leading term,
  `ψᵏ (sₘ x) ≡ kᵐ sₘ x`.
* `TauCeti.PreLambdaStructure.IsSpecial.adams_gamma_lambda_sub_pow_mul_mem_gammaFiltration`:
  `ψᵏ (γⁱ x) ≡ kⁱ γⁱ x` modulo `Fⁱ⁺¹` for `x ∈ I`.
* `TauCeti.PreLambdaStructure.IsSpecial.adams_sub_pow_mul_mem_gammaFiltration`:
  `ψᵏ x ≡ kⁿ x` modulo `Fⁿ⁺¹` for `x ∈ Fⁿ`.
* `TauCeti.PreLambdaStructure.IsSpecial.adams_mem_gammaFiltration`: `ψᵏ` preserves `Fⁿ`.
* `TauCeti.PreLambdaStructure.IsSpecial.aeval_adams_prod_mem_gammaFiltration`:
  `∏_{m ≤ i < n} (ψᵏ - kⁱ)` maps `Fᵐ` into `Fⁿ`.
* `TauCeti.PreLambdaHom.adams_sub_pow_mul_mem_gammaFiltration`: the congruence for the kernel of an
  augmentation onto a binomial λ-ring.

## References

* C. A. Weibel, *The K-book*, §II.4, Proposition 4.9 and Theorem 4.10.
* C. Soulé, *Opérations en K-théorie algébrique*, Canad. J. Math. 37 (1985), §1.5.
-/

public section

open Finset

namespace TauCeti

namespace PreLambdaStructure

open SymmetricFunction

variable {R : Type*} [CommRing R] {Λ : PreLambdaStructure R}

/-! ### The Adams operations of the γ-structure -/

/-- Morphisms of pre-λ structures commute with the Adams operations of the γ-structures. -/
@[simp]
theorem _root_.TauCeti.PreLambdaHom.map_gamma_adams {S : Type*} [CommRing S]
    {Λ' : PreLambdaStructure S} (f : PreLambdaHom Λ Λ') (n : ℕ) (x : R) :
    f (Λ.gamma.adams n x) = Λ'.gamma.adams n (f x) := by
  have h := f.gamma.map_adams n x
  rwa [f.coe_gamma] at h

section Line

open PowerSeries

/-- The Adams operations of the γ-structure on a line element: `sₙ l = (l - 1)ⁿ - (-1)ⁿ`. -/
theorem IsLine.gamma_adams {l : R} (hl : Λ.IsLine l) (n : ℕ) :
    Λ.gamma.adams n l = (l - 1) ^ n - (-1) ^ n := by
  -- with `G = 1 / (1 + t)`, the total operation at `-t` is `1 - l t G`, and `G' = -G²`
  set G : R⟦X⟧ := PowerSeries.mk fun n => (-1) ^ n with hGdef
  have hG : G * (1 + X) = 1 := mk_neg_one_pow_mul_one_add_eq_one R
  have hG' : d⁄dX G = -G ^ 2 := by
    have h : d⁄dX (G * (1 + X)) = d⁄dX (1 : R⟦X⟧) := by rw [hG]
    simp only [Derivation.leibniz, map_add, Derivation.map_one_eq_zero, derivative_X,
      smul_eq_mul] at h
    linear_combination G * h - d⁄dX G * hG
  have hγ : rescale (-1) (Λ.gamma.totalSeries l) =
      1 - C l * (X * G) := by
    have h1 : rescale (-1 : R) (PowerSeries.mk 1 : R⟦X⟧) = G := by ext; simp [hGdef]
    rw [hl.totalSeries_gamma, map_add, map_mul, map_mul, h1, rescale_X, map_one,
      rescale_C, map_neg, map_one]
    ring
  have hQ := powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (l - 1)
  set Q : R⟦X⟧ := PowerSeries.mk fun n => (l - 1) ^ n with hQdef
  have h : Q - G = Λ.gamma.adamsSeries l := by
    rw [eq_adamsSeries_iff, hγ]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, derivative_X,
      derivative_C, smul_eq_mul, map_one] at hQ ⊢
    linear_combination G * hQ + (-G - G * C l * X * (Q - G) + G * C l * X ^ 2 * G -
      ((1 - C l * (X * G)) * (Q - G) - X * C l * G + C l * X ^ 2 * G ^ 2)) * hG -
      X ^ 2 * C l * hG'
  rw [← coeff_adamsSeries, ← h, map_sub, hQdef, hGdef, coeff_mk, coeff_mk]

end Line

open Polynomial

/-- The case of a line element of `TauCeti.PreLambdaStructure.IsSpecial.adams_gamma_adams`. -/
private theorem IsSpecial.adams_gamma_adams_of_isLine (hΛ : Λ.IsSpecial) {l : R} (hl : Λ.IsLine l)
    (k m : ℕ) :
    Λ.adams k (Λ.gamma.adams m l) =
      (((1 + X) ^ k - 1) ^ m : ℤ[X]).sum fun n c => c • Λ.gamma.adams n l := by
  rcases eq_or_ne k 0 with rfl | hk
  · rcases eq_or_ne m 0 with rfl | hm
    · rw [pow_zero (_ - 1), ← C_1, sum_C_index] <;> simp
    · simp [hm]
  have h (a : R) : (((1 + X) ^ k - 1) ^ m : ℤ[X]).sum (fun n c => c • a ^ n) =
      ((1 + a) ^ k - 1) ^ m := by
    have := aeval_def a (((1 + X) ^ k - 1) ^ m : ℤ[X])
    rw [eval₂_eq_sum] at this
    simpa [zsmul_eq_mul] using this.symm
  have h1 := h (l - 1)
  have h2 := h (-1)
  rw [sum_def] at h1 h2 ⊢
  simp only [hl.gamma_adams, smul_sub, sum_sub_distrib, h1, h2,
    ← hΛ.coe_adamsRingHom hk, map_sub, map_pow, map_one, map_neg]
  simp [hΛ.coe_adamsRingHom hk, hl.adams_eq_pow hk, hk]

/-- **The Adams operations on the Adams operations of the γ-structure.** In a special λ-ring, `ψᵏ`
sends the `m`th Adams operation `sₘ x` of the γ-structure to `∑ₙ cₙ sₙ x`, where the
`cₙ` are the coefficients of the polynomial `((1 + T)ᵏ - 1)ᵐ`. -/
theorem IsSpecial.adams_gamma_adams (hΛ : Λ.IsSpecial) (k m : ℕ) (x : R) :
    Λ.adams k (Λ.gamma.adams m x) =
      (((1 + X) ^ k - 1) ^ m : ℤ[X]).sum fun n c => c • Λ.gamma.adams n x := by
  -- the identity in the symmetric functions, at `e₁`, holds in every finite alphabet
  have key : (symmetricFunction (binomial ℤ)).adams k
      ((symmetricFunction (binomial ℤ)).gamma.adams m (DirectSum.of _ 1 (stableEsymm ℤ 1))) =
      (((1 + X) ^ k - 1) ^ m : ℤ[X]).sum fun n c =>
        c • (symmetricFunction (binomial ℤ)).gamma.adams n (DirectSum.of _ 1 (stableEsymm ℤ 1)) :=
    SymmetricFunction.ext_specialization fun d => by
      have he : symmetricFunctionSpecialization (binomial ℤ) d
          (DirectSum.of _ 1 (stableEsymm ℤ 1)) = ∑ i, MvPolynomial.X i := by
        simp [MvPolynomial.esymm_one]
      have hline (i : Fin d) := IsSpecial.adams_gamma_adams_of_isLine
        (isSpecial_mvPolynomial_iff.2 isSpecial_binomial_int)
        (isLine_mvPolynomial_X isLine_binomial_one i) k m
      rw [← coe_symmetricFunctionSpecialization (binomial ℤ), PreLambdaHom.map_adams]
      simp only [sum_def, map_sum, map_zsmul, PreLambdaHom.map_gamma_adams, he, hline, smul_sum]
      exact sum_comm
  -- the general case is its image under the morphism with value `x` at `e₁`
  have h := congrArg (hΛ.symmetricFunctionHomEquiv.symm x) key
  simpa only [sum_def, map_sum, map_zsmul, PreLambdaHom.map_adams, PreLambdaHom.map_gamma_adams,
    hΛ.symmetricFunctionHomEquiv_symm_apply_of_stableEsymm_one] using h

/-- **The Adams operations on the Adams operations of the γ-structure, to leading order.** If the
Adams operations `sₙ x` of the γ-structure lie in the steps `F n` of a decreasing sequence of
ideals, then `ψᵏ (sₘ x) ≡ kᵐ sₘ x` modulo `F (m + 1)`. -/
theorem IsSpecial.adams_gamma_adams_sub_pow_mul_mem (hΛ : Λ.IsSpecial) {F : ℕ → Ideal R}
    (hF : Antitone F) {x : R} (hx : ∀ n, Λ.gamma.adams n x ∈ F n) (k m : ℕ) :
    Λ.adams k (Λ.gamma.adams m x) - k ^ m * Λ.gamma.adams m x ∈ F (m + 1) := by
  -- `(1 + T)ᵏ - 1 = k T + ⋯`, so its `m`th power is `kᵐ Tᵐ + ⋯`
  have h0 : ((1 + X) ^ k - 1 : ℤ[X]).coeff 0 = 0 := by simp [coeff_one_add_X_pow]
  have hlt : ∀ n < m, (((1 + X) ^ k - 1) ^ m : ℤ[X]).coeff n = 0 :=
    X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 h0) m)
  have hm : (((1 + X) ^ k - 1) ^ m : ℤ[X]).coeff m = k ^ m := by
    rw [coeff_pow_self_of_coeff_zero h0]
    simp [coeff_one_add_X_pow, coeff_one]
  rw [hΛ.adams_gamma_adams]
  set P : ℤ[X] := ((1 + X) ^ k - 1) ^ m
  have hsum : (k : R) ^ m * Λ.gamma.adams m x =
      ∑ n ∈ range (P.natDegree + m + 1), if n = m then P.coeff n • Λ.gamma.adams n x else 0 := by
    rw [sum_ite_eq', ite_eq_left (mem_range.2 (by omega)), hm]
    simp [zsmul_eq_mul]
  rw [P.sum_over_range' (by simp) (P.natDegree + m + 1) (by omega), hsum, ← sum_sub_distrib]
  refine Ideal.sum_mem _ fun n _ => ?_
  rcases lt_trichotomy n m with h | rfl | h
  · simp [hlt n h, h.ne]
  · simp
  · simpa [h.ne'] using zsmul_mem (hF h (hx n)) _

/-- If the `λⁿ x` lie in the steps `F n` of a multiplicative filtration by ideals, then so do the
Adams operations `ψⁿ x`, which are isobaric polynomials of weight `n` in the `λʲ x`. -/
private theorem adams_mem_of_lambda_mem {F : ℕ → Ideal R} [SetLike.GradedMonoid F] {x : R}
    (hlambda : ∀ n, Λ.lambda n x ∈ F n) (n : ℕ) : Λ.adams n x ∈ F n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : SetLike.GradedMonoid fun n => (F n).restrictScalars ℤ :=
    { one_mem := SetLike.GradedOne.one_mem (A := F)
      mul_mem := fun _ _ _ _ ha hb => SetLike.GradedMul.mul_mem (A := F) ha hb }
  simpa using plethysm_mem_graded (fun n => (F n).restrictScalars ℤ) (i := 1)
    (fun k _ => by simpa using hlambda k)
    (DirectSum.of_mem_summand (M := fun k => stableSymmetricSubmodule ℤ k) n (stablePsum ℤ hn))

/-- Newton's identities transport a congruence `ψ y ≡ cⁿ y` modulo the next step of a multiplicative
filtration by ideals with torsion-free quotients from the Adams operations to the λ-operations. -/
private theorem map_lambda_sub_pow_mul_mem {F : ℕ → Ideal R} (hF : Antitone F)
    (hmul : ∀ m n, F m * F n ≤ F (m + n))
    (htors : ∀ n (i : ℕ) (a : R), i ≠ 0 → (i : R) * a ∈ F n → a ∈ F n) (ψ : R →+* R) (c : R)
    {x : R} (hlambda : ∀ n, Λ.lambda n x ∈ F n)
    (hψ : ∀ n, ψ (Λ.adams n x) - c ^ n * Λ.adams n x ∈ F (n + 1)) (n : ℕ) :
    ψ (Λ.lambda n x) - c ^ n * Λ.lambda n x ∈ F (n + 1) := by
  have : SetLike.GradedMonoid F :=
    { one_mem := by simpa using hlambda 0
      mul_mem := fun m n _ _ ha hb => hmul m n (Ideal.mul_mem_mul ha hb) }
  have hadams (n : ℕ) : Λ.adams n x ∈ F n := adams_mem_of_lambda_mem hlambda n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  refine htors _ n _ hn ?_
  have hsum : ∑ p ∈ antidiagonal n, (-1) ^ p.1 * (ψ (Λ.lambda p.1 x) * ψ (Λ.adams p.2 x) -
      c ^ n * (Λ.lambda p.1 x * Λ.adams p.2 x)) ∈ F (n + 1) := by
    refine Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ ?_
    rcases eq_or_ne p.2 0 with h0 | h0
    · simp [h0]
    rw [mem_antidiagonal] at hp
    have h1 := ih p.1 (by omega)
    have hψp : ψ (Λ.lambda p.1 x) ∈ F p.1 := by
      simpa using add_mem (hF p.1.le_succ h1) (Ideal.mul_mem_left _ (c ^ p.1) (hlambda p.1))
    have h2 := hmul _ _ (Ideal.mul_mem_mul hψp (hψ p.2))
    have h3 := hmul _ _ (Ideal.mul_mem_mul h1 (Ideal.mul_mem_left _ (c ^ p.2) (hadams p.2)))
    rw [show p.1 + (p.2 + 1) = n + 1 by omega] at h2
    rw [show p.1 + 1 + p.2 = n + 1 by omega] at h3
    convert Ideal.add_mem _ h2 h3 using 1
    rw [← hp]
    ring
  have hN := Λ.sum_antidiagonal_lambda_mul_adams n x
  have hN' := congrArg ψ hN
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast] at hN'
  convert Ideal.mul_mem_left _ ((-1) ^ (n + 1)) hsum using 1
  have hsq : (-1 : R) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by simp [← mul_pow]
  have : ∑ p ∈ antidiagonal n, (-1) ^ p.1 * (ψ (Λ.lambda p.1 x) * ψ (Λ.adams p.2 x) -
      c ^ n * (Λ.lambda p.1 x * Λ.adams p.2 x)) = (-1) ^ (n + 1) * n * ψ (Λ.lambda n x) -
        c ^ n * ((-1) ^ (n + 1) * n * Λ.lambda n x) := by
    rw [← hN, ← hN', mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by ring
  rw [this]
  linear_combination (-(n * (ψ (Λ.lambda n x) - c ^ n * Λ.lambda n x))) * hsq

/-! ### The γ-filtration -/

/-- The universal case of
`TauCeti.PreLambdaStructure.IsSpecial.adams_gamma_lambda_sub_pow_mul_mem_gammaFiltration`: in the
ring of symmetric functions, `ψᵏ (γⁱ e₁) - kⁱ γⁱ e₁` is a polynomial in the `γʲ e₁` all of whose
monomials have weight at least `i + 1`. -/
private theorem gammaEquiv_symm_adams_gamma_lambda_sub_mem {k : ℕ} (hk : k ≠ 0) (i : ℕ) :
    (gammaEquiv ℤ).symm ((symmetricFunction (binomial ℤ)).adams k
        ((symmetricFunction (binomial ℤ)).gamma.lambda i (DirectSum.of _ 1 (stableEsymm ℤ 1))) -
      k ^ i * (symmetricFunction (binomial ℤ)).gamma.lambda i
        (DirectSum.of _ 1 (stableEsymm ℤ 1))) ∈
      GradedAlgebra.degreeIdeal (DirectSum.summand ℤ fun k => stableSymmetricSubmodule ℤ k)
        (Nat.castAddMonoidHom ℤ) (fun i hi => absurd hi (Int.natCast_nonneg i).not_gt)
        (i + 1) := by
  set S := symmetricFunction (binomial ℤ)
  set e : SymmetricFunction ℤ := DirectSum.of _ 1 (stableEsymm ℤ 1)
  set F : ℕ → Ideal (SymmetricFunction ℤ) :=
    GradedAlgebra.degreeIdeal (DirectSum.summand ℤ fun k => stableSymmetricSubmodule ℤ k)
      (Nat.castAddMonoidHom ℤ) (fun i hi => absurd hi (Int.natCast_nonneg i).not_gt)
  -- the filtration by weight in the generators `γⁿ e₁`
  let G (n : ℕ) : Ideal (SymmetricFunction ℤ) :=
    (F n).comap ((gammaEquiv ℤ).symm : SymmetricFunction ℤ →+* SymmetricFunction ℤ)
  have hG {n : ℕ} {f : SymmetricFunction ℤ} : f ∈ G n ↔ (gammaEquiv ℤ).symm f ∈ F n := Iff.rfl
  have hanti : Antitone G := fun _ _ h _ hf =>
    hG.2 (GradedAlgebra.degreeIdeal_antitone _ _ _ h (hG.1 hf))
  -- `gammaEquiv` sends `eₙ` to `γⁿ e₁` and the power sum `pₙ` to `sₙ e₁`
  have hmem (n : ℕ) (f : stableSymmetricSubmodule ℤ n) :
      plethysm ℤ S.gamma e (DirectSum.of _ n f) ∈ G n := by
    rw [← plethysm_gammaEquiv, plethysm_symmetricFunction_of_stableEsymm_one isLine_binomial_one,
      hG, AlgEquiv.symm_apply_apply]
    exact GradedAlgebra.le_degreeIdeal _ _ _ (i := n) (by simp) _
      (DirectSum.of_mem_summand (M := fun k => stableSymmetricSubmodule ℤ k) n f)
  have hadams (n : ℕ) : S.gamma.adams n e ∈ G n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simpa only [plethysm_of_stablePsum] using hmem n (stablePsum ℤ hn)
  have hS : S.IsSpecial := isSpecial_symmetricFunction_binomial_int
  rw [← hG, ← hS.coe_adamsRingHom hk]
  refine map_lambda_sub_pow_mul_mem hanti (fun m n => Ideal.mul_le.2 fun a ha b hb => ?_)
    (fun n i a hi ha => ?_) (hS.adamsRingHom hk) k
    (fun n => by simpa only [plethysm_of_stableEsymm] using hmem n (stableEsymm ℤ n))
    (fun n => ?_) i
  · rw [hG, map_mul]
    exact GradedAlgebra.degreeIdeal_mul_mem _ _ _ ha hb
  · -- the ring of symmetric functions over `ℤ` is torsion-free
    rw [hG, GradedAlgebra.mem_degreeIdeal_iff] at ha ⊢
    rw [← Int.cast_natCast, ← zsmul_eq_mul, map_zsmul] at ha
    exact (TauCeti.DirectSum.smul_mem_degreeTail_iff _ _
      (IsSMulRegular.of_ne_zero (Int.natCast_ne_zero.2 hi))).1 ha
  · rw [hS.coe_adamsRingHom hk]
    exact hS.adams_gamma_adams_sub_pow_mul_mem hanti hadams k n

/-- **The Adams operations on the γ-operations**: in a special λ-ring, `ψᵏ (γⁱ x) ≡ kⁱ γⁱ x` modulo
`Fⁱ⁺¹` for `x ∈ I` and `k ≥ 1`. -/
theorem IsSpecial.adams_gamma_lambda_sub_pow_mul_mem_gammaFiltration (hΛ : Λ.IsSpecial)
    {I : Ideal R} {x : R} (hx : x ∈ I) {k : ℕ} (hk : k ≠ 0) (i : ℕ) :
    Λ.adams k (Λ.gamma.lambda i x) - k ^ i * Λ.gamma.lambda i x ∈ Λ.gammaFiltration I (i + 1) := by
  -- the morphism with value `x` at `e₁` sends the polynomials in the `γʲ e₁` of weight at least `n`
  -- into `Fⁿ`
  have h : GradedAlgebra.degreeIdeal (DirectSum.summand ℤ fun k => stableSymmetricSubmodule ℤ k)
      (Nat.castAddMonoidHom ℤ) (fun i hi => absurd hi (Int.natCast_nonneg i).not_gt) (i + 1) ≤
        (Λ.gammaFiltration I (i + 1)).comap (plethysm ℤ Λ.gamma x) :=
    (GradedAlgebra.degreeIdeal_le_iff _ _ _ _ _).2 fun n hn f hf =>
      gammaFiltration_antitone (Int.ofNat_le.1 hn) (plethysm_gamma_mem_gammaFiltration hx hf)
  have := h (gammaEquiv_symm_adams_gamma_lambda_sub_mem hk i)
  simp only [Ideal.mem_comap, RingHom.coe_coe, plethysm_gamma_gammaEquiv_symm,
    ← hΛ.coe_symmetricFunctionHomEquiv_symm_apply] at this
  simpa only [map_sub, map_mul, map_pow, map_natCast, PreLambdaHom.map_adams,
    PreLambdaHom.map_gamma_lambda, hΛ.symmetricFunctionHomEquiv_symm_apply_of_stableEsymm_one]
    using this

/-- The case of a generator of the γ-filtration of
`TauCeti.PreLambdaStructure.IsSpecial.adams_sub_pow_mul_mem_gammaFiltration`. -/
private theorem IsSpecial.adams_list_prod_sub_mem (hΛ : Λ.IsSpecial) {I : Ideal R} {k : ℕ}
    (hk : k ≠ 0) (l : List (ℕ × R)) (hl : ∀ p ∈ l, p.2 ∈ I) :
    Λ.adams k (l.map fun p => Λ.gamma.lambda p.1 p.2).prod -
        k ^ (l.map Prod.fst).sum * (l.map fun p => Λ.gamma.lambda p.1 p.2).prod ∈
      Λ.gammaFiltration I ((l.map Prod.fst).sum + 1) := by
  have : SetLike.GradedMonoid (Λ.gammaFiltration I) :=
    { one_mem := by simp
      mul_mem := fun m n _ _ ha hb => gammaFiltration_mul_le m n (Ideal.mul_mem_mul ha hb) }
  induction l with
  | nil => simp [hΛ.adams_apply_one hk]
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, hΛ.adams_mul]
    have hl' := fun q hq => hl q (List.mem_cons_of_mem p hq)
    set y := (l.map fun p => Λ.gamma.lambda p.1 p.2).prod
    set N := (l.map Prod.fst).sum
    have hy : y ∈ Λ.gammaFiltration I N :=
      SetLike.list_prod_map_mem_graded l _ _ fun q hq =>
        gamma_lambda_mem_gammaFiltration (hl' q hq) q.1
    have hp := hl p List.mem_cons_self
    have h₁ := hΛ.adams_gamma_lambda_sub_pow_mul_mem_gammaFiltration hp hk p.1
    have hψy : Λ.adams k y ∈ Λ.gammaFiltration I N := by
      rw [← sub_add_cancel (Λ.adams k y) (k ^ N * y)]
      exact Ideal.add_mem _ (gammaFiltration_antitone N.le_succ (ih hl'))
        (Ideal.mul_mem_left _ _ hy)
    have h₂ := gammaFiltration_mul_le _ _ (Ideal.mul_mem_mul h₁ hψy)
    have h₃ := gammaFiltration_mul_le _ _ (Ideal.mul_mem_mul
      (Ideal.mul_mem_left _ (k ^ p.1 : R) (gamma_lambda_mem_gammaFiltration (Λ := Λ) hp p.1))
      (ih hl'))
    rw [add_right_comm] at h₂
    rw [← add_assoc] at h₃
    convert Ideal.add_mem _ h₂ h₃ using 1
    ring

/-- **The Adams operations of a special λ-ring preserve the γ-filtration** of every ideal. -/
theorem IsSpecial.adams_mem_gammaFiltration (hΛ : Λ.IsSpecial) {I : Ideal R} {n : ℕ} {x : R}
    (hx : x ∈ Λ.gammaFiltration I n) (k : ℕ) : Λ.adams k x ∈ Λ.gammaFiltration I n := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rw [← hΛ.coe_adamsRingHom hk, ← Ideal.mem_comap]
  refine gammaFiltration_le_iff.2 (fun l hl hn => ?_) hx
  rw [Ideal.mem_comap, hΛ.coe_adamsRingHom hk]
  refine (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ (k ^ (l.map Prod.fst).sum : R)
    (list_prod_mem_gammaFiltration l hl hn))).1 ?_
  exact gammaFiltration_antitone (by omega)
    (hΛ.adams_list_prod_sub_mem hk l fun p hp => (hl p hp).2)

/-- **The Adams operations on the γ-graded quotients.** Let `Λ` be a special λ-ring structure on `R`
and `I` an ideal such that `ψᵏ r ≡ r` modulo `F¹` for every `r`, for instance the kernel of an
augmentation onto a binomial λ-ring. Then `ψᵏ x ≡ kⁿ x` modulo `Fⁿ⁺¹` for `x ∈ Fⁿ`. -/
theorem IsSpecial.adams_sub_pow_mul_mem_gammaFiltration (hΛ : Λ.IsSpecial) {I : Ideal R} {k : ℕ}
    (hI : ∀ r, Λ.adams k r - r ∈ Λ.gammaFiltration I 1) {n : ℕ} {x : R}
    (hx : x ∈ Λ.gammaFiltration I n) :
    Λ.adams k x - k ^ n * x ∈ Λ.gammaFiltration I (n + 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa using hI x
  rcases eq_or_ne k 0 with rfl | hk
  · simp [hn0]
  -- the elements of `Fⁿ` satisfying the congruence form an ideal
  let J : Ideal R :=
    { carrier := {y | y ∈ Λ.gammaFiltration I n ∧
        Λ.adams k y - k ^ n * y ∈ Λ.gammaFiltration I (n + 1)}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by
        rw [map_add, mul_add, add_sub_add_comm]
        exact add_mem ha.2 hb.2⟩
      smul_mem' := fun r y hy => ⟨Ideal.mul_mem_left _ r hy.1, by
        have h := gammaFiltration_mul_le _ _
          (Ideal.mul_mem_mul (hI r) (hΛ.adams_mem_gammaFiltration hy.1 k))
        rw [add_comm 1 n] at h
        rw [smul_eq_mul, hΛ.adams_mul]
        convert add_mem h (Ideal.mul_mem_left _ r hy.2) using 1
        ring⟩ }
  refine (gammaFiltration_le_iff (J := J).2 (fun l hl hn => ?_) hx).2
  have hprod := list_prod_mem_gammaFiltration (Λ := Λ) l hl hn
  refine ⟨hprod, ?_⟩
  rcases hn.eq_or_lt with h | h
  · rw [h]
    exact hΛ.adams_list_prod_sub_mem hk l fun p hp => (hl p hp).2
  · have hprod' := list_prod_mem_gammaFiltration (Λ := Λ) l hl h
    exact sub_mem (hΛ.adams_mem_gammaFiltration hprod' k) (Ideal.mul_mem_left _ _ hprod')

/-- **The product of the operators `ψᵏ - kⁱ`, `m ≤ i < n`, maps `Fᵐ` into `Fⁿ`**, under the
hypotheses of `TauCeti.PreLambdaStructure.IsSpecial.adams_sub_pow_mul_mem_gammaFiltration`. If
`Fⁿ = 0`, the polynomial `∏_{m ≤ i < n} (T - kⁱ)` therefore annihilates `ψᵏ` on `Fᵐ`. -/
theorem IsSpecial.aeval_adams_prod_mem_gammaFiltration (hΛ : Λ.IsSpecial) {I : Ideal R} {k : ℕ}
    (hI : ∀ r, Λ.adams k r - r ∈ Λ.gammaFiltration I 1) {m : ℕ} (n : ℕ) {x : R}
    (hx : x ∈ Λ.gammaFiltration I m) :
    aeval (Λ.adams k).toIntLinearMap (∏ i ∈ Ico m n, (X - C ((k : ℤ) ^ i))) x ∈
      Λ.gammaFiltration I n := by
  rcases le_total n m with h | h
  · simpa [Ico_eq_empty_of_le h] using gammaFiltration_antitone h hx
  induction n, h using Nat.le_induction with
  | base => simpa using hx
  | succ n hmn ih =>
    rw [prod_Ico_succ_top hmn, mul_comm, aeval_mul, mul_apply_eq_comp, map_sub, aeval_X,
      aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply, zsmul_eq_mul]
    simpa using hΛ.adams_sub_pow_mul_mem_gammaFiltration hI ih

end PreLambdaStructure

/-- **The Adams operations on the γ-graded quotients of an augmentation.** Let `ε : R → H` be a
morphism from a special λ-ring, and suppose that `ψᵏ` is the identity of `H`, as it is for the
binomial structure and `k ≥ 1`. Then `ψᵏ` acts on the `n`th graded quotient of the γ-filtration of
`ker ε` as multiplication by `kⁿ`. -/
theorem PreLambdaHom.adams_sub_pow_mul_mem_gammaFiltration {R H : Type*} [CommRing R] [CommRing H]
    {Λ : PreLambdaStructure R} {Λ' : PreLambdaStructure H} (ε : PreLambdaHom Λ Λ')
    (hΛ : Λ.IsSpecial) {k : ℕ} (hψ : ∀ h, Λ'.adams k h = h) {n : ℕ} {x : R}
    (hx : x ∈ Λ.gammaFiltration (RingHom.ker (ε : R →+* H)) n) :
    Λ.adams k x - k ^ n * x ∈ Λ.gammaFiltration (RingHom.ker (ε : R →+* H)) (n + 1) :=
  hΛ.adams_sub_pow_mul_mem_gammaFiltration (ε.adams_sub_mem_gammaFiltration_one hψ) hx

end TauCeti
