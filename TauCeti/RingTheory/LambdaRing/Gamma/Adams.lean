/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Gamma.Basic
public import TauCeti.RingTheory.LambdaRing.Special
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Gamma

import TauCeti.RingTheory.FilteredAlgebra.Basic
import TauCeti.RingTheory.LambdaRing.Gamma.ZerothQuotient
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.PowerSum
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Universal
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.Order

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
functions, whose homogeneous components are torsion-free
(`TauCeti.PreLambdaStructure.map_lambda_sub_pow_mul_mem`).

## Main results

* `TauCeti.PreLambdaStructure.IsLine.gamma_adams`: `sₙ l = (l - 1)ⁿ - (-1)ⁿ` for a line element `l`.
* `TauCeti.PreLambdaStructure.IsSpecial.adams_gamma_adams`: `ψᵏ (sₘ x) = ∑ₙ cₙ sₙ x`, where `cₙ` are
  the coefficients of `((1 + T)ᵏ - 1)ᵐ`.
* `TauCeti.PreLambdaStructure.IsSpecial.adams_gamma_adams_sub_pow_mul_mem`: its leading term,
  `ψᵏ (sₘ x) ≡ kᵐ sₘ x`.
* `TauCeti.PreLambdaStructure.IsSpecial.adams_gamma_lambda_sub_pow_mul_mem_gammaFiltration`:
  `ψᵏ (γⁱ x) ≡ kⁱ γⁱ x` modulo `Fⁱ⁺¹` for `x ∈ I`.
* `TauCeti.SymmetricFunction.gammaEquiv_symm_adams_gamma_lambda_sub_apply_eq_zero`: its universal
  form, `ψᵏ (γⁱ e₁) - kⁱ γⁱ e₁` is a polynomial in the `γʲ e₁` whose monomials have weight at least
  `i + 1`.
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
  -- with `G = 1 / (1 + t)`, the total operation at `-t` is `1 - l t G`, and `(t G)' = G²`
  set G : R⟦X⟧ := PowerSeries.mk fun n => (-1) ^ n with hGdef
  have hG : G * (1 + X) = 1 := mk_neg_one_pow_mul_one_add_eq_one R
  have hGX : d⁄dX (X * G) = G ^ 2 := by
    have hG' : d⁄dX G = -G ^ 2 := by simpa [smul_eq_mul] using (d⁄dX).leibniz_of_mul_eq_one hG
    rw [Derivation.leibniz, hG', derivative_X, smul_eq_mul, smul_eq_mul]
    linear_combination -G * hG
  have hγ : rescale (-1) (Λ.gamma.totalSeries l) = 1 - C l * (X * G) := by
    have h1 : rescale (-1 : R) (PowerSeries.mk 1 : R⟦X⟧) = G := by ext; simp [hGdef]
    simp [hl.totalSeries_gamma, h1, rescale_X, sub_eq_add_neg]
  -- the total operation factors as `(1 - (l - 1) t) G`, whose first factor is inverse to `Q`
  have hfac : 1 - C l * (X * G) = G * (1 - C (l - 1) * X) := by
    rw [map_sub, map_one]
    linear_combination -hG
  have hQ := powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (l - 1)
  set Q : R⟦X⟧ := PowerSeries.mk fun n => (l - 1) ^ n with hQdef
  have h : Q - G = Λ.gamma.adamsSeries l := by
    rw [eq_adamsSeries_iff, hγ, map_sub, Derivation.leibniz, hGX, derivative_C,
      Derivation.map_one_eq_zero, smul_zero, add_zero, smul_eq_mul]
    linear_combination (Q - G) * hfac + G * hQ + G * hfac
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
additive subgroups, then `ψᵏ (sₘ x) ≡ kᵐ sₘ x` modulo `F (m + 1)`. -/
theorem IsSpecial.adams_gamma_adams_sub_pow_mul_mem (hΛ : Λ.IsSpecial) {F : ℕ → AddSubgroup R}
    (hF : Antitone F) {x : R} (hx : ∀ n, Λ.gamma.adams n x ∈ F n) (k m : ℕ) :
    Λ.adams k (Λ.gamma.adams m x) - k ^ m * Λ.gamma.adams m x ∈ F (m + 1) := by
  -- `(1 + T)ᵏ - 1 = k T + ⋯`, so its `m`th power is `kᵐ Tᵐ + ⋯`
  have h0 : ((1 + X) ^ k - 1 : ℤ[X]).coeff 0 = 0 := by simp [coeff_one_add_X_pow]
  have hlt : ∀ n < m, (((1 + X) ^ k - 1) ^ m : ℤ[X]).coeff n = 0 :=
    X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 h0) m)
  have hm : (((1 + X) ^ k - 1) ^ m : ℤ[X]).coeff m = k ^ m := by
    have h := PowerSeries.coeff_pow_mul_of_le_order
      (PowerSeries.one_le_order_iff_constCoeff_eq_zero.2 (by simp)) m
      (f := (((1 + X) ^ k - 1 : ℤ[X]) : PowerSeries ℤ)) (n := 1)
    rw [one_mul, ← Polynomial.coe_pow, coeff_coe, coeff_coe] at h
    simpa [coeff_one_add_X_pow, coeff_one] using h
  rw [hΛ.adams_gamma_adams]
  set P : ℤ[X] := ((1 + X) ^ k - 1) ^ m
  have hsum : (k : R) ^ m * Λ.gamma.adams m x =
      ∑ n ∈ range (P.natDegree + m + 1), if n = m then P.coeff n • Λ.gamma.adams n x else 0 := by
    rw [sum_ite_eq', ite_eq_left (mem_range.2 (by omega)), hm]
    simp [zsmul_eq_mul]
  rw [P.sum_over_range' (by simp) (P.natDegree + m + 1) (by omega), hsum, ← sum_sub_distrib]
  refine sum_mem fun n _ => ?_
  rcases lt_trichotomy n m with h | rfl | h
  · simp [hlt n h, h.ne]
  · simp
  · simpa [h.ne'] using zsmul_mem (hF h (hx n)) _

/-! ### The γ-filtration -/

/-- **The universal remainder of `ψᵏ γⁱ`**: in the ring of symmetric functions, the polynomial in
the `γʲ e₁` that expresses `ψᵏ (γⁱ e₁) - kⁱ γⁱ e₁` has only monomials of weight at least `i + 1`. Here
`TauCeti.SymmetricFunction.gammaEquiv` sends `eⱼ` to `γʲ e₁`, so the polynomial is the preimage
under it, with `eⱼ` for `γʲ e₁`, and the weight is the degree. -/
theorem _root_.TauCeti.SymmetricFunction.gammaEquiv_symm_adams_gamma_lambda_sub_apply_eq_zero
    {k : ℕ} (hk : k ≠ 0) {i j : ℕ} (hj : j ≤ i) :
    (gammaEquiv ℤ).symm ((symmetricFunction (binomial ℤ)).adams k
        ((symmetricFunction (binomial ℤ)).gamma.lambda i (DirectSum.of _ 1 (stableEsymm ℤ 1))) -
      k ^ i * (symmetricFunction (binomial ℤ)).gamma.lambda i
        (DirectSum.of _ 1 (stableEsymm ℤ 1))) j = 0 := by
  set S := symmetricFunction (binomial ℤ)
  set e : SymmetricFunction ℤ := DirectSum.of _ 1 (stableEsymm ℤ 1) with he
  -- the filtration by degree, and its transport `G` along `gammaEquiv`, by weight in the `γⁿ e₁`
  let F := GradedAlgebra.degreeFiltration
    (DirectSum.summand ℤ fun k => stableSymmetricSubmodule ℤ k)
    (Nat.castAddMonoidHom ℤ) (fun i hi => absurd hi (Int.natCast_nonneg i).not_gt)
  let G (n : ℕ) : Ideal (SymmetricFunction ℤ) := (F.ideal n).comap (gammaEquiv ℤ).symm
  have hG {n : ℕ} {f : SymmetricFunction ℤ} :
      f ∈ G n ↔ ∀ j < n, (gammaEquiv ℤ).symm f j = 0 := by
    simp [G, F, TauCeti.DirectSum.mem_degreeTail_summand_iff]
  have : SetLike.GradedMonoid F.ideal :=
    { one_mem := by simp
      mul_mem := fun _ _ _ _ => F.mul_mem }
  have : SetLike.GradedMonoid G :=
    Ideal.gradedMonoid_comap F.ideal ((gammaEquiv ℤ).symm : SymmetricFunction ℤ →+* _)
  have hanti : Antitone G := fun _ _ h => Ideal.comap_mono (F.antitone h)
  -- `gammaEquiv` sends `eₙ` to `γⁿ e₁`
  have hlambda (n : ℕ) : S.gamma.lambda n e ∈ G n := by
    rw [hG, ← plethysm_of_stableEsymm (R := ℤ), ← plethysm_gammaEquiv, he,
      ← stablePsum_one_eq_stableEsymm, plethysm_stablePsum_one isLine_binomial_one,
      AlgHom.id_apply, AlgEquiv.symm_apply_apply]
    exact fun j hj => DirectSum.of_eq_of_ne _ _ _ hj.ne
  have hadams (n : ℕ) : S.gamma.adams n e ∈ G n := by
    simpa using adams_mem_graded (𝒜 := G) (i := 1) (fun k _ => by simpa using hlambda k) n
  have hS : S.IsSpecial := isSpecial_symmetricFunction_binomial_int
  refine hG.1 ?_ j (Nat.lt_succ_of_le hj)
  rw [← hS.coe_adamsRingHom hk]
  refine map_lambda_sub_pow_mul_mem hanti (fun n i a hi ha => hG.2 fun j hj => ?_)
    (hS.adamsRingHom hk) k hlambda (fun n => ?_) i
  · -- the ring of symmetric functions over `ℤ` is torsion-free
    have h := hG.1 ha j hj
    rw [← nsmul_eq_mul, map_nsmul, DirectSum.smul_apply] at h
    exact (smul_eq_zero.1 h).resolve_left hi
  · rw [hS.coe_adamsRingHom hk]
    exact hS.adams_gamma_adams_sub_pow_mul_mem (F := fun n => (G n).toAddSubgroup)
      (fun _ _ h => hanti h) hadams k n

/-- **The Adams operations on the γ-operations**: in a special λ-ring, `ψᵏ (γⁱ x) ≡ kⁱ γⁱ x` modulo
`Fⁱ⁺¹` for `x ∈ I` and `k ≥ 1`. -/
theorem IsSpecial.adams_gamma_lambda_sub_pow_mul_mem_gammaFiltration (hΛ : Λ.IsSpecial)
    {I : Ideal R} {x : R} (hx : x ∈ I) {k : ℕ} (hk : k ≠ 0) (i : ℕ) :
    Λ.adams k (Λ.gamma.lambda i x) - k ^ i * Λ.gamma.lambda i x ∈ Λ.gammaFiltration I (i + 1) := by
  -- the morphism with value `x` at `e₁` sends the polynomials in the `γʲ e₁` of weight at least `n`
  -- into `Fⁿ`
  have h := plethysm_gamma_mem_gammaFiltration (Λ := Λ) (n := i + 1) hx fun _ hj =>
    gammaEquiv_symm_adams_gamma_lambda_sub_apply_eq_zero hk (Nat.le_of_lt_succ hj)
  rw [plethysm_gamma_gammaEquiv_symm, ← hΛ.coe_symmetricFunctionHomEquiv_symm_apply] at h
  simpa only [map_sub, map_mul, map_pow, map_natCast, PreLambdaHom.map_adams,
    PreLambdaHom.map_gamma_lambda, hΛ.symmetricFunctionHomEquiv_symm_apply_of_stableEsymm_one]
    using h

/-- The case of a generator of the γ-filtration of
`TauCeti.PreLambdaStructure.IsSpecial.adams_sub_pow_mul_mem_gammaFiltration`. -/
private theorem IsSpecial.adams_list_prod_sub_mem (hΛ : Λ.IsSpecial) {I : Ideal R} {k : ℕ}
    (hk : k ≠ 0) (l : List (ℕ × R)) (hl : ∀ p ∈ l, p.2 ∈ I) :
    Λ.adams k (l.map fun p => Λ.gamma.lambda p.1 p.2).prod -
        k ^ (l.map Prod.fst).sum * (l.map fun p => Λ.gamma.lambda p.1 p.2).prod ∈
      Λ.gammaFiltration I ((l.map Prod.fst).sum + 1) := by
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
    exact Ideal.mul_sub_pow_mul_mem gammaFiltration_antitone
      (gamma_lambda_mem_gammaFiltration hp p.1) hy
      (hΛ.adams_gamma_lambda_sub_pow_mul_mem_gammaFiltration hp hk p.1) (ih hl')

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
        simpa [hΛ.adams_mul] using Ideal.mul_sub_pow_mul_mem gammaFiltration_antitone (m := 0)
          (a := r) (by simp) hy.1 (by simpa using hI r) hy.2⟩ }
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
    rw [prod_Ico_succ_top hmn, mul_comm]
    simpa only [aeval_mul, mul_apply_eq_comp, map_sub, LinearMap.sub_apply, aeval_X, aeval_C,
      Module.algebraMap_end_apply, zsmul_eq_mul, Int.cast_pow, Int.cast_natCast,
      AddMonoidHom.coe_toIntLinearMap] using hΛ.adams_sub_pow_mul_mem_gammaFiltration hI ih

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
