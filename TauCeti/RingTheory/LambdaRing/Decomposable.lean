/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Adams
public import TauCeti.RingTheory.LambdaRing.Special
import TauCeti.RingTheory.LambdaRing.FreeSpecial
import TauCeti.RingTheory.MvPolynomial.Ideal.Monomial

/-!
# The λ-operations modulo decomposable elements

Let `K` be a λ-ideal of a pre-λ ring. For `n ≥ 1` the operation `λⁿ` is not additive, but its
deviation from additivity on `K` is a sum of products of two elements of `K`, so that `λⁿ` is
additive on the module `K / K²` of indecomposables. In a special λ-ring its deviation from
linearity is similarly controlled by the Adams operation:

```text
λⁿ (x y) ≡ ψⁿ(x) λⁿ(y)        (mod products λʰ(x) λⁱ(y) λʲ(y) with h, i, j ≥ 1),
```

so `λⁿ` is `ψⁿ`-semilinear on `K / K²`. No denominators are needed: Newton's identities give `n`
times the congruence, and the factor `n` is cancelled in the free special λ-ring on two generators.

It follows that in a special λ-ring an ideal is a λ-ideal as soon as the positive λ-operations of
its generators lie in it.

## Main results

* `TauCeti.PreLambdaStructure.IsLambdaIdeal.lambda_add_sub_mem_sq`: `λⁿ` is additive on `K`
  modulo `K²`.
* `TauCeti.PreLambdaStructure.IsSpecial.lambda_mul_sub_adams_mul_lambda_mem`: if the ideal `I`
  contains the positive λ-operations of `x` and `J` those of `y`, then
  `λⁿ (x y) ≡ ψⁿ(x) λⁿ(y)` modulo `I J²`.
* `TauCeti.PreLambdaStructure.IsSpecial.lambda_mul_sub_adams_mul_lambda_mem_sq`: `λⁿ` is
  `ψⁿ`-semilinear on `K` modulo `K²`.
* `TauCeti.PreLambdaStructure.IsSpecial.isLambdaIdeal_span`: λ-ideals from generators.

## References

* C. A. Weibel, *The K-book*, §II.4.
* M. F. Atiyah and D. O. Tall, *Group representations, λ-rings and the J-homomorphism*,
  Topology 8 (1969), §I.
-/

public section

open Finset

namespace TauCeti

namespace PreLambdaStructure

variable {R : Type*} [CommRing R] {Λ : PreLambdaStructure R}

/-- **The λ-operations are additive modulo decomposable elements**: for `n ≥ 1` and `x`, `y` in a
λ-ideal `I`, `λⁿ (x + y) ≡ λⁿ x + λⁿ y` modulo `I²`. -/
theorem IsLambdaIdeal.lambda_add_sub_mem_sq {I : Ideal R} (hI : Λ.IsLambdaIdeal I) {x y : R}
    (hx : x ∈ I) (hy : y ∈ I) {n : ℕ} (hn : n ≠ 0) :
    Λ.lambda n (x + y) - (Λ.lambda n x + Λ.lambda n y) ∈ I ^ 2 := by
  have h0 : ((0, n) : ℕ × ℕ) ∈ (antidiagonal n).filter fun p => p.2 ≠ 0 := by simp [hn]
  rw [Λ.lambda_add_eq_add_sum, ← add_sum_erase _ _ h0, lambda_zero, one_mul, ← add_assoc,
    add_sub_cancel_left, sq]
  refine sum_mem fun p hp => ?_
  simp only [mem_erase, mem_filter, HasAntidiagonal.mem_antidiagonal, ne_eq, Prod.ext_iff] at hp
  exact Ideal.mul_mem_mul (hI.lambda_mem (by omega) hx) (hI.lambda_mem hp.2.2 hy)

/-- The case of `TauCeti.PreLambdaStructure.IsSpecial.lambda_mul_sub_adams_mul_lambda_mem` in which
`R / I J²` is torsion-free. -/
private theorem lambda_mul_sub_mem_of_torsionFree (hΛ : Λ.IsSpecial) {I J : Ideal R}
    (htors : ∀ (i : ℕ) (a : R), i ≠ 0 → (i : R) * a ∈ I * J ^ 2 → a ∈ I * J ^ 2) {x y : R}
    (hx : ∀ n ≠ 0, Λ.lambda n x ∈ I) (hy : ∀ n ≠ 0, Λ.lambda n y ∈ J) {n : ℕ} (hn : n ≠ 0) :
    Λ.lambda n (x * y) - Λ.adams n x * Λ.lambda n y ∈ I * J ^ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  refine htors n _ hn ?_
  have hxy : ∑ i ∈ Ico 1 n, (-1) ^ (i + 1) * Λ.lambda i (x * y) * Λ.adams (n - i) (x * y) ∈
      I * J ^ 2 := sum_mem fun i hi => by
    rw [mem_Ico] at hi
    have hi0 : i ≠ 0 := by omega
    have h : Λ.lambda i (x * y) ∈ I * J :=
      (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_mul (adams_mem hx i) (hy i hi0))).1
        (Ideal.mul_mono_right (Ideal.pow_le_self two_ne_zero) (ih i hi.2 hi0))
    rw [hΛ.adams_mul, sq, ← mul_assoc I]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ (adams_mem hy _))
  have hyy : ∑ i ∈ Ico 1 n, (-1) ^ (i + 1) * Λ.lambda i y * Λ.adams (n - i) y ∈ J ^ 2 :=
    sum_mem fun i hi => by
      rw [mem_Ico] at hi
      rw [sq]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (hy i (by omega))) (adams_mem hy _)
  have h := Ideal.mul_mem_left _ ((-1) ^ (n + 1))
    (sub_mem (Ideal.mul_mem_mul (adams_mem hx n) hyy) hxy)
  have hsq : (-1 : R) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
  have hmul := hΛ.adams_mul n x y
  rw [Λ.adams_eq_sum n (x * y), Λ.adams_eq_sum n y] at hmul
  convert h using 1
  linear_combination (-(n : R) * (Λ.lambda n (x * y) - Λ.adams n x * Λ.lambda n y)) * hsq +
    (-1) ^ (n + 1) * hmul

/-- **The λ-operations of a product modulo decomposable elements**: let `I` and `J` be ideals of a
special λ-ring containing `λⁿ x`, respectively `λⁿ y`, for every `n ≥ 1`. Then
`λⁿ (x y) ≡ ψⁿ(x) λⁿ(y)` modulo `I J²` for `n ≥ 1`. -/
theorem IsSpecial.lambda_mul_sub_adams_mul_lambda_mem (hΛ : Λ.IsSpecial) {I J : Ideal R} {x y : R}
    (hx : ∀ n ≠ 0, Λ.lambda n x ∈ I) (hy : ∀ n ≠ 0, Λ.lambda n y ∈ J) {n : ℕ} (hn : n ≠ 0) :
    Λ.lambda n (x * y) - Λ.adams n x * Λ.lambda n y ∈ I * J ^ 2 := by
  let K (b : Bool) : Ideal (MvPolynomial (Bool × ℕ) ℤ) :=
    Ideal.span (MvPolynomial.X '' {v | v.1 = b})
  have hK (b : Bool) : ∀ n ≠ 0, (freeSpecial Bool).lambda n (MvPolynomial.X (b, 0)) ∈ K b := by
    rintro (_ | n) hn
    · exact absurd rfl hn
    · rw [freeSpecial_lambda_X]
      exact Ideal.subset_span ⟨(b, n), rfl, rfl⟩
  have hmon : (K false * K true ^ 2).IsMonomial :=
    (Ideal.isMonomial_span_X_image _).mul ((Ideal.isMonomial_span_X_image _).pow 2)
  have huniv := lambda_mul_sub_mem_of_torsionFree (isSpecial_freeSpecial Bool)
    (fun i a hi ha => (hmon.smul_mem_iff (c := (i : ℤ))
      (IsSMulRegular.of_ne_zero (by exact_mod_cast hi))).1 (by
        rwa [MvPolynomial.smul_eq_C_mul, map_natCast])) (hK false) (hK true) hn
  let φ := hΛ.freeSpecialHomEquiv.symm fun b : Bool => cond b y x
  have hφ (b : Bool) : φ (MvPolynomial.X (b, 0)) = cond b y x := by
    rw [← hΛ.freeSpecialHomEquiv_apply, Equiv.apply_symm_apply]
  have hφK (b : Bool) {L : Ideal R} (hL : ∀ n ≠ 0, Λ.lambda n (cond b y x) ∈ L) :
      (K b).map (φ : MvPolynomial (Bool × ℕ) ℤ →+* R) ≤ L := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨⟨b, n⟩, rfl, rfl⟩, rfl⟩
    rw [← freeSpecial_lambda_X, RingHom.coe_coe, PreLambdaHom.map_lambda, hφ]
    exact hL _ n.succ_ne_zero
  have h := Ideal.mem_map_of_mem (φ : MvPolynomial (Bool × ℕ) ℤ →+* R) huniv
  rw [Ideal.map_mul, Ideal.map_pow] at h
  simpa [hφ] using Ideal.mul_mono (hφK false hx) (Ideal.pow_right_mono (hφK true hy) 2) h

/-- **The λ-operations are semilinear modulo decomposable elements**: for `n ≥ 1`, `y` in a λ-ideal
`I` of a special λ-ring and any `r`, `λⁿ (r y) ≡ ψⁿ(r) λⁿ(y)` modulo `I²`. -/
theorem IsSpecial.lambda_mul_sub_adams_mul_lambda_mem_sq (hΛ : Λ.IsSpecial) {I : Ideal R}
    (hI : Λ.IsLambdaIdeal I) (r : R) {y : R} (hy : y ∈ I) {n : ℕ} (hn : n ≠ 0) :
    Λ.lambda n (r * y) - Λ.adams n r * Λ.lambda n y ∈ I ^ 2 := by
  simpa using hΛ.lambda_mul_sub_adams_mul_lambda_mem (I := ⊤) (x := r) (by simp)
    (fun m hm => hI.lambda_mem hm hy) hn

/-- **λ-ideals from generators**: in a special λ-ring, the ideal spanned by a set `S` is a λ-ideal
as soon as it contains `λⁿ s` for every `s ∈ S` and `n ≥ 1`. -/
theorem IsSpecial.isLambdaIdeal_span (hΛ : Λ.IsSpecial) {S : Set R}
    (hS : ∀ s ∈ S, ∀ n ≠ 0, Λ.lambda n s ∈ Ideal.span S) : Λ.IsLambdaIdeal (Ideal.span S) := by
  rw [isLambdaIdeal_iff]
  intro n hn x hx
  induction hx using Submodule.span_induction generalizing n with
  | mem s hs => exact hS s hs n hn
  | zero => simp [Λ.lambda_apply_zero_of_ne_zero hn]
  | add x y _ _ hx hy =>
    rw [Λ.lambda_add_eq_add_sum]
    exact add_mem (hx n hn) (sum_mem fun p hp =>
      Ideal.mul_mem_left _ _ (hy _ (mem_filter.1 hp).2))
  | smul r y _ hy =>
    have h := hΛ.lambda_mul_sub_adams_mul_lambda_mem (I := ⊤) (J := Ideal.span S) (x := r) (y := y)
      (by simp) hy hn
    exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ _ (hy n hn))).1
      (Ideal.pow_le_self two_ne_zero (Ideal.mul_le_right h))

end PreLambdaStructure

end TauCeti
