/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.RingTheory.LambdaRing.Gamma.Adams

import TauCeti.Algebra.GradedMonoid
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.RingTheory.FilteredAlgebra.Basic
import TauCeti.RingTheory.LambdaRing.Decomposable
import TauCeti.RingTheory.LambdaRing.Gamma.ZerothQuotient
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Universal

/-!
# The λ- and γ-operations on the γ-graded quotients

Let `Λ` be a special λ-ring structure on `R` and `I` an ideal of `R`, with γ-filtration `Fⁿ`. Every
`Fⁿ` is a λ-ideal, so `R / Fⁿ` is again a special λ-ring. Suppose that `ψᵏ r ≡ r` modulo `F¹` for
every `r` and `k ≥ 1`; the main example is the kernel of an augmentation `ε : R → H` onto a binomial
λ-ring. Then the operations act on the graded quotient `Fⁿ / Fⁿ⁺¹`, for `n ≥ 1`, by integers:

```text
λᵏ x ≡ (-1)ᵏ⁻¹ kⁿ⁻¹ x,        γᵏ x ≡ (-1)ᵏ⁻¹ (k - 1)! S(n, k) x        (mod Fⁿ⁺¹)
```

for `x ∈ Fⁿ` and `k ≥ 1`, where `S(n, k)` is the Stirling number of the second kind. In particular
`γⁿ x ≡ (-1)ⁿ⁻¹ (n - 1)! x`. The signs are written `(-1)ᵏ⁺¹` to avoid truncated subtraction.

Newton's identities only give `k` times the first congruence, and the quotients `Fⁿ / Fⁿ⁺¹` can have
torsion. The factor `k` is cancelled in universal cases. For `γⁱ x` with `x ∈ I` it is cancelled in
the ring of symmetric functions, filtered by weight in the `γʲ e₁`. Products are handled by the
congruence `λᵏ (x y) ≡ ψᵏ(x) λᵏ(y)` modulo decomposable elements
(`TauCeti.PreLambdaStructure.IsSpecial.lambda_mul_sub_adams_mul_lambda_mem`). The second congruence
follows from the first, since `γᵏ = ∑ⱼ (k - 1 choose j) λʲ⁺¹` and the alternating sum
`∑ⱼ (-1)ʲ (k - 1 choose j) (j + 1)ⁿ⁻¹` is a finite difference of the function `t ↦ tⁿ⁻¹`.

## Main results

In the namespace `TauCeti.PreLambdaStructure`, for a special λ-ring:

* `IsSpecial.lambda_gamma_lambda_sub_neg_one_pow_mul_pow_mul_mem_gammaFiltration`:
  `λᵏ (γⁱ x) ≡ (-1)ᵏ⁺¹ kⁱ⁻¹ γⁱ x` modulo `Fⁱ⁺¹` for `x ∈ I`.
* `IsSpecial.isLambdaIdeal_gammaFiltration`: `Fⁿ` is a λ-ideal.
* `IsSpecial.lambda_sub_neg_one_pow_mul_pow_mul_mem_gammaFiltration`:
  `λᵏ x ≡ (-1)ᵏ⁺¹ kⁿ⁻¹ x` modulo `Fⁿ⁺¹` for `x ∈ Fⁿ`.
* `IsSpecial.gamma_lambda_sub_neg_one_pow_mul_factorial_mul_stirlingSecond_mul_mem_gammaFiltration`:
  `γᵏ x ≡ (-1)ᵏ⁺¹ (k - 1)! S(n, k) x` modulo `Fⁿ⁺¹` for `x ∈ Fⁿ`.
* `IsSpecial.gamma_lambda_self_sub_neg_one_pow_mul_factorial_mul_mem_gammaFiltration`:
  `γⁿ x ≡ (-1)ⁿ⁺¹ (n - 1)! x` modulo `Fⁿ⁺¹` for `x ∈ Fⁿ`.

For the kernel of an augmentation, the last congruences for `λᵏ` and `γⁿ` are
`TauCeti.PreLambdaHom.lambda_sub_neg_one_pow_mul_pow_mul_mem_gammaFiltration` and
`TauCeti.PreLambdaHom.gamma_lambda_self_sub_neg_one_pow_mul_factorial_mul_mem_gammaFiltration`.

## References

* C. A. Weibel, *The K-book*, §II.4, Proposition 4.9.
* C. Soulé, *Opérations en K-théorie algébrique*, Canad. J. Math. 37 (1985), §1.5.
-/

public section

open Finset

namespace TauCeti

open PreLambdaStructure SymmetricFunction

/-- **The λ-operations on the `γⁱ e₁`**: in the ring of symmetric functions, for `i, k ≥ 1`,
`λᵏ (γⁱ e₁) - (-1)ᵏ⁺¹ kⁱ⁻¹ γⁱ e₁` is a polynomial in the `γʲ e₁` whose monomials have weight at
least `i + 1`. -/
theorem SymmetricFunction.lambda_gamma_lambda_sub_neg_one_pow_mul_pow_mul_mem_gammaWeightIdeal
    {k i : ℕ} (hk : k ≠ 0) (hi : i ≠ 0) :
    (symmetricFunction (binomial ℤ)).lambda k ((symmetricFunction (binomial ℤ)).gamma.lambda i
        (DirectSum.of _ 1 (stableEsymm ℤ 1))) -
      (-1) ^ (k + 1) * k ^ (i - 1) * (symmetricFunction (binomial ℤ)).gamma.lambda i
        (DirectSum.of _ 1 (stableEsymm ℤ 1)) ∈ gammaWeightIdeal ℤ (i + 1) :=
  lambda_sub_neg_one_pow_mul_pow_mul_mem_of_adams gammaWeightIdeal_antitone
    (fun _ _ hj => mem_gammaWeightIdeal_of_natCast_mul_mem hj) hi
    (gamma_lambda_mem_gammaWeightIdeal isLine_binomial_one i)
    (fun _ hj => adams_gamma_lambda_sub_pow_mul_mem_gammaWeightIdeal hj i) hk

namespace PreLambdaStructure

variable {R : Type*} [CommRing R] {Λ : PreLambdaStructure R} {I : Ideal R} {k n : ℕ} {x : R}

/-- **The λ-operations on the γ-operations**: in a special λ-ring,
`λᵏ (γⁱ x) ≡ (-1)ᵏ⁺¹ kⁱ⁻¹ γⁱ x` modulo `Fⁱ⁺¹` for `x ∈ I` and `i, k ≥ 1`. -/
theorem IsSpecial.lambda_gamma_lambda_sub_neg_one_pow_mul_pow_mul_mem_gammaFiltration
    (hΛ : Λ.IsSpecial) (hx : x ∈ I) {i : ℕ} (hk : k ≠ 0) (hi : i ≠ 0) :
    Λ.lambda k (Λ.gamma.lambda i x) - (-1) ^ (k + 1) * k ^ (i - 1) * Λ.gamma.lambda i x ∈
      Λ.gammaFiltration I (i + 1) := by
  have h := plethysm_mem_gammaFiltration (Λ := Λ) hx
    (lambda_gamma_lambda_sub_neg_one_pow_mul_pow_mul_mem_gammaWeightIdeal hk hi)
  rw [← hΛ.coe_symmetricFunctionHomEquiv_symm_apply] at h
  simpa only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, PreLambdaHom.map_lambda,
    PreLambdaHom.map_gamma_lambda, hΛ.symmetricFunctionHomEquiv_symm_apply_of_stableEsymm_one]
    using h

/-- If `ψᵏ` acts on `x ∈ Fᵐ` as `kᵐ` and `λᵏ` on `y ∈ Fⁿ` as `(-1)ᵏ⁺¹ kⁿ⁻¹`, to leading order, then
`λᵏ` acts on `x y ∈ Fᵐ⁺ⁿ` as `(-1)ᵏ⁺¹ kᵐ⁺ⁿ⁻¹`. -/
private theorem IsSpecial.lambda_mul_sub_mem (hΛ : Λ.IsSpecial) {m : ℕ} (hn : n ≠ 0) (hk : k ≠ 0)
    {y : R} (hx : ∀ j ≠ 0, Λ.lambda j x ∈ Λ.gammaFiltration I m)
    (hy : ∀ j ≠ 0, Λ.lambda j y ∈ Λ.gammaFiltration I n)
    (hψ : Λ.adams k x - k ^ m * x ∈ Λ.gammaFiltration I (m + 1))
    (hlambda : Λ.lambda k y - (-1) ^ (k + 1) * k ^ (n - 1) * y ∈ Λ.gammaFiltration I (n + 1)) :
    Λ.lambda k (x * y) - (-1) ^ (k + 1) * k ^ (m + n - 1) * (x * y) ∈
      Λ.gammaFiltration I (m + n + 1) := by
  have hdec : Λ.gammaFiltration I m * Λ.gammaFiltration I n ^ 2 ≤
      Λ.gammaFiltration I (m + n + 1) := by
    rw [sq]
    exact (Ideal.mul_mono_right (gammaFiltration_mul_le n n)).trans <|
      (gammaFiltration_mul_le m (n + n)).trans (gammaFiltration_antitone (by omega))
  have hx1 : x ∈ Λ.gammaFiltration I m := by simpa using hx 1 one_ne_zero
  have hy1 : y ∈ Λ.gammaFiltration I n := by simpa using hy 1 one_ne_zero
  have hlead := SetLike.GradedMonoid.mul_sub_mul_mem gammaFiltration_antitone
    (Ideal.mul_mem_left _ _ hx1) (Ideal.mul_mem_left _ _ hy1) hψ hlambda
  convert add_mem (hdec (hΛ.lambda_mul_sub_adams_mul_lambda_mem hx hy hk)) hlead using 1
  rw [Nat.add_sub_assoc (Nat.one_le_iff_ne_zero.2 hn), pow_add]
  ring

/-- The case of a generator of the γ-filtration of
`TauCeti.PreLambdaStructure.IsSpecial.lambda_sub_neg_one_pow_mul_pow_mul_mem_gammaFiltration`. -/
private theorem IsSpecial.lambda_list_prod_sub_mem (hΛ : Λ.IsSpecial) {l : List (ℕ × R)}
    (hl0 : l ≠ []) (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.2 ∈ I) (hk : k ≠ 0) :
    Λ.lambda k (l.map fun p => Λ.gamma.lambda p.1 p.2).prod -
        (-1) ^ (k + 1) * k ^ ((l.map Prod.fst).sum - 1) *
          (l.map fun p => Λ.gamma.lambda p.1 p.2).prod ∈
      Λ.gammaFiltration I ((l.map Prod.fst).sum + 1) := by
  induction l generalizing k with
  | nil => exact absurd rfl hl0
  | cons p l ih =>
    obtain ⟨hp, hpI⟩ := hl p List.mem_cons_self
    have hbase {j : ℕ} (hj : j ≠ 0) :=
      hΛ.lambda_gamma_lambda_sub_neg_one_pow_mul_pow_mul_mem_gammaFiltration hpI hj
        (Nat.one_le_iff_ne_zero.1 hp)
    rcases eq_or_ne l [] with rfl | hl1
    · simpa using hbase hk
    have hl' := fun q hq => hl q (List.mem_cons_of_mem p hq)
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil l hl1
    have hsum : (l.map Prod.fst).sum ≠ 0 := fun h => by
      have := List.sum_eq_zero_iff.1 h q.1 (List.mem_map_of_mem hq)
      have := (hl' q hq).1
      omega
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact hΛ.lambda_mul_sub_mem hsum hk
      (fun j hj => Ideal.mem_of_sub_mul_mem gammaFiltration_antitone
        (gamma_lambda_mem_gammaFiltration hpI _) (hbase hj))
      (fun j hj => Ideal.mem_of_sub_mul_mem gammaFiltration_antitone
        (list_prod_mem_gammaFiltration l hl' le_rfl) (ih hl1 hl' hj))
      (hΛ.adams_gamma_lambda_sub_pow_mul_mem_gammaFiltration hpI hk p.1) (ih hl1 hl' hk)

/-- **The steps of the γ-filtration are λ-ideals** in a special λ-ring, for every ideal. -/
theorem IsSpecial.isLambdaIdeal_gammaFiltration (hΛ : Λ.IsSpecial) (I : Ideal R) (n : ℕ) :
    Λ.IsLambdaIdeal (Λ.gammaFiltration I n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [gammaFiltration_zero]
    exact Λ.isLambdaIdeal_top
  rw [gammaFiltration_eq_span]
  refine hΛ.isLambdaIdeal_span ?_
  rintro _ ⟨l, hl, hnl, rfl⟩ k hk
  rw [← gammaFiltration_eq_span]
  have hl0 : l ≠ [] := by
    rintro rfl
    exact hn (by simpa using hnl)
  exact gammaFiltration_antitone hnl (Ideal.mem_of_sub_mul_mem gammaFiltration_antitone
    (list_prod_mem_gammaFiltration l hl le_rfl) (hΛ.lambda_list_prod_sub_mem hl0 hl hk))

/-- **The λ-operations on the γ-graded quotients.** Let `Λ` be a special λ-ring structure on `R`
and `I` an ideal such that `ψᵏ r ≡ r` modulo `F¹` for every `r`, for instance `k ≥ 1` and the kernel
of an augmentation onto a binomial λ-ring. Then `λᵏ x ≡ (-1)ᵏ⁺¹ kⁿ⁻¹ x` modulo `Fⁿ⁺¹` for `x ∈ Fⁿ`
and `n ≥ 1`. -/
theorem IsSpecial.lambda_sub_neg_one_pow_mul_pow_mul_mem_gammaFiltration (hΛ : Λ.IsSpecial)
    (hI : ∀ r, Λ.adams k r - r ∈ Λ.gammaFiltration I 1) (hn : n ≠ 0)
    (hx : x ∈ Λ.gammaFiltration I n) :
    Λ.lambda k x - (-1) ^ (k + 1) * k ^ (n - 1) * x ∈ Λ.gammaFiltration I (n + 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · -- `ψ⁰ = 0`, so `1` lies in `F¹`, and hence in every `Fⁿ`
    have h1 : (1 : R) ∈ Λ.gammaFiltration I 1 := by simpa using hI (-1)
    have h : (1 : R) ∈ Λ.gammaFiltration I (n + 1) := by
      simpa using SetLike.pow_mem_graded (n + 1) h1
    rw [(Ideal.eq_top_iff_one _).2 h]
    exact Submodule.mem_top
  have hF := hΛ.isLambdaIdeal_gammaFiltration I n
  -- the elements of `Fⁿ` satisfying the congruence form an ideal
  let J : Ideal R :=
    { carrier := {y | y ∈ Λ.gammaFiltration I n ∧
        Λ.lambda k y - (-1) ^ (k + 1) * k ^ (n - 1) * y ∈ Λ.gammaFiltration I (n + 1)}
      zero_mem' := by simp [Λ.lambda_apply_zero_of_ne_zero hk]
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by
        have hsq : Λ.gammaFiltration I n ^ 2 ≤ Λ.gammaFiltration I (n + 1) := by
          rw [sq]
          exact (gammaFiltration_mul_le n n).trans (gammaFiltration_antitone (by omega))
        convert add_mem (hsq (hF.lambda_add_sub_mem_sq ha.1 hb.1 hk)) (add_mem ha.2 hb.2) using 1
        ring⟩
      smul_mem' := fun r y hy => ⟨Ideal.mul_mem_left _ r hy.1, by
        simpa using hΛ.lambda_mul_sub_mem (m := 0) (x := r) hn hk (by simp)
          (fun j hj => hF.lambda_mem hj hy.1) (by simpa using hI r) hy.2⟩ }
  refine (gammaFiltration_le_iff (J := J).2 (fun l hl hnl => ?_) hx).2
  have hprod := list_prod_mem_gammaFiltration (Λ := Λ) l hl hnl
  refine ⟨hprod, ?_⟩
  rcases hnl.eq_or_lt with h | h
  · have hl0 : l ≠ [] := by
      rintro rfl
      exact hn (by simpa using h)
    rw [h]
    exact hΛ.lambda_list_prod_sub_mem hl0 hl hk
  · have hprod' := list_prod_mem_gammaFiltration (Λ := Λ) l hl h
    exact sub_mem ((hΛ.isLambdaIdeal_gammaFiltration I (n + 1)).lambda_mem hk hprod')
      (Ideal.mul_mem_left _ _ hprod')

/-- **The γ-operations on the γ-graded quotients.** Let `Λ` be a special λ-ring structure on `R` and
`I` an ideal such that `ψʲ r ≡ r` modulo `F¹` for every `r` and `j ≥ 1`, for instance the kernel of
an augmentation onto a binomial λ-ring. Then `γᵏ x ≡ (-1)ᵏ⁺¹ (k - 1)! S(n, k) x` modulo `Fⁿ⁺¹` for
`x ∈ Fⁿ` and `k, n ≥ 1`, where `S(n, k)` is the Stirling number of the second kind. -/
theorem
    IsSpecial.gamma_lambda_sub_neg_one_pow_mul_factorial_mul_stirlingSecond_mul_mem_gammaFiltration
    (hΛ : Λ.IsSpecial)
    (hI : ∀ j ≠ 0, ∀ r, Λ.adams j r - r ∈ Λ.gammaFiltration I 1) (hk : k ≠ 0) (hn : n ≠ 0)
    (hx : x ∈ Λ.gammaFiltration I n) :
    Λ.gamma.lambda k x - (-1) ^ (k + 1) * ((k - 1).factorial * n.stirlingSecond k) * x ∈
      Λ.gammaFiltration I (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  -- the alternating sum of the scalars of the `λʲ⁺¹` is a finite difference of `t ↦ tⁿ` at `1`
  have hsum := neg_one_pow_mul_fwdDiff_iter_eq_alternating_sum k (fun t : R => t ^ n) 1 1
  rw [fwdDiff_iter_pow_apply_one] at hsum
  have h := sum_mem fun j (_ : j ∈ range (k + 1)) => Ideal.mul_mem_left _ (k.choose j : R)
    (hΛ.lambda_sub_neg_one_pow_mul_pow_mul_mem_gammaFiltration
      (hI (j + 1) j.succ_ne_zero) hn hx)
  have hsign : (-1 : R) ^ (k + 1 + 1) = (-1) ^ k := by ring
  convert h using 1
  simp only [Nat.add_sub_cancel]
  rw [gamma_lambda_succ, hsign, hsum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  push_cast [nsmul_one]
  ring

/-- **The operation `γⁿ` on the `n`th γ-graded quotient**, under the hypotheses of
`IsSpecial.gamma_lambda_sub_neg_one_pow_mul_factorial_mul_stirlingSecond_mul_mem_gammaFiltration`:
`γⁿ x ≡ (-1)ⁿ⁺¹ (n - 1)! x` modulo `Fⁿ⁺¹` for `x ∈ Fⁿ` and `n ≥ 1`. -/
theorem IsSpecial.gamma_lambda_self_sub_neg_one_pow_mul_factorial_mul_mem_gammaFiltration
    (hΛ : Λ.IsSpecial)
    (hI : ∀ j ≠ 0, ∀ r, Λ.adams j r - r ∈ Λ.gammaFiltration I 1) (hn : n ≠ 0)
    (hx : x ∈ Λ.gammaFiltration I n) :
    Λ.gamma.lambda n x - (-1) ^ (n + 1) * (n - 1).factorial * x ∈ Λ.gammaFiltration I (n + 1) := by
  simpa [Nat.stirlingSecond_self] using
    hΛ.gamma_lambda_sub_neg_one_pow_mul_factorial_mul_stirlingSecond_mul_mem_gammaFiltration
      hI hn hn hx

end PreLambdaStructure

namespace PreLambdaHom

variable {R H : Type*} [CommRing R] [CommRing H] {Λ : PreLambdaStructure R}
  {Λ' : PreLambdaStructure H} {n : ℕ} {x : R}

/-- **The λ-operations on the γ-graded quotients of an augmentation.** Let `ε : R → H` be a morphism
from a special λ-ring, and suppose that `ψᵏ` is the identity of `H`, as it is for the binomial
structure and `k ≥ 1`. Then `λᵏ` acts on the `n`th graded quotient of the γ-filtration of `ker ε`,
for `n ≥ 1`, as multiplication by `(-1)ᵏ⁺¹ kⁿ⁻¹`. -/
theorem lambda_sub_neg_one_pow_mul_pow_mul_mem_gammaFiltration (ε : PreLambdaHom Λ Λ')
    (hΛ : Λ.IsSpecial) {k : ℕ} (hψ : ∀ h, Λ'.adams k h = h) (hn : n ≠ 0)
    (hx : x ∈ Λ.gammaFiltration (RingHom.ker (ε : R →+* H)) n) :
    Λ.lambda k x - (-1) ^ (k + 1) * k ^ (n - 1) * x ∈
      Λ.gammaFiltration (RingHom.ker (ε : R →+* H)) (n + 1) :=
  hΛ.lambda_sub_neg_one_pow_mul_pow_mul_mem_gammaFiltration
    (ε.adams_sub_mem_gammaFiltration_one hψ) hn hx

/-- **The operation `γⁿ` on the `n`th γ-graded quotient of an augmentation.** Let `ε : R → H` be a
morphism from a special λ-ring, and suppose that `ψʲ` is the identity of `H` for `j ≥ 1`, as it is
for the binomial structure. Then `γⁿ` acts on the `n`th graded quotient of the γ-filtration of
`ker ε`, for `n ≥ 1`, as multiplication by `(-1)ⁿ⁺¹ (n - 1)!`. -/
theorem gamma_lambda_self_sub_neg_one_pow_mul_factorial_mul_mem_gammaFiltration
    (ε : PreLambdaHom Λ Λ') (hΛ : Λ.IsSpecial) (hψ : ∀ j ≠ 0, ∀ h, Λ'.adams j h = h) (hn : n ≠ 0)
    (hx : x ∈ Λ.gammaFiltration (RingHom.ker (ε : R →+* H)) n) :
    Λ.gamma.lambda n x - (-1) ^ (n + 1) * (n - 1).factorial * x ∈
      Λ.gammaFiltration (RingHom.ker (ε : R →+* H)) (n + 1) :=
  hΛ.gamma_lambda_self_sub_neg_one_pow_mul_factorial_mul_mem_gammaFiltration
    (fun j hj => ε.adams_sub_mem_gammaFiltration_one (hψ j hj)) hn hx

end PreLambdaHom

end TauCeti
