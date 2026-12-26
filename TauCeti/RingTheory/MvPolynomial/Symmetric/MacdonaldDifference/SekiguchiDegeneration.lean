/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Triangular
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Sekiguchi
import TauCeti.Algebra.Ring.TruncatedBinomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Macdonald's difference operators degenerate to Sekiguchi's differential operators

Let `R` be a commutative domain and `h α u : R`. Let `q`, `t` and `v` be elements of `R` with
`q ≡ 1 + α h`, `t ≡ 1 + h` and `v ≡ 1 + u h` modulo `h²`. Macdonald's difference operators
`D_N^r = D_N^r(q, t)` (`TauCeti.Macdonald.difference`) and Sekiguchi's differential operator `S(u)`
with parameter `α` (`TauCeti.Jack.sekiguchi`) are related, on the homogeneous symmetric polynomials
`p` over `R` in `N` variables, by

`∑_{r ≤ N} (-v)^r D_N^r p ≡ (-h)^N S(u) p`  modulo `h^(N + 1)`.

Hence the left-hand side is `(-h)^N g` for a homogeneous symmetric polynomial `g` that agrees with
`S(u) p` modulo `h`. So a property that is linear in the operator and holds for every `D_N^r`, such
as self-adjointness, passes to `S(u)` at `h = 0`. The main case is `q = exp (α h)`, `t = exp h` and
`v = exp (u h)` over the power series ring in `h` with coefficients in a domain that is a
`ℚ`-algebra, where `h = 0` means taking the constant term.

The proof compares the alternant forms of the operators. The coefficient of the alternant
`a_{δ + d}`, with `δ = (0, 1, …, N - 1)`, is the elementary symmetric polynomial `e_r` of the
`tʲ q^{dⱼ}` for `D_N^r`, so it is `∏ⱼ (1 - v tʲ q^{dⱼ})` for the combination above. The factor of
index `j` is `-h (u + j + α dⱼ)` modulo `h²`, and the coefficient for `S(u)` is
`∏ⱼ (u + j + α dⱼ)`.

## Main results

* `TauCeti.Macdonald.C_pow_succ_dvd_sum_smul_differenceEnd_sub`: the congruence between the
  combination of the `D_N^r` and `S(u)`.
* `TauCeti.Macdonald.exists_sum_smul_differenceEnd_eq_and_map_eq_sekiguchi_map`: the image of the
  quotient `g` under a ring homomorphism that maps `h` to `0` is the value of Sekiguchi's operator.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, Example 3, pp. 319–320.

The organisation of the proof follows
`TauCeti.Macdonald.C_pow_three_dvd_sub_of_algebraMap_eq_difference_one`, the comparison of `D_N^1`
with the Laplace–Beltrami operator through alternant forms.
-/

public section

open Finset MvPolynomial

namespace TauCeti.Macdonald

variable {R : Type*} [CommRing R] {n N : ℕ}

/-- The coefficient of an alternant in `∑_{r ≤ N} (-v)^r D_N^r`, as a product. -/
private theorem sum_pow_mul_esymm (q t v : R) (d : Fin N → ℕ) :
    ∑ r ∈ range (N + 1), (-v) ^ r *
        ((univ : Finset (Fin N)).val.map fun j : Fin N ↦ t ^ (j : ℕ) * q ^ d j).esymm r =
      ∏ j : Fin N, (1 - v * (t ^ (j : ℕ) * q ^ d j)) := by
  have h := prod_one_add_mul_eq_sum_esymm (fun j : Fin N ↦ t ^ (j : ℕ) * q ^ d j) (-v)
  simp only [neg_mul, ← sub_eq_add_neg, Fintype.card_fin] at h
  rw [h]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [mul_comm, ← aeval_esymm_eq_multiset_esymm (Fin N) R, aeval_eq_eval]

variable {h q t v α u : R}

/-- The coefficients of an alternant in `∑_{r ≤ N} (-v)^r D_N^r` and in `(-h)^N S(u)` agree modulo
`h^(N + 1)`. -/
private theorem pow_succ_dvd_prod_sub (hq : h ^ 2 ∣ q - (1 + α * h)) (ht : h ^ 2 ∣ t - (1 + h))
    (hv : h ^ 2 ∣ v - (1 + u * h)) (d : Fin N → ℕ) :
    h ^ (N + 1) ∣ ∏ j : Fin N, (1 - v * (t ^ (j : ℕ) * q ^ d j)) -
      (-h) ^ N * ∏ j : Fin N, (u + (j : ℕ) + α * d j) := by
  have hfactor (j : Fin N) :
      ∃ k, 1 - v * (t ^ (j : ℕ) * q ^ d j) = -h * (u + (j : ℕ) + α * d j - h * k) := by
    obtain ⟨r, hr⟩ := dvd_mul_sub_mul hv (dvd_mul_sub_mul
      (sq_dvd_pow_sub (h := h) (x := 1) (by rwa [one_mul]) (j : ℕ)) (sq_dvd_pow_sub hq (d j)))
    -- The remaining multiples of `h²` are the products of the terms of total degree `2` and `3`.
    exact ⟨-(r + u * j + (u + j) * (d j * α) + h * (u * j * (d j * α))), by
      linear_combination -hr⟩
  choose k hk using hfactor
  have hprod : h ∣ ∏ j : Fin N, (u + (j : ℕ) + α * d j - h * k j) -
      ∏ j : Fin N, (u + (j : ℕ) + α * d j) := by
    rw [← Ideal.mem_span_singleton, ← SModEq.sub_mem]
    exact SModEq.prod fun j _ ↦ SModEq.sub_mem.2 (Ideal.mem_span_singleton.2 ⟨-k j, by ring⟩)
  simp only [hk, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← mul_sub]
  rw [pow_succ]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_neg.2 dvd_rfl) N) hprod

variable [IsDomain R]

/-- **Macdonald's operators degenerate to Sekiguchi's.** Let `q`, `t` and `v` be congruent to
`1 + α h`, `1 + h` and `1 + u h` modulo `h²` in a domain `R`. On a symmetric polynomial `p` in
`x_0, …, x_{N-1}`, homogeneous of degree `n`, the combination `∑_{r ≤ N} (-v)^r D_N^r p` of the
values of Macdonald's operators `D_N^r(q, t)` is congruent modulo `h^(N + 1)` to `(-h)^N S(u) p`,
where `S(u)` is Sekiguchi's operator with parameter `α`. -/
theorem C_pow_succ_dvd_sum_smul_differenceEnd_sub (hq : h ^ 2 ∣ q - (1 + α * h))
    (ht : h ^ 2 ∣ t - (1 + h)) (hv : h ^ 2 ∣ v - (1 + u * h))
    (p : symmetricHomogeneousSubmodule (Fin N) R n) :
    C h ^ (N + 1) ∣ ((∑ r ∈ range (N + 1), (-v) ^ r • differenceEnd N q t r n p :
      symmetricHomogeneousSubmodule (Fin N) R n) : MvPolynomial (Fin N) R) -
        C ((-h) ^ N) * Jack.sekiguchi α u (p : MvPolynomial (Fin N) R) := by
  obtain ⟨f, hf⟩ := p
  have hfs : (∑ d ∈ f.support, monomial d (f.coeff d)).IsSymmetric := by
    rw [← as_sum]
    exact (mem_symmetricHomogeneousSubmodule.1 hf).1
  -- The alternant forms of the operators, expanding `f` in its monomials.
  have hS := Jack.alternant_mul_sekiguchi_sum_monomial α u f.support (fun d ↦ d) f.coeff hfs
  have hD (r : ℕ) := algebraMap_alternant_mul_difference_sum_monomial
    q t r f.support (fun d ↦ d) f.coeff hfs
  simp only [← as_sum] at hS hD
  replace hD (r : ℕ) := IsFractionRing.injective _ _ <|
    (map_mul (algebraMap _ (FractionRing (MvPolynomial (Fin N) R))) _ _).trans <|
      (congrArg _ (algebraMap_differenceEnd_apply _ _ r n ⟨f, hf⟩)).trans (hD r)
  -- Compare after multiplying by the Vandermonde alternant.
  have key : alternant (Fin N) R (fun j ↦ j) *
      (((∑ r ∈ range (N + 1), (-v) ^ r • differenceEnd N q t r n ⟨f, hf⟩ :
        symmetricHomogeneousSubmodule (Fin N) R n) : MvPolynomial (Fin N) R) -
          C ((-h) ^ N) * Jack.sekiguchi α u f) =
      ∑ d ∈ f.support, (f.coeff d * (∏ j : Fin N, (1 - v * (t ^ (j : ℕ) * q ^ d j)) -
        (-h) ^ N * ∏ j : Fin N, (u + (j : ℕ) + α * d j))) •
          alternant (Fin N) R fun j ↦ j + d j := by
    simp only [Submodule.coe_sum, Submodule.coe_smul, mul_sub, ← smul_eq_C_mul, mul_smul_comm, hS,
      mul_sum, hD, smul_sum, smul_smul, sub_smul, sum_sub_distrib, ← sum_pow_mul_esymm, sum_smul]
    rw [sum_comm]
    simp only [mul_left_comm]
  rw [← C_pow]
  exact C_dvd_of_alternant_mul_eq_sum_smul key fun d _ ↦
    dvd_mul_of_dvd_right (pow_succ_dvd_prod_sub hq ht hv d) _

/-- **Sekiguchi's operators as limits of Macdonald's.** Let `q`, `t` and `v` be congruent to
`1 + α h`, `1 + h` and `1 + u h` modulo `h²` in a domain `R`, and let `φ` be a ring homomorphism
with `φ h = 0`. For a symmetric polynomial `p` in `x_0, …, x_{N-1}`, homogeneous of degree `n`, the
combination `∑_{r ≤ N} (-v)^r D_N^r p` of the values of Macdonald's operators `D_N^r(q, t)` is
`(-h)^N g` for a symmetric polynomial `g`, homogeneous of degree `n`, whose image under `φ` is the
value of Sekiguchi's operator `S(φ u)` with parameter `φ α` on the image of `p`. -/
theorem exists_sum_smul_differenceEnd_eq_and_map_eq_sekiguchi_map {S : Type*} [CommRing S]
    (φ : R →+* S) (hφ : φ h = 0) (hq : h ^ 2 ∣ q - (1 + α * h)) (ht : h ^ 2 ∣ t - (1 + h))
    (hv : h ^ 2 ∣ v - (1 + u * h)) (p : symmetricHomogeneousSubmodule (Fin N) R n) :
    ∃ g : symmetricHomogeneousSubmodule (Fin N) R n,
      ∑ r ∈ range (N + 1), (-v) ^ r • differenceEnd N q t r n p = (-h) ^ N • g ∧
      map φ (g : MvPolynomial (Fin N) R) =
        Jack.sekiguchi (φ α) (φ u) (map φ (p : MvPolynomial (Fin N) R)) := by
  have hdvd := C_pow_succ_dvd_sum_smul_differenceEnd_sub hq ht hv p
  obtain rfl | h0 := eq_or_ne h 0
  · refine ⟨⟨_, Jack.sekiguchi_mem_symmetricHomogeneousSubmodule α u
      (mem_symmetricHomogeneousSubmodule.1 p.property).2⟩,
      Subtype.ext ?_, RingHom.map_sekiguchi φ α u _⟩
    rw [C_0, zero_pow N.succ_ne_zero, zero_dvd_iff, sub_eq_zero] at hdvd
    rw [hdvd, Submodule.coe_smul, smul_eq_C_mul]
  · obtain ⟨k, hk⟩ := hdvd
    have hsum : ((∑ r ∈ range (N + 1), (-v) ^ r • differenceEnd N q t r n p :
        symmetricHomogeneousSubmodule (Fin N) R n) : MvPolynomial (Fin N) R) =
          (-h) ^ N • (Jack.sekiguchi α u p + C h * ((-1) ^ N * k)) := by
      have hsign : ((-1 : MvPolynomial (Fin N) R) ^ N) * (-1) ^ N = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      rw [smul_eq_C_mul, C_pow, C_neg, neg_pow]
      rw [C_pow, C_neg, neg_pow] at hk
      linear_combination hk - C h ^ (N + 1) * k * hsign
    refine ⟨⟨_, (IsRegular.of_ne_zero (pow_ne_zero N (neg_ne_zero.2 h0))
      ).left.smul_mem_symmetricHomogeneousSubmodule_iff.1 (hsum ▸ Subtype.prop _)⟩,
      Subtype.ext hsum, ?_⟩
    simp [hφ]

end TauCeti.Macdonald
