/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Triangular
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Sekiguchi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Macdonald's difference operators degenerate to Sekiguchi's differential operators

Let `R` be a commutative domain and `α u : R`. Let `q`, `t` and `v` be power series in `R⟦h⟧` with
`q ≡ 1 + α h`, `t ≡ 1 + h` and `v ≡ 1 + u h` modulo `h²`. Macdonald's difference operators
`D_N^r = D_N^r(q, t)` (`TauCeti.Macdonald.difference`) and Sekiguchi's differential operator `S(u)`
with parameter `α` (`TauCeti.Jack.sekiguchi`) are related, on the homogeneous symmetric polynomials
`p` over `R⟦h⟧` in `N` variables, by

`∑_{r ≤ N} (-v)^r D_N^r p ≡ (-h)^N S(u) p`  modulo `h^(N + 1)`.

More precisely, the left-hand side is `(-h)^N g` for a homogeneous symmetric polynomial `g`, and
the constant term of `g` in `h` is `S(u)` applied to the constant term of `p`. So a property that is
linear in the operator and holds for every `D_N^r`, such as self-adjointness, passes to `S(u)`. The
main case is `q = exp (α h)`, `t = exp h` and `v = exp (u h)`, for `R` a `ℚ`-algebra.

The proof compares the alternant forms of the operators. The coefficient of the alternant
`a_{δ + d}`, with `δ = (0, 1, …, N - 1)`, is the elementary symmetric polynomial `e_r` of the
`tʲ q^{dⱼ}` for `D_N^r`, so it is `∏ⱼ (1 - v tʲ q^{dⱼ})` for the combination above. The factor of
index `j` is `-h` times a power series with constant term `u + j + α dⱼ`, and the coefficient for
`S(u)` is `∏ⱼ (u + j + α dⱼ)`.

## Main results

* `TauCeti.Macdonald.exists_sum_smul_differenceEnd_eq_and_map_constantCoeff_eq_sekiguchi`: the
  relation between the `D_N^r` and `S(u)`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, Example 3, pp. 319–320.

The organisation of the proof follows
`TauCeti.Macdonald.C_pow_three_dvd_sub_of_algebraMap_eq_difference_one`, the comparison of `D_N^1`
with the Laplace–Beltrami operator through alternant forms.
-/

public section

open Finset
open MvPolynomial hiding constantCoeff
open PowerSeries (constantCoeff)

namespace TauCeti.Macdonald

variable {R : Type*} [CommRing R] {n N : ℕ}

/-- The coefficient of an alternant in `∑_{r ≤ N} (-v)^r D_N^r`, as a product. -/
private theorem sum_pow_mul_esymm {A : Type*} [CommRing A] (q t v : A) (d : Fin N → ℕ) :
    ∑ r ∈ range (N + 1), (-v) ^ r *
        ((univ : Finset (Fin N)).val.map fun j : Fin N ↦ t ^ (j : ℕ) * q ^ d j).esymm r =
      ∏ j : Fin N, (1 - v * (t ^ (j : ℕ) * q ^ d j)) := by
  have h := prod_one_add_mul_eq_sum_esymm (fun j : Fin N ↦ t ^ (j : ℕ) * q ^ d j) (-v)
  simp only [neg_mul, ← sub_eq_add_neg, Fintype.card_fin] at h
  rw [h]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [mul_comm, ← aeval_esymm_eq_multiset_esymm (Fin N) A, aeval_eq_eval]

variable [IsDomain R] {q t v : PowerSeries R} {α u : R}

/-- The combination `∑_{r ≤ N} (-v)^r D_N^r p` is divisible by `h^N`, and the constant term in `h`
of the quotient is known through its product with the Vandermonde alternant. -/
private theorem exists_sum_smul_differenceEnd_eq_and_alternant_mul_eq
    (hq₀ : constantCoeff q = 1) (hq : PowerSeries.coeff 1 q = α)
    (ht₀ : constantCoeff t = 1) (ht : PowerSeries.coeff 1 t = 1)
    (hv₀ : constantCoeff v = 1) (hv : PowerSeries.coeff 1 v = u)
    (p : symmetricHomogeneousSubmodule (Fin N) (PowerSeries R) n) :
    ∃ g : symmetricHomogeneousSubmodule (Fin N) (PowerSeries R) n,
      ∑ r ∈ range (N + 1), (-v) ^ r • differenceEnd N q t r n p =
        (-PowerSeries.X : PowerSeries R) ^ N • g ∧
      alternant (Fin N) R (fun j ↦ j) *
          map constantCoeff (g : MvPolynomial (Fin N) (PowerSeries R)) =
        ∑ d ∈ p.val.support,
          (constantCoeff (p.val.coeff d) * ∏ j : Fin N, (u + (j : ℕ) + α * d j)) •
            alternant (Fin N) R fun j ↦ j + d j := by
  obtain ⟨f, hf⟩ := p
  have hfs : (∑ d ∈ f.support, monomial d (f.coeff d)).IsSymmetric := by
    rw [← as_sum]
    exact (mem_symmetricHomogeneousSubmodule.1 hf).1
  -- The quotients of the alternants by the Vandermonde alternant `a_δ`.
  choose b hb using fun d : Fin N →₀ ℕ ↦
    alternant_fin_val_dvd_alternant (R := PowerSeries R) fun j : Fin N ↦ j + d j
  have hb₀ (d : Fin N →₀ ℕ) := congrArg (map (constantCoeff (R := R))) (hb d)
  simp only [map_mul, map_alternant] at hb₀
  -- The quotients of the factors `1 - v tʲ q^{dⱼ}` by `-h`.
  let U (d : Fin N →₀ ℕ) (j : Fin N) : PowerSeries R :=
    PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) (v * (t ^ (j : ℕ) * q ^ d j))
  have hU (d : Fin N →₀ ℕ) (j : Fin N) :
      1 - v * (t ^ (j : ℕ) * q ^ d j) = -PowerSeries.X * U d j := by
    have h := (v * (t ^ (j : ℕ) * q ^ d j)).eq_X_mul_shift_add_const
    simp only [map_mul, map_pow, hq₀, ht₀, hv₀, one_pow, mul_one, map_one] at h
    linear_combination -h
  have hU₀ (d : Fin N →₀ ℕ) (j : Fin N) : constantCoeff (U d j) = u + (j : ℕ) + α * d j := by
    simp only [U, PowerSeries.constantCoeff_mk, zero_add, PowerSeries.coeff_one_mul,
      PowerSeries.coeff_one_pow, map_mul, map_pow, hq₀, hq, ht₀, ht, hv₀, hv, one_pow, mul_one]
    ring
  let g : MvPolynomial (Fin N) (PowerSeries R) :=
    ∑ d ∈ f.support, (f.coeff d * ∏ j : Fin N, U d j) • b d
  have hsum : ∑ r ∈ range (N + 1), (-v) ^ r • (differenceEnd N q t r n ⟨f, hf⟩ :
      MvPolynomial (Fin N) (PowerSeries R)) = (-PowerSeries.X : PowerSeries R) ^ N • g := by
    refine mul_left_cancel₀ (alternant_ne_zero_of_injective (R := PowerSeries R)
      (Fin.val_injective (n := N))) ?_
    have hr (r : ℕ) := algebraMap_alternant_mul_difference_sum_monomial
      q t r f.support (fun d ↦ d) f.coeff hfs
    simp only [← as_sum] at hr
    replace hr (r : ℕ) := IsFractionRing.injective _ _ <|
      (map_mul (algebraMap _ (FractionRing (MvPolynomial (Fin N) (PowerSeries R)))) _ _).trans <|
        (congrArg _ (algebraMap_differenceEnd_apply _ _ r n ⟨f, hf⟩)).trans (hr r)
    simp only [mul_sum, mul_smul_comm, hr, smul_sum, g, ← hb, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun d _ ↦ ?_
    simp only [← sum_smul, mul_left_comm _ (f.coeff d), ← mul_sum, sum_pow_mul_esymm, hU,
      prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hg : g ∈ symmetricHomogeneousSubmodule (Fin N) (PowerSeries R) n := by
    rw [← (IsRegular.of_ne_zero (pow_ne_zero N (neg_ne_zero.2 (PowerSeries.X_ne_zero
      (R := R))))).left.smul_mem_symmetricHomogeneousSubmodule_iff, ← hsum]
    exact sum_mem fun r _ ↦ Submodule.smul_mem _ _ (Subtype.prop _)
  refine ⟨⟨g, hg⟩, Subtype.ext (by simpa using hsum), ?_⟩
  simp only [hb₀, g, map_sum, mul_sum, smul_eq_C_mul, map_mul, map_C, map_prod, hU₀,
    mul_left_comm (alternant (Fin N) R _)]

/-- **Macdonald's operators degenerate to Sekiguchi's.** Let `p` be a symmetric polynomial in
`x_0, …, x_{N-1}`, homogeneous of degree `n`, over the power series ring `R⟦h⟧` of a domain `R`. Let
`q`, `t` and `v` be power series congruent to `1 + α h`, `1 + h` and `1 + u h` modulo `h²`. Then the
combination `∑_{r ≤ N} (-v)^r D_N^r p` of the values of Macdonald's operators `D_N^r(q, t)` is
`(-h)^N g` for a symmetric polynomial `g`, homogeneous of degree `n`, whose constant term in `h` is
the value of Sekiguchi's operator `S(u)` with parameter `α` on the constant term of `p`. -/
theorem exists_sum_smul_differenceEnd_eq_and_map_constantCoeff_eq_sekiguchi
    (hq₀ : constantCoeff q = 1) (hq : PowerSeries.coeff 1 q = α)
    (ht₀ : constantCoeff t = 1) (ht : PowerSeries.coeff 1 t = 1)
    (hv₀ : constantCoeff v = 1) (hv : PowerSeries.coeff 1 v = u)
    (p : symmetricHomogeneousSubmodule (Fin N) (PowerSeries R) n) :
    ∃ g : symmetricHomogeneousSubmodule (Fin N) (PowerSeries R) n,
      ∑ r ∈ range (N + 1), (-v) ^ r • differenceEnd N q t r n p =
        (-PowerSeries.X : PowerSeries R) ^ N • g ∧
      map constantCoeff (g : MvPolynomial (Fin N) (PowerSeries R)) =
        Jack.sekiguchi α u
          (map constantCoeff (p : MvPolynomial (Fin N) (PowerSeries R))) := by
  obtain ⟨g, hsum, hg⟩ :=
    exists_sum_smul_differenceEnd_eq_and_alternant_mul_eq hq₀ hq ht₀ ht hv₀ hv p
  refine ⟨g, hsum, ?_⟩
  obtain ⟨f, hf⟩ := p
  refine mul_left_cancel₀ (alternant_ne_zero_of_injective (R := R)
    (Fin.val_injective (n := N))) ?_
  have hf₀ : map constantCoeff f =
      ∑ d ∈ f.support, monomial d (constantCoeff (f.coeff d)) := by
    conv_lhs => rw [as_sum f]
    simp only [map_sum, map_monomial]
  rw [hg, hf₀, Jack.alternant_mul_sekiguchi_sum_monomial α u f.support (fun d ↦ d) _
    (hf₀ ▸ (mem_symmetricHomogeneousSubmodule.1 hf).1.map constantCoeff)]

end TauCeti.Macdonald
