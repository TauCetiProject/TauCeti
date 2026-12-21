/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.MvPolynomial.Symmetric.JackLaplaceBeltrami.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference
import TauCeti.RingTheory.MvPolynomial.Symmetric.JackLaplaceBeltrami.Alternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Macdonald's first difference operator degenerates to the Laplace–Beltrami operator

Let `R` be a commutative domain, `h ∈ R`, and let `q ≡ 1 + α h + β h²` and `t ≡ 1 + h + b h²` modulo
`h³`. On homogeneous symmetric polynomials `f` of degree `n` in `N` variables, Macdonald's first
difference operator `D_N^1 = D_N^1(q, t)` (`TauCeti.Macdonald.difference`) and Stanley's operator
`D(α)` (`TauCeti.Jack.laplaceBeltrami`) are related by

`D_N^1 f ≡ (N + ((N choose 2) + α n) h + ((N choose 3) + b (N choose 2) + β n) h²) f + α h² D(α) f`

modulo `h³`. So `D_N^1` is a scalar up to first order in `h`, and `α D(α)` is its second-order part,
up to a scalar. The main case is `q = exp (α h)`, `t = exp h` over the power series ring `R⟦h⟧`,
for `R` a `ℚ`-algebra, where `b = 1/2` and `β = α²/2`. It gives the limit `h → 0` of eigenvectors:
let `α ≠ 0` in `R`. If a homogeneous symmetric polynomial `P` with coefficients in `R⟦h⟧`, one of
them a unit, is an eigenvector of `D_N^1(exp (α h), exp h)`,
then its constant term in `h` is an eigenvector of `D(α)`. This is how the Jack polynomials arise
from the Macdonald polynomials.

The proof compares the two operators through their alternant forms, where the coefficient of
`a_{δ + d}` is `∑ⱼ tʲ q^{dⱼ}` for `D_N^1` and `α ∑ⱼ (dⱼ choose 2) + ∑ⱼ j dⱼ` for `D(α)`.

## Main results

* `TauCeti.Macdonald.C_pow_three_dvd_sub_of_algebraMap_eq_difference_one`: the expansion
  of `D_N^1 f` modulo `h³`.
* `TauCeti.Macdonald.exists_smul_laplaceBeltrami_map_eq_smul`: for `h ≠ 0`, a ring
  homomorphism `φ` with `φ h = 0` carries a homogeneous symmetric eigenvector of `D_N^1` with a
  unit coefficient to an eigenvector of `φ(α) D(φ(α))`.
* `TauCeti.Macdonald.C_X_pow_three_dvd_sub_of_algebraMap_eq_difference_one_exp`: the expansion for
  `q = exp (α h)` and `t = exp h`.
* `TauCeti.Macdonald.exists_laplaceBeltrami_map_constantCoeff_eq_smul`: the limit at `h = 0` of an
  eigenvector of `D_N^1(exp (α h), exp h)` is an eigenvector of `D(α)`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, Example 3, pp. 319–320: the limits of the difference operators at
  `q = t^α`, `t → 1`; §10, pp. 376–380: the Jack functions as limits of the functions `P_λ(q, t)`.
* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77
  (1989), 76–115, §3, for the operator `D(α)`.
-/

public section

open MvPolynomial Finset

namespace TauCeti.Macdonald

variable {R : Type*} [CommRing R] {n N : ℕ}

/-- The powers of `q ≡ 1 + x h + y h²` modulo `h³`. -/
private theorem pow_three_dvd_pow_sub {h q x y : R} (hq : h ^ 3 ∣ q - (1 + x * h + y * h ^ 2))
    (m : ℕ) :
    h ^ 3 ∣ q ^ m - (1 + m * x * h + (m * y + m.choose 2 * x ^ 2) * h ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := hq
    refine ⟨r * q + (1 + m * x * h + (m * y + m.choose 2 * x ^ 2) * h ^ 2) * s +
      (m * y + m.choose 2 * x ^ 2) * (x + y * h) + m * x * y, ?_⟩
    rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
    push_cast
    linear_combination q * hr + (1 + m * x * h + (m * y + m.choose 2 * x ^ 2) * h ^ 2) * hs

/-- The coefficient `∑ⱼ tʲ q^(dⱼ)` of the alternant form of `D_N^1`, modulo `h³`. -/
private theorem pow_three_dvd_sum_pow_mul_pow_sub {h q t α β b : R}
    (hq : h ^ 3 ∣ q - (1 + α * h + β * h ^ 2)) (ht : h ^ 3 ∣ t - (1 + h + b * h ^ 2))
    (d : Fin N → ℕ) :
    h ^ 3 ∣ ∑ j : Fin N, t ^ (j : ℕ) * q ^ d j -
      (N + (N.choose 2 + α * ∑ j, (d j : R)) * h +
        (N.choose 3 + b * N.choose 2 + β * ∑ j, (d j : R)) * h ^ 2 +
        α * h ^ 2 * (α * ∑ j, ((d j).choose 2 : R) + ∑ j : Fin N, (j * d j : R))) := by
  have hchoose (k M : ℕ) : ∑ j ∈ range M, j.choose k = M.choose (k + 1) := by
    cases M with
    | zero => simp
    | succ M =>
      rw [← Nat.sum_Icc_choose]
      refine (sum_subset (fun j hj ↦ by simp_all) fun j _ hj ↦ ?_).symm
      exact Nat.choose_eq_zero_of_lt (by simp_all)
  have hsum (k : ℕ) : ∑ j : Fin N, ((j : ℕ).choose k : R) = N.choose (k + 1) := by
    rw [Fin.sum_univ_eq_sum_range fun j ↦ (j.choose k : R), ← Nat.cast_sum, hchoose]
  have hterm (j : Fin N) : h ^ 3 ∣ t ^ (j : ℕ) * q ^ d j -
      (1 + (((j : ℕ).choose 1 : R) + α * d j) * h + (((j : ℕ).choose 2 : R) +
        b * (j : ℕ).choose 1 + β * d j) * h ^ 2 +
        α * h ^ 2 * (α * (d j).choose 2 + j * d j)) := by
    obtain ⟨r, hr⟩ := dvd_mul_sub_mul (pow_three_dvd_pow_sub (x := 1) (by rwa [one_mul]) j)
      (pow_three_dvd_pow_sub hq (d j))
    rw [Nat.choose_one_right]
    refine ⟨r + j * (d j * β + (d j).choose 2 * α ^ 2) + (j * b + (j : ℕ).choose 2) * (d j * α) +
      (j * b + (j : ℕ).choose 2) * (d j * β + (d j).choose 2 * α ^ 2) * h, ?_⟩
    linear_combination hr
  simpa only [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hsum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] using dvd_sum fun j (_ : j ∈ univ) ↦ hterm j

variable [IsDomain R]

/-- **Macdonald's first difference operator to second order**: let `q ≡ 1 + α h + β h²` and
`t ≡ 1 + h + b h²` modulo `h³`. For a homogeneous symmetric polynomial `f` of degree `n` in `N`
variables, the polynomial `F = D_N^1 f` is congruent modulo `h³` to
`(N + ((N choose 2) + α n) h + ((N choose 3) + b (N choose 2) + β n) h²) f + α h² D(α) f`, where
`D(α)` is the Laplace–Beltrami operator of the Jack polynomials. -/
theorem C_pow_three_dvd_sub_of_algebraMap_eq_difference_one {h q t α β b : R}
    (hq : h ^ 3 ∣ q - (1 + α * h + β * h ^ 2)) (ht : h ^ 3 ∣ t - (1 + h + b * h ^ 2))
    {f F : MvPolynomial (Fin N) R} (hf : f.IsSymmetric) (hn : f.IsHomogeneous n)
    (hF : algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R)) F =
      difference q t 1 f) :
    C h ^ 3 ∣ F - (C (N + (N.choose 2 + α * n) * h +
      (N.choose 3 + b * N.choose 2 + β * n) * h ^ 2) * f +
        C (α * h ^ 2) * Jack.laplaceBeltrami α f) := by
  set K : R := N + (N.choose 2 + α * n) * h + (N.choose 3 + b * N.choose 2 + β * n) * h ^ 2
  set a := TauCeti.alternant (Fin N) R fun j ↦ j
  -- The coefficient of `D(α)` at `x^d` in the alternant form.
  set E : (Fin N →₀ ℕ) → R := fun d ↦
    α * ∑ j, ((d j).choose 2 : R) + ∑ j : Fin N, (j * d j : R)
  have hfs : (∑ d ∈ f.support, monomial d (f.coeff d)).IsSymmetric := by rwa [← as_sum]
  -- The three alternant forms, expanding `f` in its monomials.
  have h₁ := sum_monomial_mul_alternant f.support (fun d ↦ d) f.coeff hfs fun j ↦ j
  have h₂ : a * Jack.laplaceBeltrami α (∑ d ∈ f.support, monomial d (f.coeff d)) =
      ∑ d ∈ f.support, (f.coeff d * E d) • TauCeti.alternant (Fin N) R fun j ↦ j + d j :=
    Jack.alternant_mul_laplaceBeltrami_sum_monomial α f.support (fun d ↦ d) f.coeff hfs
  have h₃ := algebraMap_alternant_mul_difference_sum_monomial q t 1 f.support (fun d ↦ d)
    f.coeff hfs
  rw [← as_sum] at h₁ h₂ h₃
  rw [← hF, ← map_mul] at h₃
  replace h₃ := IsFractionRing.injective _ _ h₃
  -- Compare after multiplying by the Vandermonde alternant `a`.
  refine (mul_dvd_mul_iff_left (alternant_ne_zero_of_injective (R := R)
    (Fin.val_injective (n := N)))).1 ?_
  have key : a * (F - (C K * f + C (α * h ^ 2) * Jack.laplaceBeltrami α f)) =
      ∑ d ∈ f.support, C (f.coeff d * (∑ j : Fin N, t ^ (j : ℕ) * q ^ d j -
        (K + α * h ^ 2 * E d))) * TauCeti.alternant (Fin N) R fun j ↦ j + d j := by
    calc
      _ = a * F - (C K * (f * a) + C (α * h ^ 2) * (a * Jack.laplaceBeltrami α f)) := by ring
      _ = _ := by
        rw [h₁, h₂, h₃, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun d _ ↦ ?_
        simp only [smul_eq_C_mul, Multiset.esymm_one, sum_map_val, C_mul, map_sub, C_add]
        ring
  rw [key]
  refine dvd_sum fun d hd ↦ ?_
  have hdeg : ∑ j, (d j : R) = n := by
    rw [← hn (mem_support_iff.1 hd)]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [mul_comm a, ← C_pow]
  refine mul_dvd_mul (map_dvd C (dvd_mul_of_dvd_right ?_ _)) (alternant_fin_val_dvd_alternant _)
  simpa only [hdeg] using pow_three_dvd_sum_pow_mul_pow_sub hq ht d

/-- **Eigenvectors of `D_N^1` degenerate to eigenvectors of `α D(α)`**: let `q ≡ 1 + α h + β h²` and
`t ≡ 1 + h + b h²` modulo `h³`, with `h ≠ 0`, and let `φ` be a ring homomorphism with `φ h = 0`. If
`P` is symmetric and homogeneous of degree `n`, has a coefficient that is a unit, and satisfies
`D_N^1 P = e P`, then
`e = N + ((N choose 2) + α n) h + ((N choose 3) + b (N choose 2) + β n + k) h²` for some `k`, and
the image of `P` under `φ` satisfies `φ(α) D(φ(α)) (φ P) = φ(k) (φ P)`. -/
theorem exists_smul_laplaceBeltrami_map_eq_smul {S : Type*} [CommRing S] (φ : R →+* S)
    {h q t α β b : R} (h0 : h ≠ 0) (hφ : φ h = 0)
    (hq : h ^ 3 ∣ q - (1 + α * h + β * h ^ 2)) (ht : h ^ 3 ∣ t - (1 + h + b * h ^ 2))
    {P : MvPolynomial (Fin N) R} (hP : P.IsSymmetric) (hn : P.IsHomogeneous n) {e : R}
    (he : algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R)) (e • P) =
      difference q t 1 P) {m : Fin N →₀ ℕ} (hm : IsUnit (P.coeff m)) :
    ∃ k : R, e = N + (N.choose 2 + α * n) * h +
        (N.choose 3 + b * N.choose 2 + β * n + k) * h ^ 2 ∧
      φ α • Jack.laplaceBeltrami (φ α) (map φ P) = φ k • map φ P := by
  have hdvd := C_pow_three_dvd_sub_of_algebraMap_eq_difference_one hq ht hP hn he
  set K : R := N + (N.choose 2 + α * n) * h + (N.choose 3 + b * N.choose 2 + β * n) * h ^ 2
    with hK
  -- The coefficient at the unit coefficient of `P` shows that `h²` divides `e - K`.
  obtain ⟨k, hk⟩ : h ^ 2 ∣ e - K := by
    obtain ⟨r, hr⟩ := (C_dvd_iff_dvd_coeff _ _).1 (C_pow (R := R) (σ := Fin N) h 3 ▸ hdvd) m
    refine hm.dvd_mul_right.1 ⟨h * r + α * (Jack.laplaceBeltrami α P).coeff m, ?_⟩
    simp only [smul_eq_C_mul, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
      sub_apply, add_apply, coeff_C_mul] at hr
    linear_combination hr
  refine ⟨k, by rw [hK] at hk; linear_combination hk, ?_⟩
  -- Cancel `h²` and apply `φ`, which kills the remaining multiple of `h`.
  obtain ⟨g, hg⟩ := hdvd
  have hg' : k • P - α • Jack.laplaceBeltrami α P = C h * g := by
    refine mul_left_cancel₀ (pow_ne_zero 2 (C_ne_zero.2 h0)) ?_
    have hk' := congrArg (C (σ := Fin N)) hk
    simp only [map_sub, C_mul, C_pow, smul_eq_C_mul] at hk' hg ⊢
    linear_combination hg - P * hk'
  have := congrArg (map φ) hg'
  rw [map_mul, map_C, hφ, C_0, zero_mul, map_sub, sub_eq_zero] at this
  simpa [smul_eq_C_mul, ← Jack.laplaceBeltrami_map] using this.symm

/-! ### The specialization `q = exp (α h)`, `t = exp h` -/

section Exp

variable [Algebra ℚ R]

omit [IsDomain R] in
/-- The second-order expansion `exp (α h) ≡ 1 + α h + (α² / 2) h²` modulo `h³`. -/
private theorem X_pow_three_dvd_rescale_exp_sub (α : R) :
    (PowerSeries.X : PowerSeries R) ^ 3 ∣ PowerSeries.rescale α (PowerSeries.exp R) -
      (1 + PowerSeries.C α * PowerSeries.X +
        PowerSeries.C (algebraMap ℚ R (1 / 2) * α ^ 2) * PowerSeries.X ^ 2) := by
  refine PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ ?_
  interval_cases m
  · simp
  all_goals simp [PowerSeries.coeff_exp, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
    mul_comm (α ^ 2), -map_mul]

omit [IsDomain R] in
/-- The second-order expansion `exp h ≡ 1 + h + (1 / 2) h²` modulo `h³`. -/
private theorem X_pow_three_dvd_exp_sub :
    (PowerSeries.X : PowerSeries R) ^ 3 ∣ PowerSeries.exp R -
      (1 + PowerSeries.X + PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X ^ 2) := by
  simpa using X_pow_three_dvd_rescale_exp_sub (1 : R)

/-- **The degeneration at `q = exp (α h)`, `t = exp h`**: over the power series ring `R⟦h⟧` of a
domain `R` that is a `ℚ`-algebra, and for a homogeneous symmetric polynomial `f` of degree `n` in
`N` variables, the polynomial `F = D_N^1 f` is congruent modulo `h³` to
`(N + ((N choose 2) + α n) h + ((N choose 3) + ((N choose 2) + α² n) / 2) h²) f + α h² D(α) f`. -/
theorem C_X_pow_three_dvd_sub_of_algebraMap_eq_difference_one_exp (α : R)
    {f F : MvPolynomial (Fin N) (PowerSeries R)} (hf : f.IsSymmetric) (hn : f.IsHomogeneous n)
    (hF : algebraMap (MvPolynomial (Fin N) (PowerSeries R)) (FractionRing _) F =
      difference (PowerSeries.rescale α (PowerSeries.exp R)) (PowerSeries.exp R) 1 f) :
    C PowerSeries.X ^ 3 ∣ F - (C ((N : PowerSeries R) +
      ((N.choose 2 : PowerSeries R) + PowerSeries.C α * (n : PowerSeries R)) * PowerSeries.X +
      PowerSeries.C (N.choose 3 + algebraMap ℚ R (1 / 2) * (N.choose 2 + α ^ 2 * n)) *
        PowerSeries.X ^ 2) * f +
        C (PowerSeries.C α * PowerSeries.X ^ 2) * Jack.laplaceBeltrami (PowerSeries.C α) f) := by
  have hC : (PowerSeries.C (N.choose 3 + algebraMap ℚ R (1 / 2) * (N.choose 2 + α ^ 2 * n)) :
      PowerSeries R) = N.choose 3 + PowerSeries.C (algebraMap ℚ R (1 / 2)) * N.choose 2 +
        PowerSeries.C (algebraMap ℚ R (1 / 2) * α ^ 2) * n := by
    simp only [map_add, map_mul, map_natCast, map_pow]
    ring
  rw [hC]
  exact C_pow_three_dvd_sub_of_algebraMap_eq_difference_one
    (X_pow_three_dvd_rescale_exp_sub α) X_pow_three_dvd_exp_sub hf hn hF

/-- **The limit of eigenvectors at `q = exp (α h)`, `t = exp h`, `h → 0`**: let `R` be a domain that
is a `ℚ`-algebra and `α ≠ 0` in `R`. If `P` is a homogeneous symmetric polynomial of degree `n` in
`N` variables with coefficients in `R⟦h⟧`, one of them a unit, and `D_N^1 P = e P`, then the
constant term of `P` in `h` is an eigenvector of `D(α)`, with the eigenvalue `c` determined by the
coefficient `(N choose 3) + ((N choose 2) + α² n) / 2 + α c` of `h²` in `e`. -/
theorem exists_laplaceBeltrami_map_constantCoeff_eq_smul {α : R} (hα : α ≠ 0)
    {P : MvPolynomial (Fin N) (PowerSeries R)} (hP : P.IsSymmetric) (hn : P.IsHomogeneous n)
    {e : PowerSeries R}
    (he : algebraMap (MvPolynomial (Fin N) (PowerSeries R)) (FractionRing _) (e • P) =
      difference (PowerSeries.rescale α (PowerSeries.exp R)) (PowerSeries.exp R) 1 P)
    {m : Fin N →₀ ℕ} (hm : IsUnit (P.coeff m)) :
    ∃ c : R, Jack.laplaceBeltrami α (map PowerSeries.constantCoeff P) =
        c • map PowerSeries.constantCoeff P ∧
      PowerSeries.coeff 2 e =
        N.choose 3 + algebraMap ℚ R (1 / 2) * (N.choose 2 + α ^ 2 * n) + α * c := by
  obtain ⟨k, hk, hD⟩ := exists_smul_laplaceBeltrami_map_eq_smul PowerSeries.constantCoeff
    PowerSeries.X_ne_zero PowerSeries.constantCoeff_X (X_pow_three_dvd_rescale_exp_sub α)
    X_pow_three_dvd_exp_sub hP hn he hm
  rw [PowerSeries.constantCoeff_C] at hD
  -- The coefficient at the unit coefficient of `P` shows that `α` divides the constant term of `k`.
  obtain ⟨c, hc⟩ : α ∣ PowerSeries.constantCoeff k := by
    have := congrArg (fun p ↦ p.coeff m) hD
    simp only [smul_eq_C_mul, coeff_C_mul, coeff_map] at this
    exact (hm.map PowerSeries.constantCoeff).dvd_mul_right.1 ⟨_, this.symm⟩
  refine ⟨c, smul_right_injective _ hα ?_, ?_⟩
  · simpa only [hc, mul_smul] using hD
  · have he' : e = PowerSeries.C (N : R) +
        PowerSeries.C (N.choose 2 + α * n : R) * PowerSeries.X ^ 1 +
        (PowerSeries.C (N.choose 3 + algebraMap ℚ R (1 / 2) * (N.choose 2 + α ^ 2 * n)) + k) *
          PowerSeries.X ^ 2 := by
      rw [hk]
      simp only [map_add, map_mul, map_natCast, map_pow]
      ring
    simp only [he', map_add (PowerSeries.coeff 2), PowerSeries.coeff_C,
      PowerSeries.coeff_mul_X_pow']
    simp [hc]

end Exp

end TauCeti.Macdonald
