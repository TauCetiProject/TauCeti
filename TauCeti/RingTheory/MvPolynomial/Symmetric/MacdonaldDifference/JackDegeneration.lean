/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.MvPolynomial.Symmetric.JackLaplaceBeltrami.Triangular
public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Triangular
import TauCeti.Algebra.Ring.TruncatedBinomial
import TauCeti.LinearAlgebra.Span.Triangular
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.BaseChange
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Eigenpolynomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.JackLaplaceBeltrami.Alternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.PowerSeries.Exp.Trunc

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
then its constant term in `h` is an eigenvector of `D(α)`. This is the operator-level step in
obtaining the Jack polynomials as limits of the Macdonald polynomials `P_λ(q, t)`.

The proof compares the two operators through their alternant forms, where the coefficient of
`a_{δ + d}` is `∑ⱼ tʲ q^{dⱼ}` for `D_N^1` and `α ∑ⱼ (dⱼ choose 2) + ∑ⱼ j dⱼ` for `D(α)`.

For a field `F` of characteristic zero, the monic dominance-triangular eigenvectors of
`D_N^1(exp (α h), exp h)` are regular at `h = 0`. Let `K` be a domain containing `F⟦h⟧`, such as the
Laurent series `F⸨h⸩`. If `P = m_λ + ∑_{μ ◁ λ} c_μ m_μ` over `K`, with `λ` of at most `N` parts, is
an eigenvector of `D_N^1(exp (α h), exp h)`, then every `c_μ` with `μ` of at most `N` parts lies in
`F⟦h⟧`, and at `h = 0` the polynomial `P` becomes a monic dominance-triangular eigenvector of
`D(α)`. A Macdonald polynomial `P_λ(q, t)` at these parameters, that is, a polynomial of this shape
which is an eigenvector of all the `D_N^r`, is a case of this. The result needs `α ≠ 0` and that the
diagonal coefficient of `D(α)` at `m_λ` differs from those at the `m_μ` for `μ ◁ λ` with at most `N`
parts. By `Nat.Partition.StrictlyDominates.exists_jackContentSum_eq_add`, that holds when
`a α + b ≠ 0` for all positive integers `a` and `b`, for instance for `α` transcendental over `ℚ` or
`α > 0`. Identifying the limit with the Jack polynomial `P_λ^(α)` in `N` variables needs in addition
the uniqueness of such eigenvectors of `D(α)`, which is not proved in this file.

The proof solves the coefficient equations of `P` by induction along the dominance order. Modulo
`h³`, the coefficients of `D_N^1` on the `m_μ` are a common scalar on the diagonal plus `α h²` times
those of `D(α)`, so after cancelling `h²` the diagonal gaps are units of `F⟦h⟧`.

## Main results

* `TauCeti.Macdonald.C_pow_three_dvd_sub_of_algebraMap_eq_difference_one`: the expansion
  of `D_N^1 f` modulo `h³`.
* `TauCeti.Macdonald.exists_smul_laplaceBeltrami_map_eq_smul`: for `h ≠ 0`, if a homogeneous
  symmetric polynomial `P` with a unit coefficient satisfies `D_N^1 P = e P`, then its image under a
  ring homomorphism `φ` with `φ h = 0` satisfies the eigenvector equation
  `φ(α) D(φ(α)) (φ P) = c (φ P)` for some `c`. If the target of `φ` is nontrivial, then `φ P ≠ 0`,
  so `φ P` is an eigenvector.
* `TauCeti.Macdonald.C_X_pow_three_dvd_sub_of_algebraMap_eq_difference_one_exp`: the expansion for
  `q = exp (α h)` and `t = exp h`.
* `TauCeti.Macdonald.exists_laplaceBeltrami_map_constantCoeff_eq_smul`: the limit at `h = 0` of an
  eigenvector of `D_N^1(exp (α h), exp h)` is an eigenvector of `D(α)`.
* `TauCeti.Macdonald.exists_map_eq_and_laplaceBeltrami_constantCoeff_eq_smul`: the coefficients,
  at the `m_μ` with `μ` of at most `N` parts, of a monic dominance-triangular eigenvector of
  `D_N^1(exp (α h), exp h)` lie in `F⟦h⟧`, and its limit at `h = 0` is a monic dominance-triangular
  eigenvector of `D(α)`.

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

variable {R : Type*} [CommRing R] [IsDomain R] {n N : ℕ}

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
  have hE : K + α * h ^ 2 * E d = N + (1 * N.choose 2 + α * n) * h +
      (b * N.choose 2 + 1 ^ 2 * N.choose 3 + β * n + α ^ 2 * ∑ j, ((d j).choose 2 : R) +
        1 * α * ∑ j : Fin N, (j * d j : R)) * h ^ 2 := by ring
  rw [hE, ← hdeg]
  exact pow_three_dvd_sum_pow_val_mul_pow_sub (by rwa [one_mul]) hq d

/-- **The eigenvector equation of `D_N^1` degenerates to that of `α D(α)`**: let
`q ≡ 1 + α h + β h²` and `t ≡ 1 + h + b h²` modulo `h³`, with `h ≠ 0`, and let `φ` be a ring
homomorphism with `φ h = 0`. If `P` is symmetric and homogeneous of degree `n`, has a coefficient
that is a unit, and satisfies `D_N^1 P = e P`, then
`e = N + ((N choose 2) + α n) h + ((N choose 3) + b (N choose 2) + β n + k) h²` for some `k`, and
the image of `P` under `φ` satisfies `φ(α) D(φ(α)) (φ P) = φ(k) (φ P)`. If the target ring of `φ` is
nontrivial, then the unit coefficient of `P` has a nonzero image, so `φ P` is an eigenvector of
`φ(α) D(φ(α))`. -/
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
    rw [smul_eq_C_mul, ← lcoeff_apply, map_sub, map_add] at hr
    simp only [lcoeff_apply, coeff_C_mul] at hr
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

/-! ### Regularity of the eigenvectors at `h = 0` -/

section Regularity

open YoungDiagram

variable {F : Type*} [Field F] [CharZero F]

/-- The coefficients of `D_N^1 m_ν` at `q = exp (α h)`, `t = exp h` in the monomial symmetric
polynomials are, to second order in `h`, the scalar of
`C_X_pow_three_dvd_sub_of_algebraMap_eq_difference_one_exp` on the diagonal plus `α h²` times the
coefficients of `D(α) m_ν`. -/
private theorem exists_eq_ite_add_X_sq_mul (α : F) {ν ρ : n.Partition} (hρ : ρ.parts.card ≤ N)
    {a : n.Partition → PowerSeries F}
    (ha : algebraMap (MvPolynomial (Fin N) (PowerSeries F)) (FractionRing _)
        (∑ μ, a μ • msymm (Fin N) (PowerSeries F) μ) =
      difference (PowerSeries.rescale α (PowerSeries.exp F)) (PowerSeries.exp F) 1
        (msymm (Fin N) (PowerSeries F) ν))
    {γ : n.Partition → F}
    (hγ : ∑ μ, γ μ • msymm (Fin N) F μ = Jack.laplaceBeltrami α (msymm (Fin N) F ν)) :
    ∃ b : PowerSeries F, a ρ = (if ρ = ν then (N : PowerSeries F) +
        ((N.choose 2 : PowerSeries F) + PowerSeries.C α * (n : PowerSeries F)) * PowerSeries.X +
        PowerSeries.C (N.choose 3 + algebraMap ℚ F (1 / 2) * (N.choose 2 + α ^ 2 * n)) *
          PowerSeries.X ^ 2 else 0) + PowerSeries.X ^ 2 * b ∧
      PowerSeries.constantCoeff b = α * γ ρ := by
  classical
  have hdeg := degree_rowLenWeight_ofPartition ρ hρ
  have hw := weightPartition_rowLenWeight ρ hρ hdeg
  have hD : Jack.laplaceBeltrami (PowerSeries.C α) (msymm (Fin N) (PowerSeries F) ν) =
      ∑ μ, PowerSeries.C (γ μ) • msymm (Fin N) (PowerSeries F) μ := by
    rw [← map_msymm ν PowerSeries.C, Jack.laplaceBeltrami_map, ← hγ, map_sum]
    simp [smul_eq_C_mul]
  have h3 := C_X_pow_three_dvd_sub_of_algebraMap_eq_difference_one_exp α
    (msymm_isSymmetric _ _ ν) (isHomogeneous_msymm _ ν) ha
  rw [hD] at h3
  obtain ⟨r, hr⟩ := (C_dvd_iff_dvd_coeff _ _).1
    (C_pow (R := PowerSeries F) (σ := Fin N) PowerSeries.X 3 ▸ h3) (rowLenWeight N (ofPartition ρ))
  rw [← lcoeff_apply, map_sub, map_add] at hr
  simp only [lcoeff_apply, coeff_C_mul, coeff_sum_smul_msymm _ _ hdeg, hw,
    coeff_msymm _ _ hdeg] at hr
  refine ⟨PowerSeries.C α * PowerSeries.C (γ ρ) + PowerSeries.X * r, ?_, by simp⟩
  split_ifs at hr ⊢ <;> linear_combination hr

omit [CharZero F] in
/-- The coefficient equations of a monic dominance-triangular eigenvector `∑_μ c_μ m_μ` of
`D_N^1(q, t)`, with `h²` cancelled: suppose `q` and `t` lie in `F⟦h⟧`, and that the coefficients
`a_{μν}` of `D_N^1 m_μ` are `s` on the diagonal and `0` off it, up to `h² b_{μν}`. Then
`b_{λλ} c_ρ = ∑_μ c_μ b_{μρ}`. -/
private theorem mul_eq_sum_mul_of_eq_ite_add_X_sq_mul {K : Type*} [CommRing K] [IsDomain K]
    {ι : PowerSeries F →+* K} (hι : Function.Injective ι) {q t s : PowerSeries F}
    {lam ρ : n.Partition} (hlam : lam.parts.card ≤ N) (hρ : ρ.parts.card ≤ N)
    {a b : n.Partition → n.Partition → PowerSeries F}
    (hdiag : a lam lam = ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
      q ^ (ofPartition lam).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm 1)
    (haD : ∀ ν, algebraMap (MvPolynomial (Fin N) (PowerSeries F)) (FractionRing _)
      (∑ μ, a ν μ • msymm (Fin N) (PowerSeries F) μ) =
        difference q t 1 (msymm (Fin N) (PowerSeries F) ν))
    (hab : ∀ μ ν, ν.parts.card ≤ N → a μ ν = (if ν = μ then s else 0) + PowerSeries.X ^ 2 * b μ ν)
    {c : n.Partition → K} (hc : ∀ μ, c μ ≠ 0 → lam.Dominates μ) (hcl : c lam = 1) {e : K}
    (he : algebraMap (MvPolynomial (Fin N) K) (FractionRing (MvPolynomial (Fin N) K))
        (e • ∑ μ, c μ • msymm (Fin N) K μ) =
      difference (ι q) (ι t) 1 (∑ μ, c μ • msymm (Fin N) K μ)) :
    ι (b lam lam) * c ρ = ∑ μ, c μ * ι (b μ ρ) := by
  have h := mul_eq_sum_mul_of_algebraMap_eq_difference (a := fun μ ρ ↦ ι (a μ ρ)) (fun ν ↦ by
    simpa only [map_sum, smul_eq_C_mul, map_mul, map_C, map_msymm] using
      algebraMap_map_eq_difference_map ι (haD ν)) he hρ
  -- The eigenvalue is the diagonal coefficient at `λ`.
  have hel : e = ι (a lam lam) := by
    refine (eq_esymm_of_difference_sum_smul_msymm_eq_mul hlam hcl hc (e := e) (by
      rw [← he, smul_eq_C_mul, map_mul, ← algebraMap_eq,
        ← IsScalarTower.algebraMap_apply])).trans ?_
    simp [hdiag, Multiset.esymm_one, -Fin.univ_val_map]
  simp only [hel, hab _ _ hlam, hab _ ρ hρ, map_add, map_mul, map_pow, apply_ite ι, map_zero,
    mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at h
  have hs : ∑ μ, c μ * (ι PowerSeries.X ^ 2 * ι (b μ ρ)) =
      ι PowerSeries.X ^ 2 * ∑ μ, c μ * ι (b μ ρ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs] at h
  have h2 : ι PowerSeries.X ^ 2 * (ι (b lam lam) * c ρ - ∑ μ, c μ * ι (b μ ρ)) = 0 := by
    linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left
    (pow_ne_zero 2 ((map_ne_zero_iff ι hι).2 PowerSeries.X_ne_zero)))

/-- The solutions of a dominance-triangular system `b_{λλ} c_ρ = ∑_μ c_μ b_{μρ}` with `c_λ = 1`
whose diagonal gaps `b_{λλ} - b_{ρρ}` are units lift along `ι`: this is
`Submodule.mem_of_smul_eq_sum_smul` for the image of `ι`. -/
private theorem exists_map_eq_of_mul_eq_sum_mul {A K : Type*} [CommRing A] [CommRing K]
    (ι : A →+* K) {lam : n.Partition} {b : n.Partition → n.Partition → A} {c : n.Partition → K}
    (hcl : c lam = 1) (hrec : ∀ ρ, c ρ ≠ 0 → ι (b lam lam) * c ρ = ∑ μ, c μ * ι (b μ ρ))
    (hu : ∀ ρ, c ρ ≠ 0 → ρ ≠ lam → IsUnit (b lam lam - b ρ ρ))
    (hb : ∀ μ ρ, c ρ ≠ 0 → μ ≠ ρ → b μ ρ ≠ 0 → μ.StrictlyDominates ρ) :
    ∃ c' : n.Partition → A, ∀ μ, ι (c' μ) = c μ := by
  let := ι.toAlgebra
  have hS (ρ : n.Partition) (h : c ρ ∉ LinearMap.range (Algebra.linearMap A K)) :
      c ρ ≠ 0 ∧ ρ ≠ lam :=
    ⟨fun h0 ↦ h (h0 ▸ zero_mem _), fun hl ↦ h ⟨1, by simp [hl, hcl]⟩⟩
  exact Classical.axiomOfChoice <| Submodule.mem_of_smul_eq_sum_smul
    (r := Nat.Partition.StrictlyDominates) (a := fun ρ μ ↦ b μ ρ)
    (fun ρ h ↦ by
      simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm] using hrec ρ (hS ρ h).1)
    (fun ρ h ↦ hu ρ (hS ρ h).1 (hS ρ h).2) fun ρ μ h ↦ hb μ ρ (hS ρ h).1

omit [CharZero F] in
/-- At `h = 0`, the cancelled coefficient equations `b_{λλ} c_ρ = ∑_μ c_μ b_{μρ}`, where
`b_{μρ} ≡ α γ_{μρ}` and `D(α) m_μ = ∑_ρ γ_{μρ} m_ρ`, say that `∑_μ c_μ(0) m_μ` is an eigenvector of
`D(α)` with eigenvalue `γ_{λλ}`. -/
private theorem laplaceBeltrami_sum_constantCoeff_smul_msymm {α : F} (hα : α ≠ 0)
    {lam : n.Partition} {γ : n.Partition → n.Partition → F}
    (hγD : ∀ ν, ∑ μ, γ ν μ • msymm (Fin N) F μ = Jack.laplaceBeltrami α (msymm (Fin N) F ν))
    {b : n.Partition → n.Partition → PowerSeries F}
    (hb0 : ∀ ν ρ, ρ.parts.card ≤ N → PowerSeries.constantCoeff (b ν ρ) = α * γ ν ρ)
    (hlam : lam.parts.card ≤ N) {c : n.Partition → PowerSeries F}
    (hrec : ∀ ρ, ρ.parts.card ≤ N → b lam lam * c ρ = ∑ μ, c μ * b μ ρ) :
    Jack.laplaceBeltrami α (∑ μ, PowerSeries.constantCoeff (c μ) • msymm (Fin N) F μ) =
      γ lam lam • ∑ μ, PowerSeries.constantCoeff (c μ) • msymm (Fin N) F μ := by
  rw [map_sum]
  simp only [map_smul, ← hγD, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [← Finset.sum_smul]
  by_cases hρ : ρ.parts.card ≤ N
  · have h := congrArg PowerSeries.constantCoeff (hrec ρ hρ)
    simp only [map_mul, map_sum, hb0 _ _ hlam, fun μ ↦ hb0 μ ρ hρ] at h
    congr 1
    refine mul_left_cancel₀ hα ?_
    rw [Finset.mul_sum]
    convert h.symm using 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · ring
  · have hρ' : Fintype.card (Fin N) < ρ.parts.card := by simpa using not_le.1 hρ
    simp [msymm_eq_zero_of_card_lt _ ρ hρ']

/-- **Monic dominance-triangular eigenvectors of `D_N^1(exp (α h), exp h)` are regular at `h = 0`,
and their limits are eigenvectors of `D(α)`**: let `F` be a field of characteristic zero, `α ≠ 0`
in `F`, and `K` a domain containing the power series ring `F⟦h⟧` through an injective `ι` (for
instance the Laurent series `F⸨h⸩`). Let `λ` be a partition of `n` with at most `N` parts, such that
the diagonal coefficient `α n(λ') - n(λ) + (N - 1) n` of `D(α)` at `m_λ` differs from that at every
`m_μ` with `μ` strictly dominated by `λ` and with at most `N` parts. If
`P = m_λ + ∑_{μ ◁ λ} c_μ m_μ` in `N` variables over `K` is an eigenvector of `D_N^1` at
`q = exp (α h)`, `t = exp h`, then

* each coefficient `c_μ`, for `μ` with at most `N` parts, is a power series `c'_μ` in `h`, with
  `c'_μ = 0` unless `λ` dominates `μ` and `c'_λ = 1`;
* the polynomial `m_λ + ∑_{μ ◁ λ} c'_μ(0) m_μ` over `F` obtained at `h = 0` is an eigenvector of
  `D(α)`, with eigenvalue `α n(λ') - n(λ) + (N - 1) n`.

Identifying the limit with the Jack polynomial `P_λ^(α)` in `N` variables needs in addition the
uniqueness of the monic dominance-triangular eigenvectors of `D(α)`, which is not proved here. -/
theorem exists_map_eq_and_laplaceBeltrami_constantCoeff_eq_smul {K : Type*} [CommRing K]
    [IsDomain K] (ι : PowerSeries F →+* K) (hι : Function.Injective ι) {α : F} (hα : α ≠ 0)
    {lam : n.Partition} (hlam : lam.parts.card ≤ N)
    (hsep : ∀ μ : n.Partition, lam.StrictlyDominates μ → μ.parts.card ≤ N →
      (ofPartition μ).jackContentSum α ≠ (ofPartition lam).jackContentSum α)
    {c : n.Partition → K} (hc : ∀ μ, c μ ≠ 0 → lam.Dominates μ) (hc1 : c lam = 1) {e : K}
    (he : algebraMap (MvPolynomial (Fin N) K) (FractionRing (MvPolynomial (Fin N) K))
        (e • ∑ μ, c μ • msymm (Fin N) K μ) =
      difference (ι (PowerSeries.rescale α (PowerSeries.exp F))) (ι (PowerSeries.exp F)) 1
        (∑ μ, c μ • msymm (Fin N) K μ)) :
    ∃ c' : n.Partition → PowerSeries F, (∀ μ, c' μ ≠ 0 → lam.Dominates μ) ∧ c' lam = 1 ∧
      (∀ μ, μ.parts.card ≤ N → ι (c' μ) = c μ) ∧
      Jack.laplaceBeltrami α (∑ μ, PowerSeries.constantCoeff (c' μ) • msymm (Fin N) F μ) =
        ((ofPartition lam).jackContentSum α + (N - 1) * n) •
          ∑ μ, PowerSeries.constantCoeff (c' μ) • msymm (Fin N) F μ := by
  classical
  -- The expansions of `D_N^1 m_ν` over `F⟦h⟧` and of `D(α) m_ν` over `F`, and their comparison.
  choose a ha hadiag haD using fun ν : n.Partition ↦
    exists_algebraMap_sum_smul_msymm_eq_difference_msymm (N := N)
      (PowerSeries.rescale α (PowerSeries.exp F)) (PowerSeries.exp F) 1 ν
  choose γ _ hγdiag hγD using fun ν : n.Partition ↦
    Jack.exists_sum_smul_msymm_eq_laplaceBeltrami_msymm (N := N) α ν
  choose! b hab hb0 using fun (ν ρ : n.Partition) (hρ : ρ.parts.card ≤ N) ↦
    exists_eq_ite_add_X_sq_mul α hρ (haD ν) (hγD ν)
  -- Discard the coefficients of the `m_μ` that vanish in `N` variables.
  set c₀ : n.Partition → K := fun μ ↦ if μ.parts.card ≤ N then c μ else 0
  have hcl : c₀ lam = 1 := by simp [c₀, hlam, hc1]
  have hc₀ (μ : n.Partition) (h : c₀ μ ≠ 0) : μ.parts.card ≤ N ∧ lam.Dominates μ := by
    by_cases hμ : μ.parts.card ≤ N
    · exact ⟨hμ, hc μ (by simpa [c₀, hμ] using h)⟩
    · simp [c₀, hμ] at h
  have hP : ∑ μ, c μ • msymm (Fin N) K μ = ∑ μ, c₀ μ • msymm (Fin N) K μ := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    by_cases hμ : μ.parts.card ≤ N
    · simp [c₀, hμ]
    · simp [msymm_eq_zero_of_card_lt (σ := Fin N) K μ (by simpa using hμ)]
  rw [hP] at he
  -- The coefficient equations of `P` over `K`, with `h²` cancelled.
  have hrec (ρ : n.Partition) (hρ : ρ.parts.card ≤ N) :
      ι (b lam lam) * c₀ ρ = ∑ μ, c₀ μ * ι (b μ ρ) :=
    mul_eq_sum_mul_of_eq_ite_add_X_sq_mul hι hlam hρ (hadiag lam) haD hab
      (fun μ h ↦ (hc₀ μ h).2) hcl he
  -- The diagonal gaps are units, being `α` times a difference of diagonal coefficients of `D(α)`
  -- at `h = 0`, so the coefficients lie in `F⟦h⟧`.
  have hu (ρ : n.Partition) (h0 : c₀ ρ ≠ 0) (hρl : ρ ≠ lam) : IsUnit (b lam lam - b ρ ρ) := by
    obtain ⟨hρ, hlρ⟩ := hc₀ ρ h0
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, hb0 _ _ hlam, hb0 _ _ hρ, hγdiag, hγdiag,
      isUnit_iff_ne_zero, ← mul_sub, add_sub_add_right_eq_sub]
    exact mul_ne_zero hα (sub_ne_zero.2
      (hsep ρ (Nat.Partition.strictlyDominates_iff.2 ⟨hlρ, Ne.symm hρl⟩) hρ).symm)
  obtain ⟨c', hc'⟩ := exists_map_eq_of_mul_eq_sum_mul ι hcl (fun ρ h0 ↦ hrec ρ (hc₀ ρ h0).1) hu
    fun μ ρ h0 hμρ hb ↦ Nat.Partition.strictlyDominates_iff.2 ⟨ha μ ρ (by
      simp only [hab μ ρ (hc₀ ρ h0).1, Ne.symm hμρ, ↓reduceIte, zero_add]
      exact mul_ne_zero (pow_ne_zero 2 PowerSeries.X_ne_zero) hb), hμρ⟩
  refine ⟨c', fun μ hμ ↦ (hc₀ μ (hc' μ ▸ (map_ne_zero_iff ι hι).2 hμ)).2,
    hι (by rw [hc', hcl, map_one]), fun μ hμ ↦ by simp [hc', c₀, hμ], ?_⟩
  rw [← hγdiag lam]
  exact laplaceBeltrami_sum_constantCoeff_smul_msymm hα hγD hb0 hlam fun ρ hρ ↦
    hι (by simpa [hc'] using hrec ρ hρ)

end Regularity

end TauCeti.Macdonald
