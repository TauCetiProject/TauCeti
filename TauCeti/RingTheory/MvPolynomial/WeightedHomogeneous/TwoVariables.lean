/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.Algebra.Polynomial.Homogenize.Basic

/-!
# Weighted homogeneous polynomials in two variables

Give the variables `x = X 0` and `y = X 1` weights in `ℕ` for which `y` has positive weight and
`x ^ p` and `y ^ q` have the same weight, with `p` and `q` coprime. The monomials of a given weight
then lie on a line, so a weighted homogeneous polynomial is a monomial times a binary form in
`x ^ p` and `y ^ q`. Over an algebraically closed field, the zeros of such a polynomial with nonzero
coordinates therefore lie on the curves `x ^ p = r y ^ q` for which `x ^ p - r y ^ q` divides the
polynomial.

## Main results

* `MvPolynomial.IsWeightedHomogeneous.exists_eq_X_pow_mul_aeval_homogenize`: a weighted homogeneous
  polynomial is a monomial times a binary form in `x ^ p` and `y ^ q`.
* `MvPolynomial.IsWeightedHomogeneous.exists_pow_eq_and_dvd`: the factor `x ^ p - r y ^ q` attached
  to a zero with nonzero coordinates.
-/

public section

namespace MvPolynomial.IsWeightedHomogeneous

open Finsupp

/-- The monomials of a given weight in two variables lie on a line: if `p w₀ = q w₁` with `p` and
`q` coprime and `w₁` positive, the exponents `(a, b)` and `(i, j)` of the same weight with `i ≤ a`
differ by a multiple of `(p, -q)`. -/
private theorem exists_exponent {w₀ w₁ p q i j a b : ℕ} (hw : p * w₀ = q * w₁) (hpq : p.Coprime q)
    (hw₁ : 0 < w₁) (hi : i ≤ a) (h : a * w₀ + b * w₁ = i * w₀ + j * w₁) :
    ∃ s, a = i + p * s ∧ j = b + q * s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  have h' : m * w₀ + b * w₁ = j * w₁ := by linarith
  have hbj : b ≤ j := Nat.le_of_mul_le_mul_right (by omega) hw₁
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hbj
  have h'' : m * w₀ = n * w₁ := by linarith
  have h3 : m * q = p * n := by
    apply Nat.eq_of_mul_eq_mul_right hw₁
    calc m * q * w₁ = m * (q * w₁) := by ring
      _ = p * (m * w₀) := by rw [← hw]; ring
      _ = _ := by rw [h'']; ring
  obtain ⟨s, rfl⟩ : p ∣ m := hpq.dvd_of_dvd_mul_right ⟨n, h3⟩
  refine ⟨s, rfl, ?_⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp_all
  · congr 1
    exact (Nat.eq_of_mul_eq_mul_left hp (by linarith)).symm

/-- A nonzero weighted homogeneous polynomial in `x` and `y` is a monomial times a binary form in
`x ^ p` and `y ^ q`, when `x ^ p` and `y ^ q` have the same weight, `p` and `q` are coprime, and `y`
has positive weight. The binary form is the homogenization of degree `N` of a nonzero polynomial `f`
in one variable. -/
theorem exists_eq_X_pow_mul_aeval_homogenize {R : Type*} [CommSemiring R] {w : Fin 2 → ℕ} {n : ℕ}
    {F : MvPolynomial (Fin 2) R} (hF : F.IsWeightedHomogeneous w n) (hF0 : F ≠ 0) {p q : ℕ}
    (hw : p * w 0 = q * w 1) (hpq : p.Coprime q) (hw₁ : 0 < w 1) :
    ∃ (f : Polynomial R) (N a b : ℕ), f ≠ 0 ∧ f.natDegree ≤ N ∧
      F = X 0 ^ a * X 1 ^ b * aeval ![X 0 ^ p, X 1 ^ q] (f.homogenize N) := by
  classical
  obtain ⟨m, hm, hmin⟩ := F.support.exists_min_image (fun d ↦ d 0) (support_nonempty.2 hF0)
  have hexp (d) (hd : d ∈ F.support) : ∃ s, d 0 = m 0 + p * s ∧ m 1 = d 1 + q * s := by
    refine exists_exponent hw hpq hw₁ (hmin d hd) ?_
    have h1 := hF (mem_support_iff.1 hd)
    have h2 := hF (mem_support_iff.1 hm)
    rw [weight_eq_sum, Fin.sum_univ_two, smul_eq_mul, smul_eq_mul] at h1 h2
    rw [h1, h2]
  choose! s hs using hexp
  obtain ⟨M, hM, hmax⟩ := F.support.exists_max_image s (support_nonempty.2 hF0)
  -- The exponent of a monomial of `F` is determined by its value of `s`.
  have hinj (d) (hd : d ∈ F.support) (h : s d = s m) : d = m := by
    have h1 := hs d hd
    have h2 := hs m hm
    rw [h] at h1
    ext i
    fin_cases i
    exacts [h1.1.trans h2.1.symm, Nat.add_right_cancel (h1.2.symm.trans h2.2)]
  refine ⟨∑ d ∈ F.support, Polynomial.monomial (s d) (F.coeff d), s M, m 0, M 1, fun h0 ↦ ?_,
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦
      (Polynomial.natDegree_monomial_le _).trans (hmax d hd), ?_⟩
  · -- The coefficient at `s m` is that of the monomial `m` of `F`.
    have h1 := congr(($h0).coeff (s m))
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem m hm fun d hd hdm ↦
      Polynomial.coeff_monomial_of_ne _ fun h ↦ hdm (hinj d hd h.symm)] at h1
    exact mem_support_iff.1 hm (by simpa using h1)
  · conv_lhs => rw [F.as_sum]
    rw [Polynomial.homogenize_finsetSum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : d 1 = M 1 + q * (s M - s d) := by
      have h1 := (hs d hd).2.symm.trans (hs M hM).2
      rw [Nat.mul_sub]
      have := Nat.mul_le_mul_left q (hmax d hd)
      omega
    rw [Polynomial.homogenize_monomial (hmax d hd), aeval_monomial, monomial_eq,
      prod_fintype _ _ (by simp), prod_fintype _ _ (by simp), Fin.prod_univ_two, Fin.prod_univ_two,
      (hs d hd).1, hd1]
    simp [algebraMap_eq, pow_add, pow_mul]
    ring

/-- Let `F ≠ 0` be weighted homogeneous over an algebraically closed field `K`, for weights for
which `X 1` has positive weight and `X 0 ^ p` and `X 1 ^ q` have the same weight, with `p` and `q`
coprime. If `F` vanishes at a point `x` with nonzero coordinates in a domain over `K`, then
`x 0 ^ p = r * x 1 ^ q` for some nonzero `r ∈ K`, and `X 0 ^ p - r * X 1 ^ q` divides `F`. -/
theorem exists_pow_eq_and_dvd {K A : Type*} [Field K] [IsAlgClosed K] [CommRing A] [IsDomain A]
    [Algebra K A] {w : Fin 2 → ℕ} {n : ℕ} {F : MvPolynomial (Fin 2) K}
    (hF : F.IsWeightedHomogeneous w n) (hF0 : F ≠ 0) {p q : ℕ} (hw : p * w 0 = q * w 1)
    (hpq : p.Coprime q) (hw₁ : 0 < w 1) {x : Fin 2 → A} (hx : ∀ i, x i ≠ 0)
    (h : aeval x F = 0) :
    ∃ r : K, r ≠ 0 ∧ x 0 ^ p = algebraMap K A r * x 1 ^ q ∧ X 0 ^ p - C r * X 1 ^ q ∣ F := by
  obtain ⟨f, N, a, b, hf, hN, rfl⟩ := hF.exists_eq_X_pow_mul_aeval_homogenize hF0 hw hpq hw₁
  -- In the fraction field `L` of `A`, the quotient `x 0 ^ p / x 1 ^ q` is a root of `f`.
  let L := FractionRing A
  let y : Fin 2 → L := algebraMap A L ∘ x
  have hy (i) : y i ≠ 0 := by simpa [y] using hx i
  have hu : Polynomial.aeval (y 0 ^ p / y 1 ^ q) f = 0 := by
    have h1 : aeval y (X 0 ^ a * X 1 ^ b * aeval ![X 0 ^ p, X 1 ^ q] (f.homogenize N) :
        MvPolynomial (Fin 2) K) = 0 := by
      rw [aeval_algebraMap_apply, h, map_zero]
    have hy' : (fun i ↦ aeval y ((![X 0 ^ p, X 1 ^ q] : Fin 2 → MvPolynomial (Fin 2) K) i)) =
        ![y 0 ^ p, y 1 ^ q] := by
      ext i
      fin_cases i <;> simp
    have h2 : aeval ![y 0 ^ p, y 1 ^ q] (f.homogenize N) = 0 := by
      rw [map_mul, ← AlgHom.comp_apply, comp_aeval, hy'] at h1
      exact (mul_eq_zero.1 h1).resolve_left (by simp [hy])
    rw [Polynomial.aeval_homogenize hN _ (pow_ne_zero _ (hy 1))] at h2
    exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ (pow_ne_zero _ (hy 1)))
  have hint : IsIntegral K (y 0 ^ p / y 1 ^ q) := IsAlgebraic.isIntegral ⟨f, hf, hu⟩
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one K _
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hint))
  have hxr : x 0 ^ p = algebraMap K A r * x 1 ^ q := by
    apply IsFractionRing.injective A L
    rw [map_mul, map_pow, map_pow, ← IsScalarTower.algebraMap_apply]
    simpa [y] using (div_eq_iff (pow_ne_zero _ (hy 1))).1 hr.symm
  refine ⟨r, ?_, hxr, Dvd.dvd.mul_left ?_ _⟩
  · rintro rfl
    exact pow_ne_zero p (hx 0) (by simpa using hxr)
  -- As `r` is a root of `f`, the linear form `X - r Y` divides the homogenization of `f`.
  have hroot : (f.map (C (σ := Fin 2))).IsRoot (C r) := by
    rw [← hr, Polynomial.aeval_algebraMap_apply] at hu
    have hf0 : f.IsRoot r := by simpa using hu
    exact hf0.map C
  have hdvd := Polynomial.sub_mul_dvd_eval_homogenize hroot (Polynomial.natDegree_map_le.trans hN)
    ![X 0 ^ p, X 1 ^ q]
  rwa [Polynomial.homogenize_map, eval_map, ← algebraMap_eq, ← aeval_def] at hdvd

end MvPolynomial.IsWeightedHomogeneous
