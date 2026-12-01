/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Counting coprime pairs of polynomials over a finite field

Over a finite field `𝔽_q`, let `c(j, m)` be the number of pairs `(e, s)` with `e` monic of degree
`j`, `s` of degree less than `m`, and `e` coprime to `s`. For `1 ≤ j ≤ m` this is
`c(j, m) = q ^ (j + m) - q ^ (j + m - 1)`: a proportion `1 - 1/q` of all such pairs is coprime, the
function-field analogue of the probability `6/π²` that two integers are coprime. In degree `j = 0`
the only monic polynomial is `1`, coprime to everything, so `c(0, m) = q ^ m`.

The count is classical (M. Rosen, *Number Theory in Function Fields*, Chapter 1). As for the count
of squarefree polynomials in `TauCeti.RingTheory.Polynomial.Monic.Squarefree`, the argument avoids
generating functions. Every pair `(e, s)` is uniquely `(g * e', g * s')` with `g` their monic gcd,
of some degree `k ≤ j`, and `(e', s')` coprime. Sorting the `q ^ (j + m)` pairs by `k` gives
`q ^ (j + m) = ∑_{k ≤ j} q ^ k * c(j - k, m - k)`, and subtracting `q` times the same identity for
`(j - 1, m - 1)` isolates `c(j, m)`.

These counts compute local densities of integer polynomials: the number of lifts modulo `p ^ 2` of
a monic polynomial over `𝔽_p` that are `p`-maximal is a number of polynomials coprime to a fixed
monic one (`TauCeti.pMaximalProportion_eq_one_sub_one_div_sq`).

## Main definitions

* `TauCeti.Polynomial.monicCoprimePairs K j m`: the pairs `(e, s)` with `e` monic of degree `j`,
  `s` of degree `< m` and `IsCoprime e s`.

## Main results

* `TauCeti.Polynomial.ncard_monicCoprimePairs_zero`: `c(0, m) = q ^ m`.
* `TauCeti.Polynomial.sum_pow_mul_ncard_monicCoprimePairs`: for `j ≤ m`,
  `∑_{k ≤ j} q ^ k * c(j - k, m - k) = q ^ (j + m)`.
* `TauCeti.Polynomial.ncard_monicCoprimePairs`: for `1 ≤ j ≤ m`,
  `c(j, m) = q ^ (j + m) - q ^ (j + m - 1)`.
-/

public section

open Polynomial

namespace TauCeti.Polynomial

variable (K : Type*) [Field K]

/-- The pairs `(e, s)` of polynomials over `K` with `e` monic of degree `j`, `s` of degree less
than `m`, and `e` coprime to `s`. Over a finite field they are counted by
`TauCeti.Polynomial.ncard_monicCoprimePairs`. -/
def monicCoprimePairs (j m : ℕ) : Set (K[X] × K[X]) :=
  {x | (x.1.Monic ∧ x.1.natDegree = j) ∧ x.2 ∈ degreeLT K m ∧ IsCoprime x.1 x.2}

variable {K} in
@[simp]
theorem mem_monicCoprimePairs {j m : ℕ} {x : K[X] × K[X]} :
    x ∈ monicCoprimePairs K j m ↔
      (x.1.Monic ∧ x.1.natDegree = j) ∧ x.2 ∈ degreeLT K m ∧ IsCoprime x.1 x.2 :=
  Iff.rfl

/-- In degree `0` the only monic polynomial is `1`, which is coprime to every polynomial. -/
theorem monicCoprimePairs_zero (m : ℕ) :
    monicCoprimePairs K 0 m = {1} ×ˢ (degreeLT K m : Set K[X]) := by
  ext ⟨e, s⟩
  simp only [mem_monicCoprimePairs, Set.mem_prod, Set.mem_singleton_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨⟨he, hdeg⟩, hs, -⟩
    exact ⟨eq_one_of_monic_natDegree_zero he hdeg, hs⟩
  · rintro ⟨rfl, hs⟩
    exact ⟨⟨monic_one, natDegree_one⟩, hs, isCoprime_one_left⟩

/-- **The coprime pairs of degree `0`.** There are `#K ^ m` pairs `(1, s)` with `s` of degree
`< m`. -/
theorem ncard_monicCoprimePairs_zero (m : ℕ) :
    (monicCoprimePairs K 0 m).ncard = Nat.card K ^ m := by
  rw [monicCoprimePairs_zero, Set.ncard_prod, Set.ncard_singleton, one_mul, ← Nat.card_coe_set_eq,
    SetLike.coe_sort_coe, natCard_degreeLT]

variable {K}

/-- A common multiple of `g'` by a coprime pair: if `g * e = g' * e'` and `g * s = g' * s'` with
`e'` and `s'` coprime, then `g` divides `g'`. -/
private theorem dvd_of_mul_eq_mul_of_isCoprime {g g' e s e' s' : K[X]} (hes : IsCoprime e' s')
    (he : g * e = g' * e') (hs : g * s = g' * s') : g ∣ g' := by
  obtain ⟨a, b, hab⟩ := hes
  exact ⟨a * e + b * s, by linear_combination (-g') * hab - a * he - b * hs⟩

variable (K) in
/-- Sorting the pairs `(e, s)` with `e` monic of degree `j` and `s` of degree `< m` by the degree
`k` of their monic gcd `g`: such a pair is `(g * e', g * s')` for a unique coprime pair
`(e', s')`. -/
private noncomputable def gcdMulEquiv {j m : ℕ} (hjm : j ≤ m) :
    (Σ k : Fin (j + 1), {g : K[X] // g.Monic ∧ g.natDegree = k} ×
      monicCoprimePairs K (j - k) (m - k)) ≃
      {x : K[X] × K[X] // (x.1.Monic ∧ x.1.natDegree = j) ∧ x.2 ∈ degreeLT K m} :=
  Equiv.ofBijective
    (fun ⟨⟨k, hk⟩, ⟨g, hg, hgk⟩, ⟨⟨e, s⟩, ⟨he, hej⟩, hs, _⟩⟩ =>
      ⟨(g * e, g * s), ⟨hg.mul he, by rw [hg.natDegree_mul he, hgk, hej]; omega⟩,
        mul_mem_degreeLT_of_natDegree_le hgk.le (by omega) hs⟩)
    (by
      constructor
      · rintro ⟨⟨k, hk⟩, ⟨g, hg, hgk⟩, ⟨⟨e, s⟩, ⟨he, hej⟩, hs, hes⟩⟩
          ⟨⟨k', hk'⟩, ⟨g', hg', hgk'⟩, ⟨⟨e', s'⟩, ⟨he', hej'⟩, hs', hes'⟩⟩ h
        simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨h₁, h₂⟩ := h
        obtain rfl : g = g' := eq_of_monic_of_associated hg hg' <| associated_of_dvd_dvd
          (dvd_of_mul_eq_mul_of_isCoprime hes' h₁ h₂)
          (dvd_of_mul_eq_mul_of_isCoprime hes h₁.symm h₂.symm)
        obtain rfl := mul_left_cancel₀ hg.ne_zero h₁
        obtain rfl := mul_left_cancel₀ hg.ne_zero h₂
        obtain rfl : k = k' := hgk.symm.trans hgk'
        rfl
      · rintro ⟨⟨e, s⟩, ⟨he, hej⟩, hs⟩
        classical
        obtain ⟨g, hg⟩ : ∃ g, g = gcd e s := ⟨_, rfl⟩
        have hg0 : g ≠ 0 := hg ▸ gcd_ne_zero_of_left he.ne_zero
        have hgm : g.Monic := by
          have := monic_normalize hg0
          rwa [hg, normalize_gcd, ← hg] at this
        obtain ⟨e', rfl⟩ : g ∣ e := hg ▸ gcd_dvd_left e s
        obtain ⟨s', rfl⟩ : g ∣ s := hg ▸ gcd_dvd_right _ s
        rw [gcd_mul_left, hgm.normalize_eq_self] at hg
        have hcop : IsCoprime e' s' := by
          refine (gcd_isUnit_iff_isRelPrime.mp ?_).isCoprime
          rw [(mul_eq_left₀ hg0).mp hg.symm]
          exact isUnit_one
        have he' : e'.Monic := hgm.of_mul_monic_left he
        have hdeg : g.natDegree + e'.natDegree = j := by rw [← hgm.natDegree_mul he', hej]
        have hs' : s' ∈ degreeLT K (m - g.natDegree) := by
          rcases eq_or_ne s' 0 with rfl | hs0
          · exact zero_mem _
          rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hg0 hs0),
            natDegree_mul hg0 hs0] at hs
          rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt hs0]
          omega
        exact ⟨⟨⟨g.natDegree, by omega⟩, ⟨g, hgm, rfl⟩,
          ⟨(e', s'), ⟨he', by simp only; omega⟩, hs', hcop⟩⟩, rfl⟩)

variable (K) [Finite K]

/-- Over a finite field there are finitely many coprime pairs of each pair of degrees. -/
theorem finite_monicCoprimePairs (j m : ℕ) : (monicCoprimePairs K j m).Finite := by
  have : Finite (degreeLT K m) := .of_equiv _ (degreeLTEquiv K m).toEquiv.symm
  exact ((finite_setOf_monic_natDegree_eq K j).prod (degreeLT K m : Set K[X]).toFinite).subset
    fun x hx => ⟨hx.1, hx.2.1⟩

/-- **The gcd count.** Over a finite field `K` with `q` elements, with `c(j, m)` the number of
coprime pairs `(e, s)` with `e` monic of degree `j` and `s` of degree `< m`,
`∑_{0 ≤ k ≤ j} q ^ k * c(j - k, m - k) = q ^ (j + m)` whenever `j ≤ m`: each of the `q ^ (j + m)`
pairs is uniquely `(g * e', g * s')` with `g` monic of some degree `k` and `(e', s')` coprime. -/
theorem sum_pow_mul_ncard_monicCoprimePairs {j m : ℕ} (hjm : j ≤ m) :
    ∑ k ∈ Finset.range (j + 1),
        Nat.card K ^ k * (monicCoprimePairs K (j - k) (m - k)).ncard = Nat.card K ^ (j + m) := by
  have : ∀ d, Finite {e : K[X] // e.Monic ∧ e.natDegree = d} := fun d =>
    (finite_setOf_monic_natDegree_eq K d).to_subtype
  have : ∀ j m, Finite (monicCoprimePairs K j m) := fun j m =>
    (finite_monicCoprimePairs K j m).to_subtype
  have : Finite (degreeLT K m) := .of_equiv _ (degreeLTEquiv K m).toEquiv.symm
  have hcard := Nat.card_congr ((gcdMulEquiv K hjm).trans
    (Equiv.subtypeProdEquivProd (p := fun e : K[X] => e.Monic ∧ e.natDegree = j)
      (q := (· ∈ degreeLT K m))))
  rw [Nat.card_sigma, Nat.card_prod, natCard_degreeLT, ← Set.coe_ofPred, Nat.card_coe_set_eq,
    ncard_setOf_monic_natDegree_eq, ← pow_add] at hcard
  rw [← hcard, ← Fin.sum_univ_eq_sum_range
    (fun k => Nat.card K ^ k * (monicCoprimePairs K (j - k) (m - k)).ncard)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.card_prod, ← Set.coe_ofPred, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    ncard_setOf_monic_natDegree_eq]

/-- **Count of coprime pairs over a finite field.** Over a finite field with `q` elements there
are `q ^ (j + m) - q ^ (j + m - 1)` pairs `(e, s)` with `e` monic of degree `j`, `s` of degree
`< m`, and `e` coprime to `s`, whenever `1 ≤ j ≤ m`. -/
theorem ncard_monicCoprimePairs {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    (monicCoprimePairs K j m).ncard = Nat.card K ^ (j + m) - Nat.card K ^ (j + m - 1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h := sum_pow_mul_ncard_monicCoprimePairs K hjm
  rw [Finset.sum_range_succ'] at h
  -- The terms with `k ≥ 1` are `q` times the identity for `(j - 1, m - 1)`.
  have htail : ∑ k ∈ Finset.range (i + 1),
      Nat.card K ^ (k + 1) * (monicCoprimePairs K (i + 1 - (k + 1)) (m - (k + 1))).ncard =
        Nat.card K ^ (i + m) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    rw [show i + (l + 1) = i + l + 1 by omega, pow_succ',
      ← sum_pow_mul_ncard_monicCoprimePairs K (by omega : i ≤ l), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show i + 1 - (k + 1) = i - k by omega, show l + 1 - (k + 1) = l - k by omega, pow_succ']
    ring
  rw [htail, pow_zero, one_mul, Nat.sub_zero, Nat.sub_zero] at h
  rw [show i + 1 + m - 1 = i + m by omega]
  omega

end TauCeti.Polynomial
