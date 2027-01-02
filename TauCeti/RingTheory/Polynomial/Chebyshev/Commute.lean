/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Comp.Commute
import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.Algebra.Polynomial.Degree.Comp
import TauCeti.RingTheory.Polynomial.Chebyshev.Coeff

/-!
# Chebyshev polynomials and chains of commuting polynomials

The Chebyshev polynomials of the first kind commute under composition, since
`T (m * n) = T m ∘ T n`. This file proves two converses.

* For `n ≥ 2`, the only polynomials of degree `k ≥ 1` commuting with `T n` are `T k` and, for odd
  `n`, also `-T k` (`Polynomial.comp_chebyshev_T_eq_iff`). This holds over every domain in which
  `2` and `n` are nonzero. Both conditions are needed: over a field with `p` elements, `p` odd,
  `T p` is `X ^ p`, which commutes with every polynomial, and in characteristic `2` the polynomial
  `T n` is `X` for odd `n`.
* A *chain* is a sequence `p₁, p₂, p₃, …` of pairwise commuting polynomials with `deg pⱼ = j`.
  Over a field in which `2` and `3` are nonzero, one linear change of variable turns a chain into
  the powers `X ^ j` or into the Chebyshev polynomials `T j` (`Polynomial.exists_chain_eq`). It is
  enough that every `pⱼ` commutes with `p₂`. More generally, if a quadratic polynomial commutes with
  some cubic polynomial, one linear change of variable turns all nonconstant polynomials commuting
  with it into powers of `X`, or all of them into Chebyshev polynomials
  (`Polynomial.exists_comp_eq_X_pow_comp_or_chebyshev_T_comp`).

For the first result, let `g` have degree `k ≥ 1` and commute with `T n`, and let `ζ` be the
quotient of the leading coefficients of `g` and `T k`; it satisfies `ζ ^ (n - 1) = 1`. Then
`ζ⁻¹ g` intertwines `T n` with `ζ⁻¹ T n (ζ X)`, which has the same coefficients as `T n` in degrees
`n` and `n - 1`. By `Polynomial.eq_and_eq_of_comp_eq_comp`, `ζ⁻¹ g = T k` and
`ζ⁻¹ T n (ζ X) = T n`. The coefficient of `X ^ (n - 2)` in `T n` is not zero, so `ζ ^ 2 = 1`.

For the second result, a linear change of variable turns the quadratic polynomial `s` into
`X ^ 2 + c`. A cubic polynomial commutes with `X ^ 2 + c` only for `c = 0` and `c = -2`, and
`X ^ 2 - 2` is a rescaling of `T 2`. Since at most one polynomial of each positive degree commutes
with a given quadratic polynomial, `s` determines all nonconstant polynomials commuting with it.

Over any commutative ring, `T n (σ X) = σ ^ n T n (X)` when `σ ^ 2 = 1`
(`Polynomial.chebyshev_T_comp_C_mul`). So for `m, n ≥ 1` the multiples `σ T m` and `τ T n` with
`σ ^ 2 = τ ^ 2 = 1` commute exactly when `σ ^ (n - 1) = τ ^ (m - 1)`
(`Polynomial.C_mul_chebyshev_T_comp_comm_iff`).

## Main results

* `Polynomial.chebyshev_T_comp_C_mul`: `T n (σ p) = σ ^ n T n (p)` for `σ ^ 2 = 1`.
* `Polynomial.C_mul_chebyshev_T_comp_C_mul_chebyshev_T`:
  `τ T n ∘ σ T m = τ σ ^ n T (n m)` for `σ ^ 2 = 1`.
* `Polynomial.C_mul_chebyshev_T_comp_comm_iff`: when `σ T m` and `τ T n` commute.
* `Polynomial.comp_chebyshev_T_eq_iff`: the nonconstant polynomials commuting with `T n`.
* `Polynomial.exists_comp_eq_X_pow_comp_or_chebyshev_T_comp`: the nonconstant polynomials
  commuting with a quadratic polynomial that commutes with some cubic polynomial.
* `Polynomial.exists_chain_eq`: the classification of chains of commuting polynomials.

## References

* T. J. Rivlin, *Chebyshev Polynomials*, 2nd ed., Wiley, 1990, Theorem 4.1, p. 193, and
  Theorem 4.4, pp. 195–196, over `ℝ`. The proof of the first result given here is different: it
  compares degrees and does not use the differential equation of `T n`.
-/

public section

namespace Polynomial

open Chebyshev

section Sign

variable {R : Type*} [CommRing R] {σ τ : R}

/-- `T n (σ p) = σ ^ n T n (p)` if `σ ^ 2 = 1`, because `T n` has the parity of `n`. -/
theorem chebyshev_T_comp_C_mul (hσ : σ ^ 2 = 1) (n : ℕ) (p : R[X]) :
    (T R n).comp (C σ * p) = C (σ ^ n) * (T R n).comp p := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    have hσC : (C σ : R[X]) ^ 2 = 1 := by rw [← C_pow, hσ, C_1]
    push_cast at h1 ⊢
    simp only [T_add_two, sub_comp, mul_comp, X_comp, ofNat_comp, h0, h1, C_pow]
    linear_combination C σ ^ n * (T R n).comp p * hσC

/-- `τ T n ∘ σ T m = τ σ ^ n T (n m)` if `σ ^ 2 = 1`. -/
theorem C_mul_chebyshev_T_comp_C_mul_chebyshev_T (hσ : σ ^ 2 = 1) (τ : R) (m n : ℕ) :
    (C τ * T R n).comp (C σ * T R m) = C (τ * σ ^ n) * T R (n * m : ℕ) := by
  rw [mul_comp, C_comp, chebyshev_T_comp_C_mul hσ, ← T_mul, C_mul, mul_assoc, Nat.cast_mul]

/-- Let `σ ^ 2 = τ ^ 2 = 1` and `m, n ≥ 1`. The polynomials `σ T m` and `τ T n` commute exactly when
`σ ^ (n - 1) = τ ^ (m - 1)`. For instance `T 2` and `-T 2` do not commute if `2 ≠ 0`. -/
theorem C_mul_chebyshev_T_comp_comm_iff (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) : (C σ * T R m).comp (C τ * T R n) = (C τ * T R n).comp (C σ * T R m) ↔
      σ ^ (n - 1) = τ ^ (m - 1) := by
  have hστ : IsUnit (σ * τ) :=
    (IsUnit.of_pow_eq_one hσ two_ne_zero).mul (IsUnit.of_pow_eq_one hτ two_ne_zero)
  have hm' : σ * τ ^ m = σ * τ * τ ^ (m - 1) := by
    rw [mul_assoc, mul_pow_sub_one hm]
  have hn' : τ * σ ^ n = σ * τ * σ ^ (n - 1) := by
    rw [mul_comm σ τ, mul_assoc, mul_pow_sub_one hn]
  rw [C_mul_chebyshev_T_comp_C_mul_chebyshev_T hτ, C_mul_chebyshev_T_comp_C_mul_chebyshev_T hσ,
    mul_comm n m, hm', hn']
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  -- Compare the values at `1`.
  have h1 := congrArg (eval 1) h
  simp only [eval_mul, eval_C, T_eval_one, mul_one] at h1
  exact (hστ.mul_left_cancel h1).symm

end Sign

section Commutant

/-- The rescaling `ζ⁻¹ T n (ζ X)`, for `ζ ^ (n - 1) = 1`, agrees with `T n` in degrees `n` and
`n - 1`. Here `n = m + 2`. -/
private theorem natDegree_rescale_T_sub_T_lt {K : Type*} [Field K] {m : ℕ} {ζ : K}
    (hζ : ζ ^ (m + 1) = 1) :
    (C ζ⁻¹ * (T K (m + 2)).comp (C ζ * X) - T K (m + 2)).natDegree < m + 1 := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    simp at hζ
  refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_)
  rw [coeff_sub, coeff_C_mul, comp_C_mul_X_coeff]
  obtain rfl | hN' := eq_or_lt_of_le (Nat.succ_le_of_lt hN)
  · have h := coeff_T_add_one K (m + 1)
    rw [Nat.cast_succ, add_assoc, one_add_one_eq_two] at h
    rw [Nat.succ_eq_add_one, h, zero_mul, mul_zero, sub_zero]
  obtain rfl | hN'' := eq_or_lt_of_le (Nat.succ_le_of_lt hN')
  · rw [pow_succ, hζ, one_mul, mul_left_comm, inv_mul_cancel₀ hζ0, mul_one, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_T_le K _).trans_lt (by omega)), zero_mul,
      mul_zero, sub_zero]

/-- If `ζ ^ (n - 1) = 1` and `ζ⁻¹ T n (ζ X) = T n`, then `ζ ^ 2 = 1`, because the coefficient of
`X ^ (n - 2)` in `T n` is not zero. Here `n = m + 2`. -/
private theorem sq_eq_one_of_rescale_T_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {m : ℕ}
    (hm : ((m + 2 : ℕ) : K) ≠ 0) {ζ : K} (hζ : ζ ^ (m + 1) = 1)
    (h : C ζ⁻¹ * (T K (m + 2 : ℕ)).comp (C ζ * X) = T K (m + 2 : ℕ)) : ζ ^ 2 = 1 := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    simp at hζ
  have ha : (T K (m + 2 : ℕ)).coeff m ≠ 0 := fun h0 ↦ by
    have h3 := two_mul_coeff_T_add_two K m
    push_cast at h0 hm
    rw [h0, mul_zero, eq_comm, neg_eq_zero] at h3
    exact mul_ne_zero hm (pow_ne_zero _ h2) h3
  have hm' : ζ ^ m = ζ := by
    have h4 := congrArg (·.coeff m) h
    simp only [coeff_C_mul, comp_C_mul_X_coeff] at h4
    refine mul_left_cancel₀ ha ?_
    rw [mul_comm _ ζ, ← h4, mul_inv_cancel_left₀ hζ0, h4]
  rw [sq, ← hζ, pow_succ, hm']

/-- The direct implication of `Polynomial.comp_chebyshev_T_eq_iff` over a field. -/
private theorem eq_or_eq_neg_of_comp_T_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (hn : 2 ≤ n) (hn' : (n : K) ≠ 0) {g : K[X]} (hg : g.natDegree ≠ 0)
    (h : g.comp (T K n) = (T K n).comp g) :
    g = T K g.natDegree ∨ (Odd n ∧ g = -T K g.natDegree) := by
  have : NeZero (2 : K) := ⟨h2⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  set k := g.natDegree with hk
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h0 ↦
    hg (by rw [hk, h0, natDegree_zero])
  -- `ζ` is the quotient of the leading coefficients of `g` and `T k`.
  obtain ⟨ζ, hζ⟩ : ∃ ζ : K, ζ * 2 ^ (k - 1) = g.leadingCoeff :=
    ⟨_, div_mul_cancel₀ _ (pow_ne_zero _ h2)⟩
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    exact hlc (by rw [← hζ, zero_mul])
  have hζ1 : ζ ^ (m + 1) = 1 := by
    have h1 := leadingCoeff_pow_eq_of_comp_comm h
      (by rw [natDegree_T, Int.natAbs_natCast]; omega) hg
    rw [natDegree_T, leadingCoeff_T, Int.natAbs_natCast, ← hζ, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm (k - 1)] at h1
    exact mul_right_cancel₀ (pow_ne_zero _ h2) (h1.trans (one_mul _).symm)
  obtain ⟨hgT, hTT⟩ := eq_and_eq_of_comp_eq_comp (f := T K (m + 2 : ℕ)) (g := T K k)
    (h := T K (m + 2 : ℕ)) (h' := C ζ⁻¹ * (T K (m + 2 : ℕ)).comp (C ζ * X)) (g' := C ζ⁻¹ * g)
    (by rwa [natDegree_T, Int.natAbs_natCast])
    (by
      rw [natDegree_T, Int.natAbs_natCast]
      exact_mod_cast natDegree_rescale_T_sub_T_lt hζ1)
    (by rwa [natDegree_T, Int.natAbs_natCast])
    (by rw [natDegree_C_mul (inv_ne_zero hζ0), natDegree_T, Int.natAbs_natCast])
    (by rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_T, Int.natAbs_natCast, ← hζ,
      inv_mul_cancel_left₀ hζ0])
    (by rw [← T_mul, ← T_mul, mul_comm])
    (by
      rw [mul_comp, C_comp, h, mul_comp, C_comp, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc,
        ← C_mul, mul_inv_cancel₀ hζ0, C_1, one_mul])
  have hgζ : g = C ζ * T K k := by
    rw [← hgT, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hζ0, C_1, one_mul]
  obtain rfl | rfl := sq_eq_one_iff.mp (sq_eq_one_of_rescale_T_eq h2 hn' hζ1 hTT)
  · exact .inl (by rwa [C_1, one_mul] at hgζ)
  · refine .inr ⟨?_, by simpa using hgζ⟩
    have hne : (-1 : K) ≠ 1 := fun h1 ↦ h2 (by linear_combination -h1)
    exact ((neg_one_pow_eq_one_iff_even hne).mp hζ1).add_one

/-- **The commutant of a Chebyshev polynomial.** Over a domain in which `2` and `n` are nonzero, for
`n ≥ 2`, the polynomials of degree `k ≥ 1` commuting with `T n` are `T k` and, for odd `n`, also
`-T k`. -/
theorem comp_chebyshev_T_eq_iff {R : Type*} [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0)
    {n k : ℕ} (hn : 2 ≤ n) (hn' : (n : R) ≠ 0) (hk : k ≠ 0) {g : R[X]} (hg : g.natDegree = k) :
    g.comp (T R n) = (T R n).comp g ↔ g = T R k ∨ (Odd n ∧ g = -T R k) := by
  constructor
  · intro h
    -- Pass to the field of fractions.
    let φ := algebraMap R (FractionRing R)
    have hφ : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
    have hgφ : (g.map φ).natDegree = k := (natDegree_map_eq_of_injective hφ g).trans hg
    have h' := eq_or_eq_neg_of_comp_T_eq (g := g.map φ)
      (by simpa only [map_ofNat] using (map_ne_zero_iff φ hφ).mpr h2) hn
      (by simpa only [map_natCast] using (map_ne_zero_iff φ hφ).mpr hn') (hgφ ▸ hk)
      (by rw [← map_T φ, ← map_comp, h, map_comp])
    rw [hgφ, ← map_T φ, ← Polynomial.map_neg] at h'
    exact h'.imp (fun e ↦ map_injective φ hφ e) (And.imp_right fun e ↦ map_injective φ hφ e)
  · rintro (rfl | ⟨hodd, rfl⟩)
    · rw [← T_mul, ← T_mul, mul_comm]
    · -- `T n` is odd: `T n ∘ (-T k) = -(T n ∘ T k)`.
      have hodd' : (T R n).comp (-T R k) = -(T R n).comp (T R k) := by
        simpa [hodd.neg_one_pow] using chebyshev_T_comp_C_mul (σ := (-1 : R)) (by simp) n (T R k)
      rw [neg_comp, hodd', ← T_mul, ← T_mul, mul_comm]

end Commutant

section Chain

variable {F : Type*} [Field F]

/-- If a cubic polynomial commutes with `X ^ 2 + c`, then `c = 0` or `c = -2`. -/
private theorem eq_zero_or_eq_neg_two_of_comp_eq (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {q : F[X]}
    {c : F} (hq : q.natDegree = 3) (h : q.comp (X ^ 2 + C c) = (X ^ 2 + C c).comp q) :
    c = 0 ∨ c = -2 := by
  have hs : (X ^ 2 + C c).natDegree = 2 := natDegree_X_pow_add_C
  have hmonic : q.Monic := by
    have := leadingCoeff_pow_eq_of_comp_comm h (by omega) (by omega)
    rwa [hs, Nat.add_one_sub_one, pow_one, leadingCoeff_X_pow_add_C two_pos, one_pow] at this
  obtain ⟨b, d, e, hexp⟩ : ∃ b d e, q = X ^ 3 + C b * X ^ 2 + C d * X + C e :=
    ⟨_, _, _, hmonic.eq_X_pow_three_add hq⟩
  have key : C (2 * b) * X ^ 5 + C (b ^ 2 + 2 * d - 3 * c - b) * X ^ 4 +
      C (2 * e + 2 * b * d) * X ^ 3 + C (d ^ 2 + 2 * b * e - 3 * c ^ 2 - 2 * b * c - d) * X ^ 2 +
      C (2 * d * e) * X + C (e ^ 2 + c - c ^ 3 - b * c ^ 2 - d * c - e) = 0 := by
    subst hexp
    simp only [add_comp, mul_comp, X_pow_comp, C_comp, X_comp] at h
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination -h
  have hcoeff (i : ℕ) := congrArg (·.coeff i) key
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hcoeff
  have hc5 : 2 * b = 0 := by simpa using hcoeff 5
  have hc4 : b ^ 2 + 2 * d - 3 * c - b = 0 := by simpa using hcoeff 4
  have hc2 : d ^ 2 + 2 * b * e - 3 * c ^ 2 - 2 * b * c - d = 0 := by simpa using hcoeff 2
  obtain rfl : b = 0 := (mul_eq_zero.mp hc5).resolve_left h2
  have hc : 3 * (c * (c + 2)) = 0 := by linear_combination -4 * hc2 + (2 * d + 3 * c - 2) * hc4
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left h3)).imp_right eq_neg_of_add_eq_zero_left

/-- **Quadratic polynomials commuting with a cubic polynomial.** Over a field in which `2` and `3`
are nonzero, let `s` be a quadratic polynomial that commutes with some cubic polynomial. Then one
linear change of variable `l` turns every nonconstant polynomial `p` commuting with `s` into
`X ^ deg p`, or turns every such `p` into the Chebyshev polynomial `T (deg p)`. -/
theorem exists_comp_eq_X_pow_comp_or_chebyshev_T_comp (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {s q : F[X]} (hs : s.natDegree = 2) (hq : q.natDegree = 3) (hqs : q.comp s = s.comp q) :
    ∃ l : F[X], l.natDegree = 1 ∧
      ((∀ p : F[X], p.natDegree ≠ 0 → p.comp s = s.comp p →
        l.comp p = (X ^ p.natDegree).comp l) ∨
      ∀ p : F[X], p.natDegree ≠ 0 → p.comp s = s.comp p →
        l.comp p = (T F p.natDegree).comp l) := by
  have : NeZero (2 : F) := ⟨h2⟩
  obtain ⟨l, c, hl, hlc⟩ := exists_comp_eq_X_sq_add_C_comp hs (IsUnit.mk0 _ h2).dvd
  -- `l ∘ q ∘ l⁻¹` is a cubic polynomial commuting with `X ^ 2 + c`.
  obtain ⟨l', hl', hll', hl'l⟩ := exists_comp_eq_X_of_natDegree_eq_one hl
  have hc : c = 0 ∨ c = -2 := by
    refine eq_zero_or_eq_neg_two_of_comp_eq h2 h3 (q := l.comp (q.comp l'))
      (by simp [natDegree_comp, hl, hl', hq]) ?_
    have hs' : X ^ 2 + C c = l.comp (s.comp l') := by
      rw [← comp_assoc, hlc, comp_assoc, hll', comp_X]
    have hcancel (r : F[X]) : l'.comp (l.comp r) = r := by rw [← comp_assoc, hl'l, X_comp]
    rw [hs']
    simp only [comp_assoc, hcancel]
    rw [← comp_assoc q, hqs, comp_assoc]
  -- If `l ∘ s = t ∘ l` and `r` commutes with `t`, then `l ∘ p` and `r ∘ l` both intertwine `s`
  -- with `t`, so they are equal if `p` and `r` have the same degree.
  have key {l t p r : F[X]} (hl : l.natDegree = 1) (hst : l.comp s = t.comp l)
      (hp : p.natDegree ≠ 0) (hps : p.comp s = s.comp p) (hr : r.natDegree = p.natDegree)
      (hrt : r.comp t = t.comp r) : l.comp p = r.comp l :=
    eq_of_comp_eq_comp_of_natDegree_eq_two (t := t) h2 hs
      (by rw [natDegree_comp, natDegree_comp, hr, mul_comm])
      (by rwa [natDegree_comp, hl, one_mul])
      (by rw [comp_assoc, hps, ← comp_assoc, hst, comp_assoc])
      (by rw [comp_assoc, hst, ← comp_assoc, hrt, comp_assoc])
  obtain rfl | rfl := hc
  · rw [C_0, add_zero] at hlc
    refine ⟨l, hl, .inl fun p hp hps ↦ key hl hlc hp hps (natDegree_X_pow _) ?_⟩
    rw [X_pow_comp, X_pow_comp, ← pow_mul, ← pow_mul, mul_comm]
  · -- Rescaling by `2⁻¹` turns `X ^ 2 - 2` into `T 2 = 2 X ^ 2 - 1`.
    have hl2 : (C (2 : F)⁻¹ * l).natDegree = 1 := by rw [natDegree_C_mul (inv_ne_zero h2), hl]
    refine ⟨C (2 : F)⁻¹ * l, hl2, .inr fun p hp hps ↦ key (t := T F (2 : ℕ)) hl2 ?_ hp hps
      (by rw [natDegree_T, Int.natAbs_natCast]) (by rw [← T_mul, ← T_mul, mul_comm])⟩
    have h2C : (2 : F[X]) * C (2 : F)⁻¹ = 1 := by
      rw [← C_ofNat, ← C_mul, mul_inv_cancel₀ h2, C_1]
    rw [mul_comp, C_comp, hlc, Nat.cast_ofNat, T_two]
    simp only [add_comp, sub_comp, neg_comp, mul_comp, X_pow_comp, ofNat_comp, one_comp, map_neg,
      map_ofNat]
    linear_combination (-(C (2 : F)⁻¹ * l ^ 2) - 1) * h2C

/-- **Chains of commuting polynomials.** Over a field in which `2` and `3` are nonzero, let
`p 1, p 2, p 3, …` be polynomials with `p j` of degree `j`, each commuting with `p 2`. Then one
linear change of variable `l` turns every `p j` into `X ^ j`, or turns every `p j` into the
Chebyshev polynomial `T j`. In particular the `p j` commute pairwise. -/
theorem exists_chain_eq (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {p : ℕ → F[X]}
    (hdeg : ∀ j, 1 ≤ j → (p j).natDegree = j)
    (hcomm : ∀ j, 1 ≤ j → (p j).comp (p 2) = (p 2).comp (p j)) :
    ∃ l : F[X], l.natDegree = 1 ∧ ((∀ j, 1 ≤ j → l.comp (p j) = (X ^ j).comp l) ∨
      ∀ j, 1 ≤ j → l.comp (p j) = (T F j).comp l) := by
  obtain ⟨l, hl, h⟩ := exists_comp_eq_X_pow_comp_or_chebyshev_T_comp h2 h3 (hdeg 2 one_le_two)
    (hdeg 3 (by omega)) (hcomm 3 (by omega))
  have hdeg0 (j : ℕ) (hj : 1 ≤ j) : (p j).natDegree ≠ 0 := by rw [hdeg j hj]; omega
  refine ⟨l, hl, h.imp (fun h j hj ↦ ?_) fun h j hj ↦ ?_⟩ <;>
    simpa only [hdeg j hj] using h (p j) (hdeg0 j hj) (hcomm j hj)

end Chain

end Polynomial
