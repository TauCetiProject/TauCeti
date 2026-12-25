/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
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
  the powers `X ^ j` or into the Chebyshev polynomials `T j` (`Polynomial.exists_chain_eq`).

For the first result, let `g` commute with `T n` and let `ζ` be the quotient of the leading
coefficients of `g` and `T k`; it satisfies `ζ ^ (n - 1) = 1`. Then `ζ⁻¹ g` intertwines `T n` with
`ζ⁻¹ T n (ζ X)`, which has the same coefficients as `T n` in degrees `n` and `n - 1`. By
`Polynomial.eq_and_eq_of_comp_eq_comp`, `ζ⁻¹ g = T k` and `ζ⁻¹ T n (ζ X) = T n`. The coefficient of
`X ^ (n - 2)` in `T n` is not zero, so `ζ ^ 2 = 1`.

For the second result, a linear change of variable turns `p₂` into `X ^ 2 + c`. A cubic polynomial
commutes with `X ^ 2 + c` only for `c = 0` and `c = -2`, and `X ^ 2 - 2` is a rescaling of `T 2`.
Since at most one polynomial of each degree commutes with a quadratic polynomial, `p₂` determines
the chain.

## Main results

* `Polynomial.comp_chebyshev_T_eq_iff`: the polynomials commuting with `T n`.
* `Polynomial.exists_chain_eq`: the classification of chains of commuting polynomials.

## References

* T. J. Rivlin, *Chebyshev Polynomials*, 2nd ed., Wiley, 1990, Theorem 4.1, p. 193, and
  Theorem 4.4, pp. 195–196, over `ℝ`. The proof of the first result given here is different: it
  compares degrees and does not use the differential equation of `T n`.
-/

public section

namespace Polynomial

open Chebyshev

section Commutant

/-- For odd `n`, `T n ∘ (-g) = -(T n ∘ g)`. -/
private theorem T_comp_neg_of_odd {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n) (g : R[X]) :
    (T R n).comp (-g) = -(T R n).comp g := by
  have hcomp (q : R[X]) : (T R n).comp q = (T R[X] n).eval q := by
    rw [comp, eval₂_eq_eval_map, map_T]
  rw [hcomp, hcomp, T_eval_neg, Int.negOnePow_odd _ (by exact_mod_cast hn)]
  simp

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
    (f' := C ζ⁻¹ * (T K (m + 2 : ℕ)).comp (C ζ * X)) (g' := C ζ⁻¹ * g)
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
    · rw [neg_comp, T_comp_neg_of_odd hodd, ← T_mul, ← T_mul, mul_comm]

end Commutant

section Chain

variable {F : Type*} [Field F]

/-- A linear change of variable turns a quadratic polynomial into `X ^ 2 + c`, if `2 ≠ 0`. -/
private theorem exists_comp_eq_X_sq_add_C_comp (h2 : (2 : F) ≠ 0) {s : F[X]}
    (hs : s.natDegree = 2) :
    ∃ (l : F[X]) (c : F), l.natDegree = 1 ∧ l.comp s = (X ^ 2 + C c).comp l := by
  have ha : s.coeff 2 ≠ 0 := by
    rw [← hs, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hs
  obtain ⟨b, hb⟩ : ∃ b, 2 * b = s.coeff 1 := ⟨_, mul_div_cancel₀ _ h2⟩
  have hexp : s = C (s.coeff 2) * X ^ 2 + C (2 * b) * X + C (s.coeff 0) := by
    rw [hb]
    exact eq_quadratic_of_degree_le_two (natDegree_le_iff_degree_le.mp hs.le)
  refine ⟨C (s.coeff 2) * X + C b, s.coeff 2 * s.coeff 0 + b - b ^ 2,
    natDegree_linear ha, ?_⟩
  generalize s.coeff 2 = a, s.coeff 0 = e at hexp
  subst hexp
  simp only [add_comp, sub_comp, pow_comp, mul_comp, C_comp, X_comp, map_add, map_sub,
    map_mul, map_pow, map_ofNat]
  ring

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

/-- Transport along a linear change of variable `l`: if `l` turns the quadratic polynomial `s` into
`t`, then it turns every polynomial `p` commuting with `s` into the polynomial of the same degree
commuting with `t`. -/
private theorem comp_eq_comp_of_comp_comm (h2 : (2 : F) ≠ 0) {l s t p q : F[X]}
    (hl : l.natDegree = 1) (hs : s.natDegree = 2) (hst : l.comp s = t.comp l)
    (hpq : p.natDegree = q.natDegree) (hp : p.natDegree ≠ 0) (hps : p.comp s = s.comp p)
    (hqt : q.comp t = t.comp q) : l.comp p = q.comp l := by
  obtain ⟨l', hl', hll', hl'l⟩ := exists_comp_eq_X_of_natDegree_eq_one hl
  have hs' : s = l'.comp (t.comp l) := by rw [← hst, ← comp_assoc, hl'l, X_comp]
  have hqs : (l'.comp (q.comp l)).comp s = s.comp (l'.comp (q.comp l)) := by
    calc (l'.comp (q.comp l)).comp s = l'.comp ((q.comp t).comp l) := by
          simp only [comp_assoc, hst]
      _ = (l'.comp (t.comp l)).comp (l'.comp (q.comp l)) := by
          rw [hqt]
          simp only [comp_assoc]
          rw [← comp_assoc l l', hll', X_comp]
      _ = _ := by rw [← hs']
  have := eq_of_comp_comm_of_natDegree_eq_two h2 hs
    (by simp [natDegree_comp, hl, hl', hpq]) hp hps hqs
  rw [this, ← comp_assoc, hll', X_comp]

/-- **Chains of commuting polynomials.** Over a field in which `2` and `3` are nonzero, let
`p 1, p 2, p 3, …` be pairwise commuting polynomials with `p j` of degree `j`. Then one linear
change of variable `l` turns every `p j` into `X ^ j`, or turns every `p j` into the Chebyshev
polynomial `T j`. -/
theorem exists_chain_eq (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {p : ℕ → F[X]}
    (hdeg : ∀ j, 1 ≤ j → (p j).natDegree = j)
    (hcomm : ∀ i j, 1 ≤ i → 1 ≤ j → (p i).comp (p j) = (p j).comp (p i)) :
    ∃ l : F[X], l.natDegree = 1 ∧ ((∀ j, 1 ≤ j → l.comp (p j) = (X ^ j).comp l) ∨
      ∀ j, 1 ≤ j → l.comp (p j) = (T F j).comp l) := by
  have : NeZero (2 : F) := ⟨h2⟩
  have hp2 : (p 2).natDegree = 2 := hdeg 2 one_le_two
  obtain ⟨l, c, hl, hlc⟩ := exists_comp_eq_X_sq_add_C_comp h2 hp2
  -- `l ∘ p 3 ∘ l⁻¹` is a cubic polynomial commuting with `X ^ 2 + c`.
  obtain ⟨l', hl', hll', hl'l⟩ := exists_comp_eq_X_of_natDegree_eq_one hl
  have hc : c = 0 ∨ c = -2 := by
    refine eq_zero_or_eq_neg_two_of_comp_eq h2 h3 (q := l.comp ((p 3).comp l'))
      (by simp [natDegree_comp, hl, hl', hdeg 3 (by omega)]) ?_
    have hs : X ^ 2 + C c = l.comp ((p 2).comp l') := by
      rw [← comp_assoc, hlc, comp_assoc, hll', comp_X]
    have hcancel (r : F[X]) : l'.comp (l.comp r) = r := by rw [← comp_assoc, hl'l, X_comp]
    rw [hs]
    simp only [comp_assoc, hcancel]
    rw [← comp_assoc (p 3), hcomm 3 2 (by omega) (by omega), comp_assoc]
  obtain rfl | rfl := hc
  · refine ⟨l, hl, .inl fun j hj ↦ ?_⟩
    rw [C_0, add_zero] at hlc
    refine comp_eq_comp_of_comp_comm h2 hl hp2 hlc (by rw [hdeg j hj, natDegree_X_pow])
      (by rw [hdeg j hj]; omega) (hcomm j 2 hj one_le_two) ?_
    rw [X_pow_comp, X_pow_comp, ← pow_mul, ← pow_mul, mul_comm]
  · -- Rescaling by `2⁻¹` turns `X ^ 2 - 2` into `T 2 = 2 X ^ 2 - 1`.
    have hl2 : (C (2 : F)⁻¹ * l).natDegree = 1 := by rw [natDegree_C_mul (inv_ne_zero h2), hl]
    refine ⟨C (2 : F)⁻¹ * l, hl2, .inr fun j hj ↦ ?_⟩
    refine comp_eq_comp_of_comp_comm (t := T F (2 : ℕ)) h2 hl2 hp2 ?_
      (by rw [hdeg j hj, natDegree_T, Int.natAbs_natCast]) (by rw [hdeg j hj]; omega)
      (hcomm j 2 hj one_le_two) (by rw [← T_mul, ← T_mul, mul_comm])
    have h2C : (2 : F[X]) * C (2 : F)⁻¹ = 1 := by
      rw [← C_ofNat, ← C_mul, mul_inv_cancel₀ h2, C_1]
    rw [mul_comp, C_comp, hlc, Nat.cast_ofNat, T_two]
    simp only [add_comp, sub_comp, neg_comp, mul_comp, X_pow_comp, ofNat_comp, one_comp, map_neg,
      map_ofNat]
    linear_combination (-(C (2 : F)⁻¹ * l ^ 2) - 1) * h2C

end Chain

end Polynomial
