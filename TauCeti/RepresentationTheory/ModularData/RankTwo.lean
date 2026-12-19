/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.RepresentationTheory.ModularData.NumericalInput
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Field.Basic
import TauCeti.NumberTheory.Real.GoldenRatio
import TauCeti.NumberTheory.WeilPolynomial.TwoMulCos

/-!
# Numerical modular data of rank two

A rank-two numerical input satisfying the core conditions of Ng–Rowell–Wen, Proposition II.1, for
some `N > 0` such that the twists are `N`-th roots of unity, with natural-number Verlinde
coefficients and the inverse-twist balancing identity, is one of eight explicit data. Each has
`S = !![1, d; d, -1]`, twists `(1, exp (2πih))` and trivial duality, with

* `d = 1` or `d = -1`, and `h = 1/4` or `h = 3/4` (the semion and its sign variant);
* `d = (1 + √5) / 2`, and `h = 2/5` or `h = 3/5` (the Fibonacci data);
* `d = (1 - √5) / 2`, and `h = 1/5` or `h = 4/5` (the Yang–Lee data).

Conversely each of these eight satisfies all three conditions. The hypotheses include no lift,
Galois or categorical conditions; the proof uses the Galois conjugates of `θ + θ⁻¹` for the
nontrivial twist `θ`. The dimension signs are retained, so `d = 1` and `d = -1` give distinct data.

## Implementation notes

Unitarity of `S` forces `S = !![1, d; d, -1]` with `d` real and nonzero. The Verlinde coefficient
`N₁₁¹ = (d ^ 2 - 1) / d` is a natural number `m`, and the balancing identity at `(1, 1)` gives
`θ + θ⁻¹ = -m d` for the nontrivial twist `θ`. Then `t = θ + θ⁻¹` is a root of
`X ^ 2 + m ^ 2 X - m ^ 2`. Since `θ` is a root of unity, every conjugate of `t` is a real number in
`[-2, 2]` (`TauCeti.forall_aroots_minpoly_add_inv_of_pow_eq_one`), which forces `m ≤ 1`. The cases
`m = 0` and `m = 1` are solved explicitly, the latter with the golden ratio `Real.goldenRatio`.

## Main definitions

* `TauCeti.ModularData.rankTwoDatum d h`: the input `S = !![1, d; d, -1]`, `θ = (1, exp (2πih))`.
* `TauCeti.ModularData.rankTwoMembers`: the eight rank-two data above.

## Main statements

* `TauCeti.ModularData.rankTwoDatum_dimensionSquared`, `rankTwoDatum_gaussPlus`,
  `rankTwoDatum_chargeMatrix`: `D² = 1 + d * conj d`, `p⁺ = 1 + d ^ 2 θ` and `C = 1`.
* `TauCeti.ModularData.rankTwoDatum_twists_one_add_inv`,
  `TauCeti.ModularData.rankTwoDatum_one_sub_twists_one`: `θ + θ⁻¹ = 2 cos (2πh)`, and replacing
  `h` by `1 - h` inverts `θ`.
* `TauCeti.ModularData.mem_rankTwoMembers_iff`: membership in `rankTwoMembers` is equality with
  one of the eight listed data.
* `TauCeti.ModularData.mem_rankTwoMembers_iff_exists_coreConditions`: a rank-two input lies in
  `rankTwoMembers` if and only if it satisfies the core conditions for some positive `N`, has
  natural-number Verlinde coefficients `n`, and satisfies the balancing identity for `n`.

## References

* S.-H. Ng, E. C. Rowell, X.-G. Wen, *Classification of modular data up to rank 12*,
  arXiv:2308.09670v2, Proposition II.1 and Appendix G, §1, data (1,1)–(3,2).
-/

public section

noncomputable section

open Matrix Polynomial Complex

namespace TauCeti.ModularData

/-- The rank-two numerical input with `S = !![1, d; d, -1]`, twists `θ = (1, exp (2πih))` and
trivial duality. -/
def rankTwoDatum (d : ℂ) (h : ℝ) : NumericalInput 2 where
  S := !![1, d; d, -1]
  twists := ![1, exp ((2 * Real.pi * h : ℝ) * I)]
  dual := 1

@[simp]
theorem rankTwoDatum_S (d : ℂ) (h : ℝ) : (rankTwoDatum d h).S = !![1, d; d, -1] := (rfl)

theorem rankTwoDatum_twists (d : ℂ) (h : ℝ) :
    (rankTwoDatum d h).twists = ![1, exp ((2 * Real.pi * h : ℝ) * I)] := (rfl)

@[simp]
theorem rankTwoDatum_twists_zero (d : ℂ) (h : ℝ) : (rankTwoDatum d h).twists 0 = 1 := (rfl)

@[simp]
theorem rankTwoDatum_twists_one (d : ℂ) (h : ℝ) :
    (rankTwoDatum d h).twists 1 = exp ((2 * Real.pi * h : ℝ) * I) := (rfl)

@[simp]
theorem rankTwoDatum_dual (d : ℂ) (h : ℝ) : (rankTwoDatum d h).dual = 1 := (rfl)

@[simp]
theorem rankTwoDatum_dimensions (d : ℂ) (h : ℝ) : (rankTwoDatum d h).dimensions = ![1, d] := by
  ext i
  fin_cases i <;> simp [NumericalInput.dimensions_apply]

/-- The squared global dimension of `rankTwoDatum d h` is `1 + d * conj d`. -/
theorem rankTwoDatum_dimensionSquared (d : ℂ) (h : ℝ) :
    (rankTwoDatum d h).dimensionSquared = 1 + d * star d := by
  simp [NumericalInput.dimensionSquared_eq_sum, Fin.sum_univ_two]

/-- The positive Gauss sum of `rankTwoDatum d h` is `1 + d ^ 2 * exp (2πih)`. -/
theorem rankTwoDatum_gaussPlus (d : ℂ) (h : ℝ) :
    (rankTwoDatum d h).gaussPlus = 1 + d ^ 2 * exp ((2 * Real.pi * h : ℝ) * I) := by
  rw [NumericalInput.gaussPlus_eq_sum, Fin.sum_univ_two, rankTwoDatum_dimensions,
    rankTwoDatum_twists_zero, rankTwoDatum_twists_one]
  simp

@[simp]
theorem rankTwoDatum_chargeMatrix (d : ℂ) (h : ℝ) : (rankTwoDatum d h).chargeMatrix = 1 := by
  simp

/-- The nontrivial twist `θ = exp (2πih)` of `rankTwoDatum d h` has `θ + θ⁻¹ = 2 cos (2πh)`. -/
theorem rankTwoDatum_twists_one_add_inv (d : ℂ) (h : ℝ) :
    (rankTwoDatum d h).twists 1 + ((rankTwoDatum d h).twists 1)⁻¹ =
      2 * Real.cos (2 * Real.pi * h) := by
  rw [rankTwoDatum_twists_one, ← exp_neg, ofReal_cos, two_cos, neg_mul]

/-- The nontrivial twist of `rankTwoDatum d (1 - h)` is the inverse of that of
`rankTwoDatum d h`. -/
theorem rankTwoDatum_one_sub_twists_one (d : ℂ) (h : ℝ) :
    (rankTwoDatum d (1 - h)).twists 1 = ((rankTwoDatum d h).twists 1)⁻¹ := by
  -- `exp (2πi(1 - h)) = exp (2πi) * exp (-2πih)`
  rw [rankTwoDatum_twists_one, rankTwoDatum_twists_one,
    show ((2 * Real.pi * (1 - h) : ℝ) : ℂ) * I = 2 * Real.pi * I + -((2 * Real.pi * h : ℝ) * I) by
      push_cast; ring,
    exp_add, exp_two_pi_mul_I, one_mul, exp_neg]

/-- The nontrivial twist of `rankTwoDatum d (k / N)` is an `N`-th root of unity. -/
theorem rankTwoDatum_twists_one_pow_eq_one (d : ℂ) (k : ℕ) {N : ℕ} (hN : N ≠ 0) :
    (rankTwoDatum d (k / N)).twists 1 ^ N = 1 := by
  rw [rankTwoDatum_twists_one, ← exp_natCast_mul, exp_eq_one_iff]
  exact ⟨k, by push_cast; field_simp⟩

/-- The eight rank-two numerical data, retaining the signs of the dimensions and both complex
conjugate twists. -/
def rankTwoMembers : Set (NumericalInput 2) :=
  {rankTwoDatum 1 (1 / 4), rankTwoDatum 1 (3 / 4),
   rankTwoDatum ((1 + (Real.sqrt 5 : ℂ)) / 2) (2 / 5),
   rankTwoDatum ((1 + (Real.sqrt 5 : ℂ)) / 2) (3 / 5),
   rankTwoDatum ((1 - (Real.sqrt 5 : ℂ)) / 2) (1 / 5),
   rankTwoDatum ((1 - (Real.sqrt 5 : ℂ)) / 2) (4 / 5),
   rankTwoDatum (-1) (1 / 4), rankTwoDatum (-1) (3 / 4)}

/-- Membership in `rankTwoMembers` is equality with one of the eight listed data. -/
theorem mem_rankTwoMembers_iff {a : NumericalInput 2} :
    a ∈ rankTwoMembers ↔
      a = rankTwoDatum 1 (1 / 4) ∨ a = rankTwoDatum 1 (3 / 4) ∨
      a = rankTwoDatum ((1 + (Real.sqrt 5 : ℂ)) / 2) (2 / 5) ∨
      a = rankTwoDatum ((1 + (Real.sqrt 5 : ℂ)) / 2) (3 / 5) ∨
      a = rankTwoDatum ((1 - (Real.sqrt 5 : ℂ)) / 2) (1 / 5) ∨
      a = rankTwoDatum ((1 - (Real.sqrt 5 : ℂ)) / 2) (4 / 5) ∨
      a = rankTwoDatum (-1) (1 / 4) ∨ a = rankTwoDatum (-1) (3 / 4) := by
  simp only [rankTwoMembers, Set.mem_insert_iff, Set.mem_singleton_iff]

/-! ### Roots of unity -/

/-- An integer root `c ∈ [-2, 2]` of `X ^ 2 - m ^ 2 X - m ^ 2` forces `m ≤ 1`. -/
private theorem le_one_of_int_root {c : ℤ} {m : ℕ} (hc : |c| ≤ 2)
    (h : c ^ 2 - (m : ℤ) ^ 2 * c - (m : ℤ) ^ 2 = 0) : m ≤ 1 := by
  have hm2 : (m : ℤ) ^ 2 ≤ 1 := by
    generalize (m : ℤ) ^ 2 = k at h ⊢
    rcases abs_le.1 hc with ⟨hc1, hc2⟩
    interval_cases c <;> omega
  nlinarith

/-- **Exclusion of large fusion coefficients.** If `θ` is a root of unity and `t = θ + θ⁻¹` is a
root of `X ^ 2 + m ^ 2 X - m ^ 2`, then `m ≤ 1`. The other root `-m ^ 2 - t` is a conjugate of `t`
unless `t` is an integer, and every conjugate of `t` is real and lies in `[-2, 2]`. -/
private theorem le_one_of_root_of_pow_eq_one {θ : ℂ} {N : ℕ} (hθ : θ ^ N = 1) (hN : N ≠ 0)
    {m : ℕ} (ht : (θ + θ⁻¹) ^ 2 + m ^ 2 * (θ + θ⁻¹) - m ^ 2 = 0) : m ≤ 1 := by
  set t := θ + θ⁻¹
  set q : ℤ[X] := X ^ 2 + C ((m : ℤ) ^ 2) * X - C ((m : ℤ) ^ 2)
  have hqdeg : q.natDegree = 2 := by simp only [q]; compute_degree!
  have hqm : q.Monic := by simp only [q]; monicity!
  have hqt : aeval t q = 0 := by simp only [q]; simp [ht]
  have hint : IsIntegral ℤ t := ⟨q, hqm, by rwa [← aeval_def]⟩
  have hconj := forall_aroots_minpoly_add_inv_of_pow_eq_one hθ hN
  have hmon := minpoly.monic hint
  have hdvd : minpoly ℤ t ∣ q := minpoly.isIntegrallyClosed_dvd hint hqt
  have hdeg := natDegree_le_of_dvd hdvd hqm.ne_zero
  have hpos := minpoly.natDegree_pos hint
  obtain ⟨htim, htre⟩ :=
    hconj t (mem_aroots.2 ⟨minpoly.ne_zero hint, minpoly.aeval ℤ t⟩)
  have htr : t = (t.re : ℂ) := Complex.ext rfl (by simp [htim])
  have hreal : t.re ^ 2 + m ^ 2 * t.re - m ^ 2 = 0 := by
    rw [htr] at ht
    exact_mod_cast ht
  rcases (by omega : (minpoly ℤ t).natDegree = 1 ∨ (minpoly ℤ t).natDegree = 2) with h1 | h2
  · -- `t = -c` is an integer root of `X ^ 2 + m ^ 2 X - m ^ 2` in `[-2, 2]`, so `m = 0`
    have hc := minpoly.aeval ℤ t
    rw [hmon.eq_X_add_C h1] at hc
    set c := (minpoly ℤ t).coeff 0
    have htc : t.re = -c := by
      have : t = -c := by simpa [eq_neg_iff_add_eq_zero] using hc
      rw [this]
      simp
    rw [htc] at htre hreal
    have hc2 : |c| ≤ 2 := by exact_mod_cast (show |(c : ℝ)| ≤ 2 by simpa using htre)
    refine le_one_of_int_root hc2 ?_
    have : (c : ℝ) ^ 2 - (m : ℝ) ^ 2 * c - (m : ℝ) ^ 2 = 0 := by linear_combination hreal
    exact_mod_cast this
  · -- the minimal polynomial is `X ^ 2 + m ^ 2 X - m ^ 2`, so `-m ^ 2 - t` is a conjugate of `t`
    have hq : q = minpoly ℤ t := eq_of_monic_of_dvd_of_natDegree_le hmon hqm hdvd (by omega)
    have ht' : -(m : ℂ) ^ 2 - t ∈ (minpoly ℤ t).aroots ℂ := by
      rw [← hq, mem_aroots]
      exact ⟨hqm.ne_zero, by simp only [q]; simp; linear_combination ht⟩
    obtain ⟨-, ht're⟩ := hconj _ ht'
    have : (-(m : ℂ) ^ 2 - t).re = -(m : ℝ) ^ 2 - t.re := by simp [sq]
    rw [this] at ht're
    obtain ⟨h1, -⟩ := abs_le.1 htre
    obtain ⟨h2, -⟩ := abs_le.1 ht're
    -- `(t + 2) * (t' + 2) = 4 - 3 m ^ 2` for the two roots `t`, `t' = -m ^ 2 - t`
    have h3 : 3 * (m : ℝ) ^ 2 ≤ 4 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ t.re + 2)
        (by linarith : 0 ≤ -(m : ℝ) ^ 2 - t.re + 2)]
    by_contra hm
    have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    nlinarith

/-! ### The data `rankTwoDatum` -/

/-- The Verlinde coefficients of `S = !![1, x; x, -1]` for real `x ≠ 0`: the label `0` is a unit,
`N₁₁⁰ = 1` and `N₁₁¹ = (x ^ 2 - 1) / x`. -/
private theorem verlinde_rankTwo {x : ℝ} (hx : x ≠ 0) (i j k : Fin 2) :
    (!![1, (x : ℂ); x, -1]).verlinde 0 i j k =
      ![![![1, 0], ![0, 1]], ![![0, 1], ![1, ((x : ℂ) ^ 2 - 1) / x]]] i j k := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx
  have hD : (1 : ℂ) + x ^ 2 ≠ 0 := by exact_mod_cast (by positivity : (1 : ℝ) + x ^ 2 ≠ 0)
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [verlinde_def, dotProduct, Fin.sum_univ_two, ← sq, hD, hx'] <;> field_simp <;> ring


/-- `rankTwoDatum x h` with a real `x ≠ 0` satisfies the core conditions for `N` when its twist
`θ = exp (2πih)` is an `N`-th root of unity with `θ ^ 2 + (x ^ 2 - 1) θ + 1 = 0`. -/
private theorem rankTwoDatum_coreConditions {x : ℝ} (hx : x ≠ 0) {h : ℝ} {N : ℕ}
    (hθN : (rankTwoDatum x h).twists 1 ^ N = 1)
    (hQ : (rankTwoDatum x h).twists 1 ^ 2 + ((x : ℂ) ^ 2 - 1) * (rankTwoDatum x h).twists 1 +
      1 = 0) :
    (rankTwoDatum x h).CoreConditions N := by
  have hD : (rankTwoDatum x h).dimensionSquared = 1 + x ^ 2 := by
    rw [rankTwoDatum_dimensionSquared, Complex.star_def, conj_ofReal, sq]
  have hp : (rankTwoDatum x h).gaussPlus = 1 + x ^ 2 * (rankTwoDatum x h).twists 1 := by
    rw [rankTwoDatum_gaussPlus, rankTwoDatum_twists_one]
  set θ := (rankTwoDatum x h).twists 1 with hθdef
  have htw : (rankTwoDatum x h).twists = ![1, θ] := by
    rw [rankTwoDatum_twists, hθdef, rankTwoDatum_twists_one]
  exact
    { S_zero_zero := by simp
      twists_zero := by simp
      dual_zero := by simp
      involutive_dual := fun _ => by simp
      im_dimensions := fun i => by fin_cases i <;> simp
      dimensions_ne_zero := fun i => by fin_cases i <;> simp [hx]
      twists_pow := fun i => by
        fin_cases i
        · simp
        · exact hθN
      isSymm := IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> simp
      mul_conjTranspose := by
        rw [hD]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two] <;> ring
      mul_self := by
        rw [hD, rankTwoDatum_chargeMatrix]
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> ring
      mul_diagonal_pow_three := by
        rw [hp, rankTwoDatum_S, htw, diagonal_fin_two]
        ext i j
        fin_cases i <;> fin_cases j
        · simp [pow_succ]
          linear_combination (-(x : ℂ) ^ 2) * hQ
        · simp [pow_succ]
          linear_combination ((x : ℂ) * θ) * hQ
        · simp [pow_succ]
          linear_combination (x : ℂ) * hQ
        · simp [pow_succ]
          linear_combination (-(θ + x ^ 2 + 1)) * hQ }

/-- `rankTwoDatum x h` with a real `x ≠ 0` satisfies the three rank-two conditions when its twist
`θ = exp (2πih)` is a root of unity with `θ + θ⁻¹ = -m x`, where `x ^ 2 - 1 = m x`. -/
private theorem rankTwoDatum_conditions {x : ℝ} (hx : x ≠ 0) {m : ℕ} (hm : x ^ 2 - 1 = m * x)
    {h : ℝ} {N : ℕ} (hN : 0 < N) (hθN : (rankTwoDatum x h).twists 1 ^ N = 1)
    (hθ : (rankTwoDatum x h).twists 1 + ((rankTwoDatum x h).twists 1)⁻¹ = -(m * x)) :
    (∃ N, 0 < N ∧ (rankTwoDatum x h).CoreConditions N) ∧
      ∃ n : Fin 2 → Fin 2 → Fin 2 → ℕ,
        (∀ i j k, (rankTwoDatum x h).S.verlinde 0 i j k = n i j k) ∧
          (rankTwoDatum x h).SourceBalancing n := by
  have hθ0 : (rankTwoDatum x h).twists 1 ≠ 0 := by
    rw [rankTwoDatum_twists_one]
    exact exp_ne_zero _
  set θ := (rankTwoDatum x h).twists 1 with hθdef
  have hmC : (x : ℂ) ^ 2 - 1 = m * x := by exact_mod_cast hm
  have hm' : ((x : ℂ) ^ 2 - 1) / x = m := by
    rw [hmC, mul_div_cancel_right₀ _ (ofReal_ne_zero.2 hx)]
  have hθq : θ ^ 2 - -(m * x : ℂ) * θ + 1 = 0 :=
    TauCeti.sq_sub_mul_add_one_eq_zero_iff.2 ⟨hθ0, hθ.symm⟩
  refine ⟨⟨N, hN, rankTwoDatum_coreConditions hx hθN (by linear_combination hθq + θ * hmC)⟩,
    ![![![1, 0], ![0, 1]], ![![0, 1], ![1, m]]], fun i j k => ?_,
    (NumericalInput.sourceBalancing_iff _ _).2 fun i j => ?_⟩
  · rw [rankTwoDatum_S, verlinde_rankTwo hx]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [hm']
  · rw [rankTwoDatum_twists, ← rankTwoDatum_twists_one x h, ← hθdef]
    fin_cases i <;> fin_cases j
    · simp
    · simp [hθ0]
    · simp [hθ0]
    · simp [Fin.sum_univ_two, hθ0]
      linear_combination -hθq

/-! ### The classification -/

/-- Under the core conditions in rank two, `S = !![1, x; x, -1]` for a real dimension `x ≠ 0`, and
the duality is trivial. -/
private theorem exists_S_eq_and_dual_eq {a : NumericalInput 2} {N : ℕ} (ha : a.CoreConditions N) :
    ∃ x : ℝ, x ≠ 0 ∧ a.S = !![1, (x : ℂ); x, -1] ∧ a.dual = 1 := by
  set x := (a.S 0 1).re
  have hx : (x : ℂ) = a.S 0 1 := by
    simpa only [NumericalInput.dimensions_apply] using ha.ofReal_re_dimensions 1
  have hx0 : (x : ℂ) ≠ 0 := by
    simpa only [hx, NumericalInput.dimensions_apply] using ha.dimensions_ne_zero 1
  have hS10 : a.S 1 0 = x := by rw [← ha.isSymm.apply 1 0, hx]
  -- unitarity of `S` in the entry `(0, 1)` forces `S 1 1 = -1`
  have h01 : (x : ℂ) * (1 + star (a.S 1 1)) = 0 := by
    have := congr_fun₂ ha.mul_conjTranspose 0 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha.S_zero_zero, hS10, ← hx] at this
    rw [Complex.star_def]
    linear_combination this
  have h11 : a.S 1 1 = -1 := by
    have := eq_neg_of_add_eq_zero_right ((mul_eq_zero.1 h01).resolve_left hx0)
    simpa using congrArg star this
  refine ⟨x, ofReal_ne_zero.1 hx0, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j
    · simpa using ha.S_zero_zero
    · simpa using hx.symm
    · simpa using hS10
    · simpa using h11
  · ext i
    fin_cases i
    · simpa using ha.dual_zero
    · have : a.dual 1 ≠ 0 := fun h => by
        simpa using ha.involutive_dual.injective (h.trans ha.dual_zero.symm)
      simpa [Fin.ext_iff] using (Fin.eq_one_of_ne_zero _ this)

/-- Under the rank-two conditions, the input is `rankTwoDatum x h` for a real `x ≠ 0`, where the
twist `θ = exp (2πih)` is nonzero with `θ + θ⁻¹ = -m x` and `x ^ 2 - 1 = m x` for a natural number
`m ≤ 1`. -/
private theorem exists_eq_rankTwoDatum {a : NumericalInput 2} {N : ℕ} (hN : 0 < N)
    (ha : a.CoreConditions N) {n : Fin 2 → Fin 2 → Fin 2 → ℕ}
    (hn : ∀ i j k, a.S.verlinde 0 i j k = n i j k) (hb : a.SourceBalancing n) :
    ∃ x : ℝ, x ≠ 0 ∧ ∃ m : ℕ, m ≤ 1 ∧ x ^ 2 - 1 = m * x ∧ a.twists 1 ≠ 0 ∧
      a.twists 1 + (a.twists 1)⁻¹ = -(m * x) ∧
      ∀ h : ℝ, a.twists 1 = (rankTwoDatum x h).twists 1 → a = rankTwoDatum x h := by
  obtain ⟨x, hx0, hS, hdual⟩ := exists_S_eq_and_dual_eq ha
  have hx : a.S 0 1 = x := by simp [hS]
  have h11 : a.S 1 1 = -1 := by simp [hS]
  -- the Verlinde coefficients `N₁₁⁰ = 1` and `N₁₁¹ = (x ^ 2 - 1) / x`
  have hn0 : (n 1 1 0 : ℂ) = 1 := by
    rw [← hn, hS, verlinde_rankTwo hx0]
    simp
  have hm : (x : ℂ) ^ 2 - 1 = n 1 1 1 * x := by
    rw [← hn, hS, verlinde_rankTwo hx0]
    simp only [Fin.isValue, cons_val_one, cons_val_zero]
    field_simp
  have hθN : a.twists 1 ^ N = 1 := ha.twists_pow 1
  have hθ0 : a.twists 1 ≠ 0 := fun h => by simp [h, hN.ne'] at hθN
  -- the balancing identity at `(1, 1)`
  have hb11 := (NumericalInput.sourceBalancing_iff _ _).1 hb 1 1
  simp only [Fin.sum_univ_two, h11, NumericalInput.dimensions_apply, ha.twists_zero, ha.S_zero_zero,
    hx, hn0, div_one, one_mul, mul_one] at hb11
  rw [mul_self_div_self] at hb11
  have hQ : a.twists 1 ^ 2 + (n 1 1 1 * x : ℂ) * a.twists 1 + 1 = 0 := by linear_combination -hb11
  -- `θ + θ⁻¹ = -m x` is a root of `X ^ 2 + m ^ 2 X - m ^ 2`
  have ht : a.twists 1 + (a.twists 1)⁻¹ = -(n 1 1 1 * x) := by
    field_simp
    linear_combination hQ
  have hm1 : n 1 1 1 ≤ 1 := by
    refine le_one_of_root_of_pow_eq_one hθN hN.ne' ?_
    rw [ht]
    linear_combination (n 1 1 1 : ℂ) ^ 2 * hm
  refine ⟨x, hx0, n 1 1 1, hm1, by exact_mod_cast hm, hθ0, ht, fun h hh => ?_⟩
  ext i j
  · rw [hS, rankTwoDatum_S]
  · fin_cases i
    · simp [ha.twists_zero]
    · exact hh
  · simp [hdual]

/-- If the twist `θ` of `a` has the same `θ + θ⁻¹` as that of `rankTwoDatum x h`, then under the
conclusion of `exists_eq_rankTwoDatum` the input is `rankTwoDatum x h` or
`rankTwoDatum x (1 - h)`. -/
private theorem eq_rankTwoDatum_or {a : NumericalInput 2} {x : ℝ} {c : ℂ} {h : ℝ}
    (heq : ∀ h : ℝ, a.twists 1 = (rankTwoDatum x h).twists 1 → a = rankTwoDatum x h)
    (hθ0 : a.twists 1 ≠ 0) (ht : a.twists 1 + (a.twists 1)⁻¹ = c)
    (hz : (rankTwoDatum x h).twists 1 + ((rankTwoDatum x h).twists 1)⁻¹ = c) :
    a = rankTwoDatum x h ∨ a = rankTwoDatum x (1 - h) := by
  have hz0 : (rankTwoDatum x h).twists 1 ≠ 0 := by
    rw [rankTwoDatum_twists_one]
    exact exp_ne_zero _
  rcases (TauCeti.add_inv_eq_add_inv_iff hz0 hθ0).1 (ht.trans hz.symm) with hθ | hθ
  · exact .inl (heq h hθ)
  · exact .inr (heq (1 - h) (hθ.trans (rankTwoDatum_one_sub_twists_one x h).symm))

/-! ### The eight twists -/

/-- The twist `θ = i` of `1/4` has `θ + θ⁻¹ = 0`, written as `-(0 * x)`. -/
private theorem twists_one_fourth_add_inv (d : ℂ) (x : ℝ) :
    (rankTwoDatum d (1 / 4)).twists 1 + ((rankTwoDatum d (1 / 4)).twists 1)⁻¹ =
      -(((0 : ℕ) : ℂ) * x) := by
  rw [rankTwoDatum_twists_one_add_inv, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
    Real.cos_pi_div_two]
  simp

/-- The twist `θ` of `2/5` has `θ + θ⁻¹ = 2 cos (4π/5) = -φ`, for the golden ratio `φ`. -/
private theorem twists_two_fifths_add_inv (d : ℂ) :
    (rankTwoDatum d (2 / 5)).twists 1 + ((rankTwoDatum d (2 / 5)).twists 1)⁻¹ =
      -(((1 : ℕ) : ℂ) * Real.goldenRatio) := by
  rw [rankTwoDatum_twists_one_add_inv, show 2 * Real.pi * (2 / 5) = 4 * Real.pi / 5 by ring,
    Nat.cast_one, one_mul]
  exact_mod_cast two_mul_cos_four_pi_div_five_eq_neg_goldenRatio

/-- The twist `θ` of `1/5` has `θ + θ⁻¹ = 2 cos (2π/5) = -ψ`, for the conjugate `ψ` of the golden
ratio. -/
private theorem twists_one_fifth_add_inv (d : ℂ) :
    (rankTwoDatum d (1 / 5)).twists 1 + ((rankTwoDatum d (1 / 5)).twists 1)⁻¹ =
      -(((1 : ℕ) : ℂ) * Real.goldenConj) := by
  rw [rankTwoDatum_twists_one_add_inv, show 2 * Real.pi * (1 / 5) = 2 * Real.pi / 5 by ring,
    Nat.cast_one, one_mul]
  exact_mod_cast two_mul_cos_two_pi_div_five_eq_neg_goldenConj

/-! ### The classification -/

/-- Each of the eight data satisfies the rank-two conditions. -/
private theorem conditions_of_mem {a : NumericalInput 2} (ha : a ∈ rankTwoMembers) :
    (∃ N, 0 < N ∧ a.CoreConditions N) ∧ ∃ n : Fin 2 → Fin 2 → Fin 2 → ℕ,
      (∀ i j k, a.S.verlinde 0 i j k = n i j k) ∧ a.SourceBalancing n := by
  -- the same conditions for the inverse twist, of `1 - h`
  have hinv {x : ℝ} (hx : x ≠ 0) {m : ℕ} (hm : x ^ 2 - 1 = m * x) {h : ℝ} {N : ℕ} (hN : 0 < N)
      (hθN : (rankTwoDatum x h).twists 1 ^ N = 1)
      (hθ : (rankTwoDatum x h).twists 1 + ((rankTwoDatum x h).twists 1)⁻¹ = -(m * x)) :=
    rankTwoDatum_conditions (h := 1 - h) hx hm hN
      (by rw [rankTwoDatum_one_sub_twists_one, inv_pow, hθN, inv_one])
      (by rw [rankTwoDatum_one_sub_twists_one, inv_inv, add_comm]; exact hθ)
  have hN4 (d : ℂ) : (rankTwoDatum d (1 / 4)).twists 1 ^ 4 = 1 := by
    simpa using rankTwoDatum_twists_one_pow_eq_one d 1 four_ne_zero
  have hN2 (d : ℂ) : (rankTwoDatum d (2 / 5)).twists 1 ^ 5 = 1 := by
    simpa using rankTwoDatum_twists_one_pow_eq_one d 2 (by norm_num : 5 ≠ 0)
  have hN1 (d : ℂ) : (rankTwoDatum d (1 / 5)).twists 1 ^ 5 = 1 := by
    simpa using rankTwoDatum_twists_one_pow_eq_one d 1 (by norm_num : 5 ≠ 0)
  have hφ : Real.goldenRatio ^ 2 - 1 = ((1 : ℕ) : ℝ) * Real.goldenRatio := by
    rw [Real.goldenRatio_sq]; push_cast; ring
  have hψ : Real.goldenConj ^ 2 - 1 = ((1 : ℕ) : ℝ) * Real.goldenConj := by
    rw [Real.goldenConj_sq]; push_cast; ring
  have hm1 : ((-1 : ℝ) : ℂ) = -1 := by simp
  rw [mem_rankTwoMembers_iff, ← ofReal_goldenRatio, ← ofReal_goldenConj] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← ofReal_one]
    exact rankTwoDatum_conditions one_ne_zero (by norm_num) (by norm_num) (hN4 _)
      (twists_one_fourth_add_inv _ 1)
  · rw [← ofReal_one, show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num]
    exact hinv one_ne_zero (by norm_num) (by norm_num) (hN4 _) (twists_one_fourth_add_inv _ 1)
  · exact rankTwoDatum_conditions Real.goldenRatio_ne_zero hφ (by norm_num) (hN2 _)
      (twists_two_fifths_add_inv _)
  · rw [show (3 / 5 : ℝ) = 1 - 2 / 5 by norm_num]
    exact hinv Real.goldenRatio_ne_zero hφ (by norm_num) (hN2 _) (twists_two_fifths_add_inv _)
  · exact rankTwoDatum_conditions Real.goldenConj_ne_zero hψ (by norm_num) (hN1 _)
      (twists_one_fifth_add_inv _)
  · rw [show (4 / 5 : ℝ) = 1 - 1 / 5 by norm_num]
    exact hinv Real.goldenConj_ne_zero hψ (by norm_num) (hN1 _) (twists_one_fifth_add_inv _)
  · rw [← hm1]
    exact rankTwoDatum_conditions (x := -1) (by norm_num) (by norm_num) (by norm_num) (hN4 _)
      (twists_one_fourth_add_inv _ (-1))
  · rw [← hm1, show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num]
    exact hinv (x := -1) (by norm_num) (by norm_num) (by norm_num) (hN4 _)
      (twists_one_fourth_add_inv _ (-1))

/-- The rank-two conditions single out one of the eight data. -/
private theorem mem_of_conditions {a : NumericalInput 2} {N : ℕ} (hN : 0 < N)
    (ha : a.CoreConditions N) {n : Fin 2 → Fin 2 → Fin 2 → ℕ}
    (hn : ∀ i j k, a.S.verlinde 0 i j k = n i j k) (hb : a.SourceBalancing n) :
    a ∈ rankTwoMembers := by
  obtain ⟨x, hx0, m, hm1, hm, hθ0, ht, heq⟩ := exists_eq_rankTwoDatum hN ha hn hb
  rw [mem_rankTwoMembers_iff, ← ofReal_goldenRatio, ← ofReal_goldenConj]
  interval_cases m
  · -- `m = 0`: `x = ±1` and `θ = ±i`
    have hx : x = 1 ∨ x = -1 := by
      have : (x - 1) * (x + 1) = 0 := by linear_combination hm
      rcases mul_eq_zero.1 this with h | h
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    rcases eq_rankTwoDatum_or heq hθ0 ht (twists_one_fourth_add_inv x x) with rfl | rfl <;>
      rcases hx with rfl | rfl <;> norm_num
  · -- `m = 1`: `x` is the golden ratio or its conjugate, the roots of `X ^ 2 - X - 1`
    have hx : x = Real.goldenRatio ∨ x = Real.goldenConj := by
      have : (x - Real.goldenRatio) * (x - Real.goldenConj) = 0 := by
        linear_combination
          hm + Real.goldenRatio_mul_goldenConj - x * Real.goldenRatio_add_goldenConj
      rcases mul_eq_zero.1 this with h | h
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    rcases hx with rfl | rfl
    · rcases eq_rankTwoDatum_or heq hθ0 ht (twists_two_fifths_add_inv _) with rfl | rfl <;>
        norm_num
    · rcases eq_rankTwoDatum_or heq hθ0 ht (twists_one_fifth_add_inv _) with rfl | rfl <;>
        norm_num

/-- **Rank-two classification.** A rank-two numerical input is one of the eight data of
`rankTwoMembers` if and only if it satisfies the core conditions for some `N > 0` (so that the
twists are `N`-th roots of unity), its Verlinde coefficients are natural numbers `n`, and it
satisfies the inverse-twist balancing identity for `n`. -/
theorem mem_rankTwoMembers_iff_exists_coreConditions (a : NumericalInput 2) :
    a ∈ rankTwoMembers ↔ (∃ N, 0 < N ∧ a.CoreConditions N) ∧
      ∃ n : Fin 2 → Fin 2 → Fin 2 → ℕ,
        (∀ i j k, a.S.verlinde 0 i j k = n i j k) ∧ a.SourceBalancing n :=
  ⟨conditions_of_mem, fun ⟨⟨_, hN, ha⟩, _, hn, hb⟩ => mem_of_conditions hN ha hn hb⟩

end TauCeti.ModularData
