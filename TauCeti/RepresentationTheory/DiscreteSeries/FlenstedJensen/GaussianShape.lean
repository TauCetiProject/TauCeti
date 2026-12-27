/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen

import TauCeti.Analysis.Matrix.Exponential.Unitary.GroupOf
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.ReducedExponential.PrincipalMinorProd
import TauCeti.Analysis.Matrix.UnitaryGroup.PrincipalMinor.Decay
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.ReducedExponential
import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Splitting
import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Bounds
import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Order
import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact.NormSq

/-!
# The Gaussian shape of Flensted-Jensen's function near the identity

Let `l = 2λ` be a doubled Harish-Chandra parameter for the signature `ε` on `n` indices, with
distinct entries of one parity and `|l i| ≤ L`, let `Λ` be its lowest `K`-type and `c_λ`
Flensted-Jensen's function. For `g ∈ U(ε)` close to the identity, `c_λ(g)` is the character value
`exp (∑ i, Λ i * (log g) i i)` times a real number `ϱ ∈ [0, 1]`, up to a small relative and a small
absolute error. Precisely, if `T ≥ n ^ 2` and `T ≥ n ^ 2 * log (n + L + 1)`, and if
`‖g - 1‖ ≤ δ` in the Frobenius norm with `δ * T ≤ 10 ^ (-12)`, then

`‖c_λ(g) / exp (tr (Λ log g)) - ϱ‖ ≤ ϱ / 10 + exp (-100 * T)`.

One can take `ϱ = exp (-q(log g) / 4)` with the quadratic form
`q(X) = ∑ i j, |w i - w j| * ‖X i j‖ ^ 2` of the weight `w = λ + ρ`.

The proof writes `c_λ(g)` as a mean over the maximal compact subgroup `K`, evaluated at the reduced
exponential of `Z = log g`. There the integrand is `|m_Λ(k)| ^ 2 * exp (tr (Λ Z)) * ϱ * exp E` with
an error `E` that is at most a multiple of `δ * (q(Z) + q(k) + n ^ 2)`. Where `q(Z) + q(k)` is at
most a multiple of `T` this is small; elsewhere `|m_Λ(k)| ^ 2 * ϱ` is itself exponentially small.
The mean of `|m_Λ| ^ 2`, by which the integral is divided, is at least `exp (-3 * T)`.

## Main results

* `TauCeti.DiscreteSeries.exists_norm_flenstedJensen_div_exp_trace_log_sub_le`: the estimate.

## References

* P. Nelson, A. Venkatesh, *The orbit method and analysis of automorphic forms*, Acta Math. 226
  (2021), for coherent states and the asymptotics of matrix coefficients near the identity.
* M. Flensted-Jensen, *Discrete series for semisimple symmetric spaces*, Ann. of Math. 111 (1980),
  253–311.
* B. Sun, *Matrix coefficients of cohomologically induced representations*, Compositio Math. 143
  (2007), for the integral formula.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): the statement and the strategy follow
  `New.DiscreteSeries.exists_norm_dsCoeff_div_cexp_sub_le` in
  `src/New/Appendix/DiscreteSeries/GaussianShape.lean`.
-/

public section

open scoped ComplexConjugate Matrix.Norms.Frobenius
open Matrix MeasureTheory TauCeti.Fock

namespace TauCeti.DiscreteSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {l : ι → ℤ}

/-- The denominator of Flensted-Jensen's integral at the reduced exponential of `Z`, for `k` in the
maximal compact subgroup: it is the exponential of `-tr (w Z) + q(Z) / 4 + R`, where `w = λ + ρ` and
`q(X) = ∑ i j, |w i - w j| * ‖X i j‖ ^ 2`, with `‖R‖ ≤ 10⁵ η (q(Z) + q(k))`. -/
private theorem exists_principalMinorProd_neg_paramAddRho_eq_exp (hl : l.Injective)
    {Z : Matrix ι ι ℂ}
    (hZ : Zᴴ * diagonal (fun i ↦ (ε i : ℂ)) + diagonal (fun i ↦ (ε i : ℂ)) * Z = 0)
    {η : ℝ} (hη : η ≤ 1 / 20) (hZη : ‖Z‖ ≤ η) (k : maxCompact ε) :
    ∃ R : ℂ, (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * Z.reducedExp ε l *
        ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l) =
          Complex.exp (-(diagonal (fun i ↦ (paramAddRho l i : ℂ)) * Z).trace +
            (((∑ i, ∑ j, (|paramAddRho l i - paramAddRho l j| : ℝ) * ‖Z i j‖ ^ 2) / 4 : ℝ) : ℂ)
              + R) ∧
      ‖R‖ ≤ 10 ^ 5 * η * ((∑ i, ∑ j, (|paramAddRho l i - paramAddRho l j| : ℝ) * ‖Z i j‖ ^ 2) +
        ∑ i, ∑ j, (|paramAddRho l i - paramAddRho l j| : ℝ) *
          ‖((k : GL ι ℂ) : Matrix ι ι ℂ) i j‖ ^ 2) := by
  obtain ⟨hk, hkε⟩ :=
    mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property
  have h := exists_principalMinorProd_conjTranspose_mul_reducedExp_mul_eq_exp hl
    (v := -paramAddRho l) (fun i j hij ↦ (paramAddRho_lt_iff l i j).1 (neg_lt_neg_iff.1 hij))
    hZ hη hZη hk (compactPart_eq_self_iff_mem_blockDiagonalSubalgebra.2 hkε)
  have habs (i j : ι) : (|((-paramAddRho l) i : ℤ) - ((-paramAddRho l) j : ℤ)| : ℝ) =
      |(paramAddRho l i : ℝ) - paramAddRho l j| := by
    rw [Pi.neg_apply, Pi.neg_apply, Int.cast_neg, Int.cast_neg, neg_sub_neg, abs_sub_comm]
  have htr : (diagonal (fun i ↦ (((-paramAddRho l) i : ℤ) : ℂ)) * Z).trace =
      -(diagonal (fun i ↦ (paramAddRho l i : ℂ)) * Z).trace := by
    simp [trace, diagonal_mul]
  simpa only [habs, htr, star_eq_conjTranspose] using h

/-- The elementary estimate behind the Gaussian shape. Let `x ≤ exp (-a / 2)` be nonnegative and let
`‖E‖ ≤ 2 δ s + 2 · 10⁵ δ (q + a + 2 s)`, with `s ≤ T`, `1 ≤ T` and `δ T ≤ 10⁻¹²`. Then `x ϱ`,
where `ϱ = exp (-q / 4)`, is changed by the factor `exp E` by at most `x ϱ / 10 + exp (-103 T)`. -/
private theorem mul_exp_mul_norm_exp_sub_one_le {x a q s δ T : ℝ} {E : ℂ} (hx0 : 0 ≤ x)
    (hxa : x ≤ Real.exp (-a / 2)) (ha : 0 ≤ a) (hq : 0 ≤ q) (hsT : s ≤ T)
    (hT : 1 ≤ T) (hδ : 0 ≤ δ) (hδT : δ * T ≤ 10 ^ (-12 : ℤ))
    (hE : ‖E‖ ≤ 2 * δ * s + 2 * 10 ^ 5 * δ * (q + a + 2 * s)) :
    x * Real.exp (-q / 4) * ‖Complex.exp E - 1‖ ≤
      x * (Real.exp (-q / 4) / 10) + Real.exp (-(103 * T)) := by
  norm_num at hδT
  have hδs : δ * s ≤ 1 / 1000000000000 := (mul_le_mul_of_nonneg_left hsT hδ).trans hδT
  rcases le_total (q + a) (1000 * T) with h | h
  · -- The exponent is small.
    have h1 : δ * (q + a) ≤ 1000 * (δ * T) :=
      (mul_le_mul_of_nonneg_left h hδ).trans_eq (by ring)
    have hE' : ‖E‖ ≤ 1 / 20 := by linarith
    have h2 : ‖Complex.exp E - 1‖ ≤ 1 / 10 :=
      (Complex.norm_exp_sub_one_le (hE'.trans (by norm_num))).trans (by linarith)
    calc x * Real.exp (-q / 4) * ‖Complex.exp E - 1‖ ≤ x * Real.exp (-q / 4) * (1 / 10) := by gcongr
      _ ≤ _ := by
        have := Real.exp_nonneg (-(103 * T))
        linarith
  · -- The factor `x * exp (-q / 4)` is small.
    have hδ1 : δ ≤ 1 / 1000000000000 := (le_mul_of_one_le_right hδ hT).trans hδT
    have h1 : δ * (q + a) ≤ 1 / 1000000000000 * (q + a) := by gcongr
    have hE' : ‖E‖ ≤ 1 + (q + a) / 16 := by linarith
    have h2 : ‖Complex.exp E - 1‖ ≤ Real.exp 1 * Real.exp (1 + (q + a) / 16) := by
      have h3 : ‖Complex.exp E‖ ≤ Real.exp (1 + (q + a) / 16) :=
        (Complex.norm_exp_le_exp_norm E).trans (Real.exp_le_exp.2 hE')
      have h4 : 1 ≤ Real.exp (1 + (q + a) / 16) := Real.one_le_exp (by positivity)
      have h5 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc ‖Complex.exp E - 1‖ ≤ ‖Complex.exp E‖ + 1 := by simpa using norm_sub_le (Complex.exp E) 1
        _ ≤ 2 * Real.exp (1 + (q + a) / 16) := by linarith
        _ ≤ _ := by gcongr
    calc x * Real.exp (-q / 4) * ‖Complex.exp E - 1‖
        ≤ Real.exp (-a / 2) * Real.exp (-q / 4) *
            (Real.exp 1 * Real.exp (1 + (q + a) / 16)) := by gcongr
      _ = Real.exp (-a / 2 + -q / 4 + (1 + (1 + (q + a) / 16))) := by simp only [Real.exp_add]
      _ ≤ Real.exp (-(103 * T)) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The integrand of Flensted-Jensen's integral at the reduced exponential of a small `Z` in the Lie
algebra of `U(ε)`, divided by `exp (tr (Λ Z))`, is close to `|m_Λ(k)| ^ 2 * ϱ` for
`ϱ = exp (-q(Z) / 4)`. -/
private theorem norm_integrand_div_exp_sub_le (hl : l.Injective) {Z : Matrix ι ι ℂ}
    (hZ : Zᴴ * diagonal (fun i ↦ (ε i : ℂ)) + diagonal (fun i ↦ (ε i : ℂ)) * Z = 0)
    {δ T : ℝ} (hδ : 0 ≤ δ) (hT : 1 ≤ T) (hTn : (Fintype.card ι : ℝ) ^ 2 ≤ T)
    (hδT : δ * T ≤ 10 ^ (-12 : ℤ)) (hZδ : ‖Z‖ ≤ 2 * δ) (k : maxCompact ε) :
    ‖(1 * ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
          conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
          (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * Z.reducedExp ε l *
            ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l) /
          Complex.exp (diagonal (fun i ↦ (lowestKType ε l i : ℂ)) * Z).trace -
        ((‖((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)‖ ^ 2 : ℝ) : ℂ) *
          (Real.exp (-(∑ i, ∑ j, (|paramAddRho l i - paramAddRho l j| : ℝ) * ‖Z i j‖ ^ 2) / 4) :
            ℂ)‖ ≤
      ‖((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)‖ ^ 2 *
          (Real.exp (-(∑ i, ∑ j, (|paramAddRho l i - paramAddRho l j| : ℝ) * ‖Z i j‖ ^ 2) / 4) /
            10) + Real.exp (-(103 * T)) := by
  have hk := (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property).1
  have hδ20 : 2 * δ ≤ 1 / 20 := by
    have := (le_mul_of_one_le_right hδ hT).trans hδT
    norm_num at this
    linarith
  obtain ⟨R, hR, hRle⟩ := exists_principalMinorProd_neg_paramAddRho_eq_exp hl hZ hδ20 hZδ k
  have hqk := sum_abs_sub_paramAddRho_mul_norm_sq_le ε l ((k : GL ι ℂ) : Matrix ι ι ℂ)
  have htr := norm_trace_diagonal_paramAddRho_sub_lowestKType_le ε l Z
  have hm := norm_principalMinorProd_sq_le_exp_of_mem_unitaryGroup hk (lowestKType ε l)
  rw [frobenius_norm_sq_of_mem_unitaryGroup _ hk] at hqk
  rw [hR, Matrix.one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set m := ‖((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)‖ ^ 2
  set q := ∑ i, ∑ j, (|paramAddRho l i - paramAddRho l j| : ℝ) * ‖Z i j‖ ^ 2
  set a := ∑ i, ∑ j, (|lowestKType ε l i - lowestKType ε l j| : ℝ) *
    ‖((k : GL ι ℂ) : Matrix ι ι ℂ) i j‖ ^ 2
  set t := (diagonal (fun i ↦ (paramAddRho l i : ℂ)) * Z).trace
  set t' := (diagonal (fun i ↦ (lowestKType ε l i : ℂ)) * Z).trace
  -- The quotient is `m * ϱ * exp E` with `E = t - t' - R`.
  have heq : (m : ℂ) / Complex.exp (-t + ((q / 4 : ℝ) : ℂ) + R) / Complex.exp t' -
      (m : ℂ) * (Real.exp (-q / 4) : ℂ) =
        ((m * Real.exp (-q / 4) : ℝ) : ℂ) * (Complex.exp (t - t' - R) - 1) := by
    have h : Complex.exp (t - t' - R) * Complex.exp ((-q / 4 : ℝ) : ℂ) =
        (Complex.exp (-t + ((q / 4 : ℝ) : ℂ) + R))⁻¹ * (Complex.exp t')⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← h]
    push_cast
    ring
  have hE : ‖t - t' - R‖ ≤ 2 * δ * (Fintype.card ι : ℝ) ^ 2 +
      2 * 10 ^ 5 * δ * (q + a + 2 * (Fintype.card ι : ℝ) ^ 2) := by
    calc ‖t - t' - R‖ ≤ (Fintype.card ι : ℝ) ^ 2 * (2 * δ) +
          10 ^ 5 * (2 * δ) * (q + (a + 2 * (Fintype.card ι : ℝ) * Fintype.card ι)) := by
          grw [norm_sub_le, htr, hZδ, hRle, hqk]
      _ = _ := by ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_exp_mul_norm_exp_sub_one_le (by positivity) hm (by positivity) (by positivity)
    hTn hT hδ hδT hE

/-- The integrand of Flensted-Jensen's integral at the reduced exponential of a small `Z` in the Lie
algebra of `U(ε)` is integrable on the maximal compact subgroup. -/
private theorem integrable_integrand_reducedExp (hl : l.Injective) {Z : Matrix ι ι ℂ}
    (hZ : Zᴴ * diagonal (fun i ↦ (ε i : ℂ)) + diagonal (fun i ↦ (ε i : ℂ)) * Z = 0)
    (hZ20 : ‖Z‖ ≤ 1 / 20) :
    Integrable (fun k : maxCompact ε ↦
      (1 * ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
        conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
        (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * Z.reducedExp ε l *
          ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l))
      (haarProb (maxCompact ε)) := by
  have hdet : IsUnit (Z.reducedExp ε l) := by
    rw [isUnit_iff_isUnit_det, det_reducedExp]
    exact NormedSpace.isUnit_exp _
  obtain ⟨u, hu⟩ := hdet
  refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
  simp only [Matrix.one_mul]
  refine ((continuous_principalMinorProd_maxCompact ε _).mul
    (Complex.continuous_conj.comp (continuous_principalMinorProd_maxCompact ε _))).div ?_
    fun k ↦ ?_
  · have h : Continuous fun k : maxCompact ε ↦ star (k : GL ι ℂ) * u * (k : GL ι ℂ) :=
      ((continuous_star.comp continuous_subtypeVal).mul continuous_const).mul continuous_subtypeVal
    simpa [Function.comp_def, hu] using
      (Matrix.continuous_principalMinorProd (-paramAddRho l)).comp h
  · obtain ⟨R, hR, -⟩ := exists_principalMinorProd_neg_paramAddRho_eq_exp hl hZ le_rfl hZ20 k
    rw [hR]
    exact Complex.exp_ne_zero _

/-- The mean of `|m_Λ| ^ 2` over the maximal compact subgroup is at least `exp (-3 * T)`, if
`|l i| ≤ L`, `T ≥ n ^ 2 * log (n + L + 1)` and there is at least one index. -/
private theorem exp_neg_three_mul_le_kTypeNormSq [Nonempty ι] (ε : ι → ℤˣ) {L T : ℝ}
    (hL : ∀ i, |(l i : ℝ)| ≤ L)
    (hT : (Fintype.card ι : ℝ) ^ 2 * Real.log (Fintype.card ι + L + 1) ≤ T) :
    Real.exp (-(3 * T)) ≤ kTypeNormSq ε (lowestKType ε l) := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL (Classical.arbitrary ι))
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  -- The weight is at most `M = ⌊L⌋ + 2 n` in absolute value.
  have hM (i : ι) : |lowestKType ε l i| ≤ ((⌊L⌋₊ + 2 * Fintype.card ι : ℕ) : ℤ) := by
    have h1 : (l i).natAbs ≤ ⌊L⌋₊ := Nat.le_floor (by simpa [Nat.cast_natAbs] using hL i)
    have h2 := abs_lowestKType_le_abs_add ε l i
    rw [Int.abs_eq_natAbs (l i)] at h2
    push_cast
    omega
  refine le_trans ?_ (inv_two_mul_card_mul_add_one_pow_le_kTypeNormSq ε hM)
  rw [Real.exp_neg]
  gcongr
  -- The base is at most `(n + L + 1) ^ 3`.
  have hbase : 2 * (Fintype.card ι : ℝ) * ((⌊L⌋₊ + 2 * Fintype.card ι : ℕ) : ℝ) + 1 ≤
      (Fintype.card ι + L + 1) ^ 3 := by
    have hfl := Nat.floor_le hL0
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hfl (by positivity : 0 ≤ 2 * (Fintype.card ι : ℝ)),
      mul_nonneg (by positivity : 0 ≤ (Fintype.card ι : ℝ)) hL0, sq_nonneg L,
      pow_nonneg hL0 3, mul_nonneg (sq_nonneg L) (by positivity : 0 ≤ (Fintype.card ι : ℝ)),
      mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) hL0,
      mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) (sub_nonneg.2 hn)]
  calc (2 * (Fintype.card ι : ℝ) * ((⌊L⌋₊ + 2 * Fintype.card ι : ℕ) : ℝ) + 1) ^
        Fintype.card ι ^ 2 ≤ ((Fintype.card ι + L + 1) ^ 3) ^ Fintype.card ι ^ 2 := by gcongr
    _ = Real.exp (3 * ((Fintype.card ι : ℝ) ^ 2 * Real.log (Fintype.card ι + L + 1))) := by
      rw [← pow_mul, ← Real.exp_log (by positivity : 0 < (Fintype.card ι + L + 1 : ℝ)),
        ← Real.exp_natCast_mul, Real.log_exp]
      push_cast
      ring_nf
    _ ≤ Real.exp (3 * T) := by gcongr

/-- For `g ∈ U(ε)` with `‖g - 1‖ ≤ 1 / 40`, Flensted-Jensen's function at `g` is its integral at the
reduced exponential of `log g`, and `log g` lies in the Lie algebra of `U(ε)`. -/
private theorem flenstedJensen_eq_reducedExp_log (hl : l.Injective)
    (hpar : ∀ a b, Even (l a - l b)) {g : unitaryGroup ε}
    (hg : ‖((g : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ ≤ 1 / 40) :
    flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ) = flenstedJensenIntegral ε l 1
        ((NormedSpace.log ((g : GL ι ℂ) : Matrix ι ι ℂ)).reducedExp ε l) ∧
      (NormedSpace.log ((g : GL ι ℂ) : Matrix ι ι ℂ))ᴴ * diagonal (fun i ↦ (ε i : ℂ)) +
        diagonal (fun i ↦ (ε i : ℂ)) * NormedSpace.log ((g : GL ι ℂ) : Matrix ι ι ℂ) = 0 ∧
      ‖NormedSpace.log ((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ≤
        2 * ‖((g : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ := by
  have hg2 : ‖((g : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ < 2⁻¹ := hg.trans_lt (by norm_num)
  have hg1 : ‖((g : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ < 1 := hg2.trans (by norm_num)
  have hnorm : ‖NormedSpace.log ((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ≤
      2 * ‖((g : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ := by
    simpa only [coe_logU] using norm_logU_le g hg2
  refine ⟨?_, ?_, hnorm⟩
  · have hexp : NormedSpace.exp (NormedSpace.log ((g : GL ι ℂ) : Matrix ι ι ℂ)) =
        ((g : GL ι ℂ) : Matrix ι ι ℂ) :=
      NormedSpace.exp_log_of_norm_sub_one_lt_one hg1
    rw [flenstedJensenIntegral_one_reducedExp hl hpar (hnorm.trans (by linarith)), hexp]
    simpa using flenstedJensen_eq_flenstedJensenIntegral hl hpar
      (isStrictlyAccretive_inv_compactPart_mul_coe g) (one_mem _)
      (by simpa using isStrictlyAccretive_of_frobenius_norm_sub_one_lt hg1)
  · have h := mem_unitaryLieAlgebraOf_iff.1 (log_mem_unitaryLieAlgebraOf g hg2)
    rw [← signMatrix_eq_diagonal, h, neg_add_cancel]

/-- **The Gaussian shape of Flensted-Jensen's function.** Let the entries of the doubled parameter
`l = 2λ` be distinct and of one parity, as they are for a parameter with large gap
(`TauCeti.DiscreteSeries.HasGap`), with `|l i| ≤ L` for all `i`. Let `n ≥ 1` be the number of
indices, and let `T ≥ n ^ 2`, `T ≥ n ^ 2 * log (n + L + 1)` and `δ * T ≤ 10 ^ (-12)`. If `g ∈ U(ε)`
satisfies `‖g - 1‖ ≤ δ` in the Frobenius norm, then there is a real number `ϱ ∈ [0, 1]` with
`‖c_λ(g) / exp (tr (Λ log g)) - ϱ‖ ≤ ϱ / 10 + exp (-100 * T)`, where `Λ` is the lowest `K`-type of
`l`. -/
theorem exists_norm_flenstedJensen_div_exp_trace_log_sub_le [Nonempty ι] (hl : l.Injective)
    (hpar : ∀ a b, Even (l a - l b)) {L T δ : ℝ} (hL : ∀ i, |(l i : ℝ)| ≤ L)
    (hTn : (Fintype.card ι : ℝ) ^ 2 ≤ T)
    (hTL : (Fintype.card ι : ℝ) ^ 2 * Real.log (Fintype.card ι + L + 1) ≤ T)
    (hδT : δ * T ≤ 10 ^ (-12 : ℤ)) {g : unitaryGroup ε}
    (hg : ‖((g : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ ≤ δ) :
    ∃ ϱ ∈ Set.Icc (0 : ℝ) 1,
      ‖flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ) /
          Complex.exp (diagonal (fun i ↦ (lowestKType ε l i : ℂ)) *
            NormedSpace.log ((g : GL ι ℂ) : Matrix ι ι ℂ)).trace - ϱ‖ ≤
        ϱ / 10 + Real.exp (-(100 * T)) := by
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hT : 1 ≤ T := (one_le_pow₀ hn).trans hTn
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hg
  have hδ40 : δ ≤ 1 / 40 := by
    have := (le_mul_of_one_le_right hδ hT).trans hδT
    norm_num at this
    linarith
  obtain ⟨hfj, hZ, hZg⟩ := flenstedJensen_eq_reducedExp_log hl hpar (hg.trans hδ40)
  have hZδ := hZg.trans (mul_le_mul_of_nonneg_left hg zero_le_two)
  have hpt := norm_integrand_div_exp_sub_le hl hZ hδ hT hTn hδT hZδ
  have hint := integrable_integrand_reducedExp hl hZ (hZδ.trans (by linarith))
  rw [hfj, flenstedJensenIntegral_def]
  set Z := NormedSpace.log ((g : GL ι ℂ) : Matrix ι ι ℂ)
  set N := kTypeNormSq ε (lowestKType ε l) with hN
  set c := Complex.exp (diagonal (fun i ↦ (lowestKType ε l i : ℂ)) * Z).trace
  set q := ∑ i, ∑ j, (|paramAddRho l i - paramAddRho l j| : ℝ) * ‖Z i j‖ ^ 2
  have hN0 : 0 < N := kTypeNormSq_pos ε _
  have hNT : Real.exp (-(3 * T)) ≤ N := exp_neg_three_mul_le_kTypeNormSq ε hL hTL
  have hmint := integrable_norm_principalMinorProd_sq_maxCompact ε (lowestKType ε l)
  refine ⟨Real.exp (-q / 4), ⟨by positivity, Real.exp_le_one_iff.2 ?_⟩, ?_⟩
  · have : 0 ≤ q := by positivity
    linarith
  have hmintC : Integrable (fun k : maxCompact ε ↦
      ((‖((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)‖ ^ 2 : ℝ) : ℂ) *
        (Real.exp (-q / 4) : ℂ)) (haarProb (maxCompact ε)) := hmint.ofReal.mul_const _
  -- Integrate the pointwise estimate over the maximal compact subgroup.
  have hle := norm_integral_le_of_norm_le ((hmint.mul_const _).add (integrable_const _))
    (.of_forall hpt)
  rw [integral_sub (hint.div_const c) hmintC, integral_div, integral_mul_const,
    integral_complex_ofReal, integral_add' (hmint.mul_const _) (integrable_const _),
    integral_mul_const, ← kTypeNormSq_def, ← hN, integral_const, probReal_univ, one_smul] at hle
  -- Divide by the mean of `|m_Λ| ^ 2`.
  have heq (I : ℂ) : I / (N : ℂ) / c - (Real.exp (-q / 4) : ℂ) =
      (I / c - (N : ℂ) * (Real.exp (-q / 4) : ℂ)) / (N : ℂ) := by
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
    field_simp
  rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hN0.le, div_le_iff₀ hN0]
  have hexp : Real.exp (-(103 * T)) ≤ Real.exp (-(100 * T)) * N := by
    calc Real.exp (-(103 * T)) = Real.exp (-(100 * T)) * Real.exp (-(3 * T)) := by
          rw [← Real.exp_add]
          ring_nf
      _ ≤ _ := by gcongr
  linarith

end TauCeti.DiscreteSeries
