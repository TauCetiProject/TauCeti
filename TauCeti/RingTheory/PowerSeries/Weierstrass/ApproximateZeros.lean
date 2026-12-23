/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Weierstrass.Schwarz
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Polynomial.HermiteInterpolation
import TauCeti.RingTheory.PowerSeries.GaussNorm.Estimates

/-!
# The Schwarz lemma with approximate zeros

Let `K` be a complete ultrametric normed field and `f` a power series over `K` restricted at a
radius `c > 0`. The Schwarz lemma `PowerSeries.IsRestricted.norm_evalAt_le_gaussNorm_mul_prod_pow`
bounds `f` on the closed disc of radius `c` when its Hasse derivatives `(D⁽ᵏ⁾ f)(b)` vanish exactly
for `k < T b` at the points `b` of a finite set `s`. This file proves the bound when they are only
small:

```text
‖f(x)‖ ≤ max (‖f‖_c * ∏_{b ∈ s} (‖x - b‖ / c) ^ T b) ε
```

whenever the points of `s` are `ϱ`-separated, `0 < ϱ ≤ c`, and for every `b ∈ s` and `k < T b`

```text
‖(D⁽ᵏ⁾ f)(b)‖ * c ^ k * (∏_{b' ∈ s, b' ≠ b} (c / ‖b - b'‖) ^ T b') * (c / ϱ) ^ (T b - 1 - k) ≤ ε.
```

The proof subtracts from `f` the Hermite interpolation polynomial `R` of its Hasse jets on `s`
(`Polynomial.hermiteJetEquiv`). The series `f - R` vanishes exactly to order `T b` at each `b`, so
the Schwarz lemma applies to it, while the ultrametric bounds for the Hermite basis
(`Polynomial.norm_coeff_mul_pow_le_of_norm_eval_hasseDeriv_mul_pow_mul_prod_le`) bound the Gauss
norm of `R` by `ε`. The factor `∏_{b' ≠ b} (c / ‖b - b'‖) ^ T b'` is the interpolation denominator
at `b`; it keeps the actual distances between the points, which is what the integer grids of the
`p`-adic method need, where most pairs of points are much further apart than `ϱ`.

This is the form of the interpolation bound used in the extrapolation steps of Yu's `p`-adic
method for linear forms in logarithms. There, the auxiliary function in which a logarithm has been
eliminated does not vanish on the grid: by Yu's Lemma 2.2
(`Finset.norm_sum_mul_aeval_hasseDeriv_mul_exp_sub_sum_mul_exp_eliminate_log_le`) it differs from
the algebraic auxiliary function, which does vanish there, by a multiple of
`‖α₁ ^ b₁ ⋯ αₙ ^ bₙ - 1‖`. The exact-zero bound
`TauCeti.Yu.norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le` therefore does
not apply to it directly, while the bound here does, with `ε` controlled by that difference.

Its explicit form on Yu's grid of the integers `0 ≤ j < N` not divisible by an auxiliary integer
`q` prime to `p` is `PowerSeries.IsRestricted.norm_evalAt_le_max_gaussNorm_mul_norm_factorial_pow`,
in `TauCeti.NumberTheory.Padics.IntegerGrid`.

## Main results

* `PowerSeries.IsRestricted.norm_evalAt_le_max_gaussNorm_mul_prod_pow`: the Schwarz lemma with
  approximate zeros.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §1,
  Lemma 1.2, and §2.4, the proof of Lemma 2.3.
* A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975, Chapter 2,
  Lemma 7.
-/

public section

open Finset Polynomial TauCeti.PowerSeries

namespace PowerSeries

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {c : ℝ}
  {f : PowerSeries K}

omit [CompleteSpace K] in
/-- The Hermite interpolation polynomial of the Hasse jets of `f` on a `ϱ`-separated finite set
`s`: a polynomial with the same jets as `f` on `s` and Gauss norm at most `max 0 ε` at `c`, when
the jets satisfy the hypothesis of
`PowerSeries.IsRestricted.norm_evalAt_le_max_gaussNorm_mul_prod_pow`. -/
private theorem exists_hasseDeriv_eval_eq_and_gaussNorm_le [DecidableEq K] (f : PowerSeries K)
    {s : Finset K} {T : K → ℕ} (hs : ∀ b ∈ s, ‖b‖ ≤ c) {ϱ ε : ℝ} (hϱ0 : 0 < ϱ) (hϱc : ϱ ≤ c)
    (hsep : ∀ b ∈ s, ∀ b' ∈ s, b ≠ b' → ϱ ≤ ‖b - b'‖)
    (hjet : ∀ b ∈ s, ∀ k < T b, ‖(PowerSeries.hasseDeriv k f).evalAt b‖ * c ^ k *
      ((∏ b' ∈ s.erase b, (c / ‖b - b'‖) ^ T b') * (c / ϱ) ^ (T b - 1 - k)) ≤ ε) :
    ∃ R : K[X], (∀ b ∈ s, ∀ k < T b,
      (Polynomial.hasseDeriv k R).eval b = (PowerSeries.hasseDeriv k f).evalAt b) ∧
      (R : PowerSeries K).gaussNorm norm c ≤ max 0 ε := by
  have ha : Pairwise fun i j : s ↦ IsUnit ((i : K) - j) :=
    fun i j hij ↦ (sub_ne_zero.2 (Subtype.coe_injective.ne hij)).isUnit
  obtain ⟨R, hRjet, hRdeg⟩ : ∃ R : K[X], (∀ (i : s) (k : ℕ), k < T i →
      (Polynomial.hasseDeriv k R).eval (i : K) = (PowerSeries.hasseDeriv k f).evalAt (i : K)) ∧
      R.degree < ∑ i : s, T i :=
    ⟨_, fun i k hk ↦ eval_hasseDeriv_hermiteJetEquiv_symm ha (fun i : s ↦ T i)
      (fun i k ↦ (PowerSeries.hasseDeriv k f).evalAt (i : K)) i ⟨k, hk⟩,
      degree_hermiteJetEquiv_symm_lt ha _ _⟩
  -- the weighted coefficients of `R` are bounded through the Hermite basis
  have hRcoeff (n : ℕ) : ‖R.coeff n‖ * c ^ n ≤ max 0 ε := by
    refine norm_coeff_mul_pow_le_of_norm_eval_hasseDeriv_mul_pow_mul_prod_le ha
      hRdeg (fun i ↦ hs i i.property) hϱ0 hϱc
      (fun i j hij ↦ hsep i i.property j j.property (Subtype.coe_injective.ne hij))
      (le_max_left _ _) (fun i k hk ↦ ?_) n
    rw [hRjet i k hk, ← attach_eq_univ, prod_erase_attach (fun b ↦ (c / ‖(i : K) - b‖) ^ T b) i]
    exact (hjet i i.property k hk).trans (le_max_right _ _)
  refine ⟨R, fun b hb k hk ↦ hRjet ⟨b, hb⟩ k hk, ?_⟩
  rw [gaussNorm_eq]
  exact ciSup_le fun n ↦ by simpa only [Polynomial.coeff_coe] using hRcoeff n

/-- **The Schwarz lemma with approximate zeros.** Let `f` be a power series over a complete
ultrametric normed field `K`, restricted at a radius `c`, and let `s` be a finite set of points of
the closed disc of radius `c` with pairwise distances at least `ϱ`, where `0 < ϱ ≤ c`. Suppose that
the Hasse derivatives of `f` of the orders `k < T b` are small at each `b ∈ s`, in the sense that

`‖(D⁽ᵏ⁾ f)(b)‖ * c ^ k * (∏_{b' ∈ s, b' ≠ b} (c / ‖b - b'‖) ^ T b') * (c / ϱ) ^ (T b - 1 - k) ≤ ε`.

Then at every point `x` of the closed disc of radius `c`, in any complete normed field extension
`L` of `K`,

`‖f(x)‖ ≤ max (‖f‖_c * ∏_{b ∈ s} (‖x - b‖ / c) ^ T b) ε`,

where `‖f‖_c` is the Gauss norm of `f` at `c`. For `ε = 0` this is the Schwarz lemma
`PowerSeries.IsRestricted.norm_evalAt_le_gaussNorm_mul_prod_pow`. The exponent `T b - 1 - k` is a
truncated subtraction. -/
theorem IsRestricted.norm_evalAt_le_max_gaussNorm_mul_prod_pow [DecidableEq K] {L : Type*}
    [NormedField L] [NormedAlgebra K L] [CompleteSpace L] (hf : f.IsRestricted c) {s : Finset K}
    {T : K → ℕ} (hs : ∀ b ∈ s, ‖b‖ ≤ c) {ϱ ε : ℝ} (hϱ0 : 0 < ϱ) (hϱc : ϱ ≤ c)
    (hsep : ∀ b ∈ s, ∀ b' ∈ s, b ≠ b' → ϱ ≤ ‖b - b'‖)
    (hjet : ∀ b ∈ s, ∀ k < T b, ‖(PowerSeries.hasseDeriv k f).evalAt b‖ * c ^ k *
      ((∏ b' ∈ s.erase b, (c / ‖b - b'‖) ^ T b') * (c / ϱ) ^ (T b - 1 - k)) ≤ ε)
    {x : L} (hx : ‖x‖ ≤ c) :
    ‖f.evalAt x‖ ≤ max (f.gaussNorm norm c * ∏ b ∈ s, (‖x - algebraMap K L b‖ / c) ^ T b) ε := by
  have : IsUltrametricDist L := .of_normedAlgebra K
  have hc : 0 < c := hϱ0.trans_le hϱc
  -- the Hermite interpolation polynomial `R` of the jets of `f` on `s`
  obtain ⟨R, hRjet, hRgauss⟩ :=
    exists_hasseDeriv_eval_eq_and_gaussNorm_le f hs hϱ0 hϱc hsep hjet
  have hRr : (R : PowerSeries K).IsRestricted c := isRestricted_polynomial R
  -- `g = f - R` vanishes exactly to order `T b` at each `b ∈ s`
  obtain ⟨g, hg_def⟩ : ∃ g : PowerSeries K, g = f - R := ⟨_, rfl⟩
  have hg : g.IsRestricted c := by
    rw [hg_def, sub_eq_add_neg]
    exact hf.add hRr.neg
  have hgR : g + R = f := by rw [hg_def, sub_add_cancel]
  have hgzero (b : K) (hb : b ∈ s) (k : ℕ) (hk : k < T b) :
      (PowerSeries.hasseDeriv k g).evalAt b = 0 := by
    have hadd := (hg.hasseDeriv k).evalAt_add (hRr.hasseDeriv k) (hs b hb)
    rw [← map_add, hgR, evalAt_hasseDeriv_coe, taylor_coeff, hRjet b hb k hk] at hadd
    exact add_eq_right.1 hadd.symm
  have hgx := hg.norm_evalAt_le_gaussNorm_mul_prod_pow (L := L) hc hs hgzero hx
  have hgG : g.gaussNorm norm c ≤ max (f.gaussNorm norm c) (max 0 ε) := by
    rw [hg_def]
    exact gaussNorm_sub_le_of_le hc.le (a := f) (hasGaussNorm_of_isRestricted hf)
      (hasGaussNorm_of_isRestricted hRr) (le_max_left _ _) (hRgauss.trans (le_max_right _ _))
  -- every factor `‖x - b‖ / c` is at most `1`
  obtain ⟨P, hP_def⟩ : ∃ P : ℝ, P = ∏ b ∈ s, (‖x - algebraMap K L b‖ / c) ^ T b := ⟨_, rfl⟩
  rw [← hP_def] at hgx ⊢
  have hP0 : 0 ≤ P := by rw [hP_def]; positivity
  have hxb (b : K) (hb : b ∈ s) : ‖x - algebraMap K L b‖ ≤ c := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx ?_)
    rw [norm_neg, norm_algebraMap']
    exact hs b hb
  have hP1 : P ≤ 1 := by
    rw [hP_def]
    exact prod_le_one₀ (fun _ _ ↦ by positivity) fun b hb ↦
      pow_le_one₀ (by positivity) ((div_le_one hc).2 (hxb b hb))
  have hε : max 0 ε ≤ max (f.gaussNorm norm c * P) ε :=
    max_le_max_right _ (mul_nonneg (gaussNorm_nonneg _ _ f fun _ ↦ norm_nonneg _) hP0)
  have hfx : f.evalAt x = g.evalAt x + (R : PowerSeries K).evalAt x := by
    rw [← hg.evalAt_add hRr hx, hgR]
  rw [hfx]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · calc ‖g.evalAt x‖ ≤ g.gaussNorm norm c * P := hgx
      _ ≤ max (f.gaussNorm norm c) (max 0 ε) * P := by gcongr
      _ = max (f.gaussNorm norm c * P) (max 0 ε * P) := max_mul_of_nonneg _ _ hP0
      _ ≤ max (f.gaussNorm norm c * P) (max 0 ε) :=
          max_le_max_left _ (mul_le_of_le_one_right (le_max_left _ _) hP1)
      _ ≤ max (f.gaussNorm norm c * P) ε := max_le (le_max_left _ _) hε
  · exact ((hRr.norm_evalAt_le_gaussNorm hx).trans hRgauss).trans hε

end PowerSeries
