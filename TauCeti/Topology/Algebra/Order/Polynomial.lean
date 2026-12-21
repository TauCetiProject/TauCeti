/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Topology.Algebra.Order.Polynomial
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import TauCeti.Algebra.Polynomial.Taylor

/-!
# Polynomials at infinity: rational functions and forward differences

Mathlib's `Mathlib/Topology/Algebra/Order/Polynomial.lean` computes the limit of `P / Q` at
`+∞` separately when `deg P < deg Q` (the limit is `0`) and when `deg P = deg Q` (the limit is the
quotient of the leading coefficients). This file records the common form for `deg P ≤ deg Q`: the
limit is the coefficient of `P` in the degree of `Q`, divided by the leading coefficient of `Q`.

Over an archimedean ordered field, the sign of a polynomial at all large natural numbers is that
of its leading coefficient. Hence a polynomial of degree at most `r` that is nonnegative at all
large natural numbers has a nonnegative coefficient of `X ^ r`. Applied to `f - g`, this compares
polynomials with `0 ≤ g(n) ≤ f(n)` at all large natural numbers: if `f` has degree at most `r`, so
does `g`, and `g_r ≤ f_r`. Applied to the polynomial
`f(X + c) - f(X) - g(X + c)`, this compares a polynomial `g` that is eventually nonnegative and
bounded by the forward differences `f(n + c) - f(n)` of a polynomial `f` of degree at most `r + 1`:
`g` has degree at most `r`, and its coefficient of `X ^ r` is at most `c (r + 1)` times the
coefficient of `X ^ (r + 1)` in `f`. This is how a bound on Hilbert functions by forward
differences bounds the leading coefficients of Hilbert polynomials.

## Main results

* `Polynomial.div_tendsto_atTop_coeff_natDegree_div_leadingCoeff_of_degree_le`: if
  `deg P ≤ deg Q`, then `P(x) / Q(x) → P_{deg Q} / lc Q` as `x → +∞`.
* `Polynomial.coeff_nonneg_of_eventually_eval_natCast_nonneg`: if `deg P ≤ r` and `P(n) ≥ 0` for
  all large natural numbers `n`, then `0 ≤ P_r`.
* `Polynomial.natDegree_le_of_eventually_eval_le`, `Polynomial.coeff_le_of_eventually_eval_le`: if
  `deg f ≤ r` and `0 ≤ g(n) ≤ f(n)` for all large natural numbers `n`, then `deg g ≤ r` and
  `g_r ≤ f_r`.
* `Polynomial.natDegree_le_of_eventually_eval_add_le`,
  `Polynomial.coeff_le_of_eventually_eval_add_le`: if `deg f ≤ r + 1` and
  `0 ≤ g(n)`, `g(n + c) + f(n) ≤ f(n + c)` for all large natural numbers `n`, then `deg g ≤ r` and
  `g_r ≤ c (r + 1) f_{r+1}`.
* `Polynomial.eq_zero_or_natDegree_lt_of_eventually_eval_add_le`: under the same bounds on `g`,
  either `g = 0` or `deg g < deg f`.
-/

public section

open Filter
open scoped Topology

namespace Polynomial

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F]
  [OrderTopology F] {P Q : F[X]}

/-- If `deg P ≤ deg Q`, then `P(x) / Q(x)` tends, as `x → +∞`, to the coefficient of `P` in the
degree of `Q` divided by the leading coefficient of `Q`. This limit is `0` when `deg P < deg Q`,
and also when `P = Q = 0`. -/
theorem div_tendsto_atTop_coeff_natDegree_div_leadingCoeff_of_degree_le
    (hdeg : P.degree ≤ Q.degree) :
    Tendsto (fun x ↦ P.eval x / Q.eval x) atTop (𝓝 (P.coeff Q.natDegree / Q.leadingCoeff)) := by
  rcases hdeg.lt_or_eq with hlt | heq
  · rw [coeff_eq_zero_of_degree_lt (hlt.trans_le degree_le_natDegree), zero_div]
    exact div_tendsto_atTop_zero_of_degree_lt hlt
  · rw [← natDegree_eq_of_degree_eq heq, coeff_natDegree]
    exact div_tendsto_atTop_leadingCoeff_div_of_degree_eq heq

end Polynomial

namespace Polynomial

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Archimedean F]

/-- A polynomial of degree at most `r` that is nonnegative at all large natural numbers has a
nonnegative coefficient of `X ^ r`. -/
theorem coeff_nonneg_of_eventually_eval_natCast_nonneg {P : F[X]} {r : ℕ} (hr : P.natDegree ≤ r)
    (h : ∀ᶠ n : ℕ in atTop, 0 ≤ P.eval (n : F)) : 0 ≤ P.coeff r := by
  rcases hr.lt_or_eq with hlt | rfl
  · rw [coeff_eq_zero_of_natDegree_lt hlt]
  rw [coeff_natDegree]
  by_contra! hneg
  rcases lt_or_ge 0 P.degree with hdeg | hdeg
  · -- In positive degree `P(n) → -∞`, so `P` is eventually negative at the natural numbers.
    have hbot : ∀ᶠ n : ℕ in atTop, P.eval (n : F) < 0 :=
      tendsto_natCast_atTop_atTop.eventually
        ((tendsto_atBot_of_leadingCoeff_nonpos hdeg hneg.le).eventually_lt_atBot 0)
    obtain ⟨n, h₁, h₂⟩ := (h.and hbot).exists
    exact h₂.not_ge h₁
  · -- In degree zero `P` is the constant `P.leadingCoeff < 0`.
    obtain ⟨n, hn⟩ := h.exists
    rw [eq_C_of_degree_le_zero hdeg, eval_C] at hn
    rw [leadingCoeff, natDegree_eq_zero_iff_degree_le_zero.2 hdeg] at hneg
    exact hneg.not_ge hn

/-- **Degree bound from an eventual upper bound.** Let `deg f ≤ r`. If `0 ≤ g(n) ≤ f(n)` at all
large natural numbers `n`, then `deg g ≤ r`. -/
theorem natDegree_le_of_eventually_eval_le {f g : F[X]} {r : ℕ} (hf : f.natDegree ≤ r)
    (hg : ∀ᶠ n : ℕ in atTop, 0 ≤ g.eval (n : F))
    (hfg : ∀ᶠ n : ℕ in atTop, g.eval (n : F) ≤ f.eval (n : F)) : g.natDegree ≤ r := by
  by_contra! hlt
  -- Otherwise `f - g` has degree at most `deg g` and the coefficient `-lc g < 0` there, although
  -- it is eventually nonnegative at the natural numbers.
  have hg₀ : g ≠ 0 := by
    rintro rfl
    simp at hlt
  have hlc : 0 < g.coeff g.natDegree := lt_of_le_of_ne
    (coeff_nonneg_of_eventually_eval_natCast_nonneg le_rfl hg) (leadingCoeff_ne_zero.2 hg₀).symm
  have h := coeff_nonneg_of_eventually_eval_natCast_nonneg (r := g.natDegree)
    ((natDegree_sub_le_of_le (hf.trans hlt.le) le_rfl).trans (max_self _).le)
    (hfg.mono fun n hn ↦ by simpa [eval_sub] using hn)
  rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (hf.trans_lt hlt)] at h
  linarith

/-- **Coefficient bound from an eventual upper bound.** Let `deg f ≤ r`. If `0 ≤ g(n) ≤ f(n)` at
all large natural numbers `n`, then the coefficient of `X ^ r` in `g` is at most that in `f`. -/
theorem coeff_le_of_eventually_eval_le {f g : F[X]} {r : ℕ} (hf : f.natDegree ≤ r)
    (hg : ∀ᶠ n : ℕ in atTop, 0 ≤ g.eval (n : F))
    (hfg : ∀ᶠ n : ℕ in atTop, g.eval (n : F) ≤ f.eval (n : F)) : g.coeff r ≤ f.coeff r := by
  have h := coeff_nonneg_of_eventually_eval_natCast_nonneg (r := r)
    ((natDegree_sub_le_of_le hf (natDegree_le_of_eventually_eval_le hf hg hfg)).trans
      (max_self _).le)
    (hfg.mono fun n hn ↦ by simpa [eval_sub] using hn)
  rw [coeff_sub] at h
  linarith

omit [LinearOrder F] [IsStrictOrderedRing F] [Archimedean F] in
/-- The coefficients above degree `r` of `f(X + c) - f(X) - g(X + c)` are those of `-g`, when
`deg f ≤ r + 1`. -/
private theorem coeff_taylor_sub_sub_taylor {f g : F[X]} {r N : ℕ} (hf : f.natDegree ≤ r + 1)
    (hN : r < N) (hg : g.natDegree ≤ N) (c : F) :
    (taylor c f - f - taylor c g).coeff N = -g.coeff N := by
  rw [coeff_sub, coeff_sub, coeff_taylor_eq_coeff_of_natDegree_le (hf.trans hN),
    coeff_taylor_eq_coeff_of_natDegree_le hg, sub_self, zero_sub]

omit [Archimedean F] in
/-- The bound `g(n + c) + f(n) ≤ f(n + c)` says that `f(X + c) - f(X) - g(X + c)` is nonnegative
at `n`. -/
private theorem eventually_eval_taylor_sub_sub_taylor_nonneg {f g : F[X]} {c : ℕ}
    (hfg : ∀ᶠ n : ℕ in atTop,
      g.eval ((n + c : ℕ) : F) + f.eval (n : F) ≤ f.eval ((n + c : ℕ) : F)) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ (taylor (c : F) f - f - taylor (c : F) g).eval (n : F) :=
  hfg.mono fun n hn ↦ by
    push_cast at hn
    simp only [eval_sub, taylor_eval]
    linarith

/-- **Degree bound from forward differences.** Let `deg f ≤ r + 1`. If `g` is nonnegative and
`g(n + c) + f(n) ≤ f(n + c)` at all large natural numbers `n`, then `deg g ≤ r`. -/
theorem natDegree_le_of_eventually_eval_add_le {f g : F[X]} {r c : ℕ} (hf : f.natDegree ≤ r + 1)
    (hg : ∀ᶠ n : ℕ in atTop, 0 ≤ g.eval (n : F))
    (hfg : ∀ᶠ n : ℕ in atTop,
      g.eval ((n + c : ℕ) : F) + f.eval (n : F) ≤ f.eval ((n + c : ℕ) : F)) :
    g.natDegree ≤ r := by
  by_contra! hlt
  -- Otherwise `f(X + c) - f(X) - g(X + c)` has degree at most `deg g` and the coefficient
  -- `-lc g < 0` there, although it is eventually nonnegative at the natural numbers.
  have hg₀ : g ≠ 0 := by
    rintro rfl
    simp at hlt
  have hlc : 0 < g.coeff g.natDegree := lt_of_le_of_ne
    (coeff_nonneg_of_eventually_eval_natCast_nonneg le_rfl hg) (leadingCoeff_ne_zero.2 hg₀).symm
  have hdeg : (taylor (c : F) f - f - taylor (c : F) g).natDegree ≤ g.natDegree :=
    (natDegree_sub_le_of_le (natDegree_sub_le_of_le ((natDegree_taylor f _).trans_le
      (hf.trans hlt)) (hf.trans hlt)) (natDegree_taylor g _).le).trans (by simp)
  have h := coeff_nonneg_of_eventually_eval_natCast_nonneg hdeg
    (eventually_eval_taylor_sub_sub_taylor_nonneg hfg)
  rw [coeff_taylor_sub_sub_taylor hf hlt le_rfl] at h
  linarith

/-- **Leading coefficient bound from forward differences.** Let `deg f ≤ r + 1`. If `g` is
nonnegative and `g(n + c) + f(n) ≤ f(n + c)` at all large natural numbers `n`, then the coefficient
of `X ^ r` in `g` is at most `c (r + 1)` times the coefficient of `X ^ (r + 1)` in `f`. -/
theorem coeff_le_of_eventually_eval_add_le {f g : F[X]} {r c : ℕ} (hf : f.natDegree ≤ r + 1)
    (hg : ∀ᶠ n : ℕ in atTop, 0 ≤ g.eval (n : F))
    (hfg : ∀ᶠ n : ℕ in atTop,
      g.eval ((n + c : ℕ) : F) + f.eval (n : F) ≤ f.eval ((n + c : ℕ) : F)) :
    g.coeff r ≤ c * (r + 1) * f.coeff (r + 1) := by
  have hgr := natDegree_le_of_eventually_eval_add_le hf hg hfg
  have hdeg : (taylor (c : F) f - f - taylor (c : F) g).natDegree ≤ r :=
    natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦ by
      rw [coeff_taylor_sub_sub_taylor hf hN (hgr.trans hN.le),
        coeff_eq_zero_of_natDegree_lt (hgr.trans_lt hN), neg_zero]
  have h := coeff_nonneg_of_eventually_eval_natCast_nonneg hdeg
    (eventually_eval_taylor_sub_sub_taylor_nonneg hfg)
  -- The coefficient of `X ^ r` in `f(X + c)` is `f_r + (r + 1) f_{r+1} c`.
  have htf : (taylor (c : F) f).coeff r = f.coeff r + (r + 1) * f.coeff (r + 1) * c := by
    rw [coeff_taylor_eq_sum (N := 2 + r) (by omega), Finset.sum_range_add,
      Finset.sum_eq_zero (s := Finset.range r) fun k _ ↦ by
        rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, smul_zero]]
    simp [Finset.sum_range_succ, add_comm 1 r, Nat.choose_succ_self_right, mul_assoc]
  rw [coeff_sub, coeff_sub, htf, coeff_taylor_eq_coeff_of_natDegree_le hgr] at h
  linarith

/-- **Degree drop from forward differences.** If `g` is nonnegative and
`g(n + c) + f(n) ≤ f(n + c)` at all large natural numbers `n`, then `g = 0` or
`deg g < deg f`. -/
theorem eq_zero_or_natDegree_lt_of_eventually_eval_add_le {f g : F[X]} {c : ℕ}
    (hg : ∀ᶠ n : ℕ in atTop, 0 ≤ g.eval (n : F))
    (hfg : ∀ᶠ n : ℕ in atTop,
      g.eval ((n + c : ℕ) : F) + f.eval (n : F) ≤ f.eval ((n + c : ℕ) : F)) :
    g = 0 ∨ g.natDegree < f.natDegree := by
  rcases Nat.eq_zero_or_pos f.natDegree with hf | hf
  · -- If `f` is constant, then `g` is a constant `g₀` with `0 ≤ g₀ ≤ c f₁ = 0`.
    have hg₀ : g.natDegree ≤ 0 := natDegree_le_of_eventually_eval_add_le (by omega) hg hfg
    have hle : g.coeff 0 ≤ 0 := by
      simpa [coeff_eq_zero_of_natDegree_lt (show f.natDegree < 1 by omega)] using
        coeff_le_of_eventually_eval_add_le (r := 0) (by omega) hg hfg
    left
    rw [eq_C_of_natDegree_le_zero hg₀,
      le_antisymm hle (coeff_nonneg_of_eventually_eval_natCast_nonneg hg₀ hg), map_zero]
  · exact .inr ((natDegree_le_of_eventually_eval_add_le (r := f.natDegree - 1) (by omega) hg
      hfg).trans_lt (by omega))

end Polynomial
