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
does `g`, and `g_r ≤ f_r`. Applied to `g(X + c)` and the forward difference
`f(X + c) - f(X)`, this compares a polynomial `g` that is eventually nonnegative and
bounded by the forward differences `f(n + c) - f(n)` of a polynomial `f` of degree at most `r + 1`:
`g` has degree at most `r`, and its coefficient of `X ^ r` is at most `c (r + 1)` times the
coefficient of `X ^ (r + 1)` in `f`. This is how a bound on Hilbert functions by forward
differences bounds the leading coefficients of Hilbert polynomials. When
`g(n) ≤ f(n) ≤ g(n + c)` at all large natural numbers, `f - g` lies between `0` and the forward
difference `g(n + c) - g(n)`, so the degree drop shows that `f = g` or `deg (f - g) < deg g`.
Hence `f` and `g` have the same degree and leading coefficient, and the same coefficients in every
degree at least `deg g`, with no sign condition on either.

## Main results

* `Polynomial.div_tendsto_atTop_coeff_natDegree_div_leadingCoeff_of_degree_le`: if
  `deg P ≤ deg Q`, then `P(x) / Q(x) → P_{deg Q} / lc Q` as `x → +∞`.
* `Polynomial.coeff_nonneg_of_eventually_eval_natCast_nonneg`: if `deg P ≤ r` and `P(n) ≥ 0` for
  all large natural numbers `n`, then `0 ≤ P_r`.
* `Polynomial.coeff_le_coeff_of_eventually_eval_natCast_le`: if `deg P, deg Q ≤ r` and
  `P(n) ≤ Q(n)` for all large natural numbers `n`, then `P_r ≤ Q_r`.
* `Polynomial.natDegree_le_of_eventually_eval_le`, `Polynomial.coeff_le_of_eventually_eval_le`: if
  `deg f ≤ r` and `0 ≤ g(n) ≤ f(n)` for all large natural numbers `n`, then `deg g ≤ r` and
  `g_r ≤ f_r`.
* `Polynomial.natDegree_le_of_eventually_eval_add_le`,
  `Polynomial.coeff_le_of_eventually_eval_add_le`: if `deg f ≤ r + 1` and
  `0 ≤ g(n)`, `g(n + c) + f(n) ≤ f(n + c)` for all large natural numbers `n`, then `deg g ≤ r` and
  `g_r ≤ c (r + 1) f_{r+1}`.
* `Polynomial.eq_zero_or_natDegree_lt_of_eventually_eval_add_le`: under the same bounds on `g`,
  either `g = 0` or `deg g < deg f`.
* `Polynomial.natDegree_eq_of_eventually_eval_le_of_le_eval_add`,
  `Polynomial.leadingCoeff_eq_of_eventually_eval_le_of_le_eval_add`: if
  `g(n) ≤ f(n) ≤ g(n + c)` for all large natural numbers `n`, then `f` and `g` have the same
  degree and the same leading coefficient.
* `Polynomial.coeff_eq_of_eventually_eval_le_of_le_eval_add`: under the same bounds, `f` and `g`
  have the same coefficient of `X ^ r` for every `r ≥ deg g`.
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

/-- If `P ≤ Q` at all large natural numbers and both have degree at most `r`, then the
coefficient of `X ^ r` in `P` is at most that in `Q`. -/
theorem coeff_le_coeff_of_eventually_eval_natCast_le {P Q : F[X]} {r : ℕ} (hP : P.natDegree ≤ r)
    (hQ : Q.natDegree ≤ r) (h : ∀ᶠ n : ℕ in atTop, P.eval (n : F) ≤ Q.eval (n : F)) :
    P.coeff r ≤ Q.coeff r :=
  sub_nonneg.mp <| coeff_sub Q P r ▸ coeff_nonneg_of_eventually_eval_natCast_nonneg
    ((natDegree_sub_le_of_le hQ hP).trans_eq (max_self r))
    (h.mono fun _ hn ↦ by rwa [eval_sub, sub_nonneg])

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
    (hfg : ∀ᶠ n : ℕ in atTop, g.eval (n : F) ≤ f.eval (n : F)) : g.coeff r ≤ f.coeff r :=
  coeff_le_coeff_of_eventually_eval_natCast_le (natDegree_le_of_eventually_eval_le hf hg hfg) hf hfg

omit [Archimedean F] in
/-- The bounds `0 ≤ g(n)` and `g(n + c) + f(n) ≤ f(n + c)` at all large natural numbers `n` say
that `0 ≤ g(n + c) ≤ f(n + c) - f(n)` at all large natural numbers `n`. -/
private theorem eventually_eval_taylor_le_taylor_sub {f g : F[X]} {c : ℕ}
    (hg : ∀ᶠ n : ℕ in atTop, 0 ≤ g.eval (n : F))
    (hfg : ∀ᶠ n : ℕ in atTop,
      g.eval ((n + c : ℕ) : F) + f.eval (n : F) ≤ f.eval ((n + c : ℕ) : F)) :
    (∀ᶠ n : ℕ in atTop, 0 ≤ (taylor (c : F) g).eval (n : F)) ∧
      ∀ᶠ n : ℕ in atTop,
        (taylor (c : F) g).eval (n : F) ≤ (taylor (c : F) f - f).eval (n : F) := by
  refine ⟨((tendsto_add_atTop_nat c).eventually hg).mono fun n hn ↦ ?_, hfg.mono fun n hn ↦ ?_⟩
  · simpa [taylor_eval] using hn
  · push_cast at hn
    simp only [eval_sub, taylor_eval]
    linarith

/-- **Degree bound from forward differences.** Let `deg f ≤ r + 1`. If `g` is nonnegative and
`g(n + c) + f(n) ≤ f(n + c)` at all large natural numbers `n`, then `deg g ≤ r`. -/
theorem natDegree_le_of_eventually_eval_add_le {f g : F[X]} {r c : ℕ} (hf : f.natDegree ≤ r + 1)
    (hg : ∀ᶠ n : ℕ in atTop, 0 ≤ g.eval (n : F))
    (hfg : ∀ᶠ n : ℕ in atTop,
      g.eval ((n + c : ℕ) : F) + f.eval (n : F) ≤ f.eval ((n + c : ℕ) : F)) :
    g.natDegree ≤ r := by
  -- Compare `g(X + c)` with the forward difference `f(X + c) - f(X)`.
  obtain ⟨h₀, h⟩ := eventually_eval_taylor_le_taylor_sub hg hfg
  rw [← natDegree_taylor g (c : F)]
  exact natDegree_le_of_eventually_eval_le (natDegree_taylor_sub_le hf _) h₀ h

/-- **Leading coefficient bound from forward differences.** Let `deg f ≤ r + 1`. If `g` is
nonnegative and `g(n + c) + f(n) ≤ f(n + c)` at all large natural numbers `n`, then the coefficient
of `X ^ r` in `g` is at most `c (r + 1)` times the coefficient of `X ^ (r + 1)` in `f`. -/
theorem coeff_le_of_eventually_eval_add_le {f g : F[X]} {r c : ℕ} (hf : f.natDegree ≤ r + 1)
    (hg : ∀ᶠ n : ℕ in atTop, 0 ≤ g.eval (n : F))
    (hfg : ∀ᶠ n : ℕ in atTop,
      g.eval ((n + c : ℕ) : F) + f.eval (n : F) ≤ f.eval ((n + c : ℕ) : F)) :
    g.coeff r ≤ c * (r + 1) * f.coeff (r + 1) := by
  have hgr := natDegree_le_of_eventually_eval_add_le hf hg hfg
  -- Compare `g(X + c)` with the forward difference `f(X + c) - f(X)`.
  obtain ⟨h₀, h⟩ := eventually_eval_taylor_le_taylor_sub hg hfg
  have hle := coeff_le_of_eventually_eval_le (natDegree_taylor_sub_le hf _) h₀ h
  -- The coefficient of `X ^ r` in `f(X + c)` is `f_r + (r + 1) f_{r+1} c`.
  have htf : (taylor (c : F) f).coeff r = f.coeff r + (r + 1) * f.coeff (r + 1) * c := by
    rw [coeff_taylor_eq_sum (N := 2 + r) (by omega), Finset.sum_range_add,
      Finset.sum_eq_zero (s := Finset.range r) fun k _ ↦ by
        rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, smul_zero]]
    simp [Finset.sum_range_succ, add_comm 1 r, Nat.choose_succ_self_right, mul_assoc]
  rw [coeff_sub, htf, coeff_taylor_eq_coeff_of_natDegree_le hgr] at hle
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

/-- If `g(n) ≤ f(n) ≤ g(n + c)` for all large natural numbers `n`, then `f = g` or
`deg (f - g) < deg g`: the difference `f - g` is eventually between `0` and the forward difference
`g(n + c) - g(n)`, of degree less than `g` unless it vanishes. -/
private theorem eq_or_natDegree_sub_lt_of_eventually_eval_le_of_le_eval_add {f g : F[X]} {c : ℕ}
    (hgf : ∀ᶠ n : ℕ in atTop, g.eval (n : F) ≤ f.eval (n : F))
    (hfg : ∀ᶠ n : ℕ in atTop, f.eval (n : F) ≤ g.eval ((n + c : ℕ) : F)) :
    f = g ∨ (f - g).natDegree < g.natDegree := by
  have hh : ∀ᶠ n : ℕ in atTop, 0 ≤ (f - g).eval (n : F) :=
    hgf.mono fun _ h ↦ by rwa [eval_sub, sub_nonneg]
  -- `f - g` is eventually bounded by the forward differences of `taylor c g`, at `n + c`.
  have hΔ : ∀ᶠ n : ℕ in atTop, (f - g).eval ((n + c : ℕ) : F) + (taylor (c : F) g).eval (n : F) ≤
      (taylor (c : F) g).eval ((n + c : ℕ) : F) :=
    ((tendsto_add_atTop_nat c).eventually hfg).mono fun n h ↦ by
      simp only [eval_sub, taylor_eval, Nat.cast_add] at h ⊢
      linarith
  simpa [sub_eq_zero, natDegree_taylor] using
    eq_zero_or_natDegree_lt_of_eventually_eval_add_le hh hΔ

/-- **Degree of a polynomial squeezed between a polynomial and its shift.** If
`g(n) ≤ f(n) ≤ g(n + c)` for all large natural numbers `n`, then `f` and `g` have the same
degree. -/
theorem natDegree_eq_of_eventually_eval_le_of_le_eval_add {f g : F[X]} {c : ℕ}
    (hgf : ∀ᶠ n : ℕ in atTop, g.eval (n : F) ≤ f.eval (n : F))
    (hfg : ∀ᶠ n : ℕ in atTop, f.eval (n : F) ≤ g.eval ((n + c : ℕ) : F)) :
    g.natDegree = f.natDegree := by
  rcases eq_or_natDegree_sub_lt_of_eventually_eval_le_of_le_eval_add hgf hfg with rfl | h
  · rfl
  · rw [← sub_add_cancel f g, natDegree_add_eq_right_of_natDegree_lt h]

/-- **Leading coefficient of a polynomial squeezed between a polynomial and its shift.** If
`g(n) ≤ f(n) ≤ g(n + c)` for all large natural numbers `n`, then `f` and `g` have the same
leading coefficient. -/
theorem leadingCoeff_eq_of_eventually_eval_le_of_le_eval_add {f g : F[X]} {c : ℕ}
    (hgf : ∀ᶠ n : ℕ in atTop, g.eval (n : F) ≤ f.eval (n : F))
    (hfg : ∀ᶠ n : ℕ in atTop, f.eval (n : F) ≤ g.eval ((n + c : ℕ) : F)) :
    g.leadingCoeff = f.leadingCoeff := by
  rcases eq_or_natDegree_sub_lt_of_eventually_eval_le_of_le_eval_add hgf hfg with rfl | h
  · rfl
  · rw [← sub_add_cancel f g, leadingCoeff_add_of_degree_lt (degree_lt_degree h)]

/-- **Top coefficients of a polynomial squeezed between a polynomial and its shift.** If
`g(n) ≤ f(n) ≤ g(n + c)` for all large natural numbers `n`, then `f` and `g` have the same
coefficient of `X ^ r` for every `r ≥ deg g`. -/
theorem coeff_eq_of_eventually_eval_le_of_le_eval_add {f g : F[X]} {c r : ℕ}
    (hgf : ∀ᶠ n : ℕ in atTop, g.eval (n : F) ≤ f.eval (n : F))
    (hfg : ∀ᶠ n : ℕ in atTop, f.eval (n : F) ≤ g.eval ((n + c : ℕ) : F))
    (hr : g.natDegree ≤ r) : f.coeff r = g.coeff r := by
  rcases eq_or_natDegree_sub_lt_of_eventually_eval_le_of_le_eval_add hgf hfg with rfl | h
  · rfl
  · rw [← sub_eq_zero, ← coeff_sub, coeff_eq_zero_of_natDegree_lt (h.trans_le hr)]

end Polynomial
