/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.PowerSeries.Exp
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Data.Fin.LastNeZero
import TauCeti.LinearAlgebra.LinearIndependent.FiniteSpan
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# D-finite power series

Let `k` be a field and `K` a commutative `k`-algebra. A formal power series `f : K⟦X⟧` is
*D-finite* (or *holonomic*) over `k` if it satisfies a nonzero linear differential equation

  `p₀ f + p₁ f' + ⋯ + pₙ f⁽ⁿ⁾ = 0`

whose coefficients `pᵢ` are polynomials in `k[X]`, with `pₙ ≠ 0`. Here `k[X]` acts on `K⟦X⟧`
through Mathlib's algebra structure `PowerSeries.algebraPolynomial`, so that `p • f` is the
product of `f` with the image of `p`. Typical examples are the exponential series, polynomials,
and, by the closure properties below, all sums and products of these. D-finite series are the
setting of Siegel's E- and G-functions.

Since `pₙ` need not be a unit, the derivatives of `f` do not in general lie in the `k[X]`-span of
the first `n` of them. They do so up to nonzero polynomial factors: every derivative `f⁽ᵐ⁾` has a
nonzero multiple `r • f⁽ᵐ⁾` in the `k[X]`-span of finitely many fixed series
(`PowerSeries.isDFinite_iff_exists_smul_iterate_mem_span`). This is the polynomial form of the
statement that the derivatives of `f` span a finite-dimensional space over the rational
functions `k(X)`, and it is what makes D-finiteness stable under sums, products and
differentiation: the derivatives of `f + g` and of `f * g` are, up to nonzero factors, in the span
of the sums and products of finitely many derivatives of `f` and of `g`. Equivalently, `f` is
D-finite exactly when its derivatives are linearly dependent over `k[X]`
(`PowerSeries.isDFinite_iff_not_linearIndependent`).

On coefficients, D-finiteness is a polynomial recurrence: `f = ∑ aₙ Xⁿ` is D-finite over `k`
exactly when `∑ i ≤ r, qᵢ(n) aₙ₊ᵢ = 0` for all `n`, for some polynomials `qᵢ ∈ k[X]` with
`q_r ≠ 0`: its coefficient sequence is P-recursive (`TauCeti.IsPRecursive`,
`PowerSeries.isDFinite_iff_isPRecursive`). Comparing coefficients of `Xⁿ⁺ᵈ` in a
differential equation whose coefficients have degree at most `d` gives the recurrence, since
`Xʲ f⁽ⁱ⁾` contributes `(n + d - j + i) (n + d - j + i - 1) ⋯ (n + d - j + 1) aₙ₊d₋ⱼ₊ᵢ`.
Conversely, writing each `qᵢ(m - i)` in the basis of falling factorials
`m (m - 1) ⋯ (m - l + 1)`, which are the multipliers of the coefficients of `Xˡ f⁽ˡ⁾`, turns the
recurrence into a `k[X]`-combination of derivatives of `f` that is a polynomial of degree less
than `r`; differentiating it `r` more times gives a differential equation.

## Main definitions

* `PowerSeries.IsDFinite k f`: the series `f` satisfies a nonzero linear differential equation
  with coefficients in `k[X]`.
* `TauCeti.IsPRecursive k a`: the sequence `a` satisfies a linear recurrence with coefficients in
  `k[X]` and nonzero leading coefficient.

## Main results

* `PowerSeries.exists_smul_iterate_derivative_mem_span`: if `f` satisfies an equation of order
  `r`, every derivative of `f` has a nonzero `k[X]`-multiple in the span of `f, …, f⁽ʳ⁻¹⁾`.
* `PowerSeries.exists_equation_add_le`, `PowerSeries.exists_equation_mul_le`: the order bounds
  `r + s` and `r s` for sums and products.
* `PowerSeries.isDFinite_iff_not_linearIndependent`: `f` is D-finite iff its derivatives are
  linearly dependent over `k[X]`.
* `PowerSeries.isDFinite_iff_exists_smul_iterate_mem_span`: `f` is D-finite iff nonzero
  multiples of all its derivatives lie in a finitely generated `k[X]`-submodule.
* `PowerSeries.isDFinite_iff_exists_inhomogeneous`: a series is D-finite iff it satisfies
  an equation with polynomial right side over the coefficient algebra.
* `PowerSeries.isDFinite_iff_isPRecursive`: `f` is D-finite iff its coefficient sequence is
  P-recursive, that is, satisfies a linear recurrence with coefficients in `k[X]`.
* `PowerSeries.IsDFinite.add`, `PowerSeries.IsDFinite.mul`, `PowerSeries.IsDFinite.derivative`,
  `PowerSeries.IsDFinite.smul`: closure under sums, products, differentiation and scalar
  multiplication (with `neg`, `sub` and `iterate_derivative`).
* `PowerSeries.isDFinite_derivative_iff`, `PowerSeries.IsDFinite.rescale`,
  `PowerSeries.IsDFinite.map`, `PowerSeries.isDFinite_mk_coeff_add_iff`,
  `PowerSeries.isDFinite_polynomial_smul_iff`, `PowerSeries.isDFinite_algebraMap_mul_iff`,
  `PowerSeries.isDFinite_one_sub_X_mul_iff`: closure under integration, rescaling by `k`,
  compatible ring homomorphisms, coefficient shifts, and nonzero `k[X]`-multiples (including
  `1 - X`).
* `PowerSeries.IsDFinite.tower_top`: D-finiteness over `k` implies D-finiteness over every field
  `k'` between `k` and `K`.
* `PowerSeries.isDFinite_polynomial`, `PowerSeries.isDFinite_algebraMap`,
  `PowerSeries.isDFinite_exp`, `PowerSeries.isDFinite_mk_pow`: polynomials over `K` or over `k`,
  the exponential series and the geometric series with ratio in `k` are D-finite.

## References

* S. Melczer, *An Invitation to Analytic Combinatorics*, Springer, 2021, Proposition 2.15.
* F. Beukers, *E-functions and G-functions*, lecture notes, Southwestern Center for Arithmetic
  Geometry, 2008, §3.1, Proposition 3.2.1.
* R. P. Stanley, *Differentiably finite power series*, European J. Combin. **1** (1980),
  175–188, §2.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Proposition 6.4.3.
-/

public section

open Polynomial
open scoped Pointwise

namespace PowerSeries

variable {k K : Type*} [Field k] [CommRing K] [Algebra k K]

/-! ### The definition -/

variable (k) in
/-- A power series `f : K⟦X⟧` is *D-finite* (holonomic) over the field `k` if it satisfies a
linear differential equation `∑ i ≤ n, pᵢ • f⁽ⁱ⁾ = 0` with polynomial coefficients `pᵢ ∈ k[X]`
and nonzero leading coefficient `pₙ`. -/
def IsDFinite (f : K⟦X⟧) : Prop :=
  ∃ (n : ℕ) (p : Fin (n + 1) → k[X]), p (Fin.last n) ≠ 0 ∧
    ∑ i, p i • (d⁄dX)^[i] f = 0

/-- Unfolding `IsDFinite`: a series is D-finite exactly when it satisfies a linear differential
equation with coefficients in `k[X]` and nonzero leading coefficient. -/
theorem isDFinite_def {f : K⟦X⟧} :
    IsDFinite k f ↔ ∃ (n : ℕ) (p : Fin (n + 1) → k[X]), p (Fin.last n) ≠ 0 ∧
      ∑ i, p i • (d⁄dX)^[i] f = 0 :=
  Iff.rfl

/-- A power series is D-finite over `k` exactly when its derivatives are linearly dependent over
`k[X]`. -/
theorem isDFinite_iff_not_linearIndependent {f : K⟦X⟧} :
    IsDFinite k f ↔ ¬LinearIndependent k[X] (fun i : ℕ ↦ (d⁄dX)^[i] f) :=
  (TauCeti.not_linearIndependent_iff_exists_last_ne_zero (v := fun i ↦ (d⁄dX)^[i] f)).symm

/-! ### Finite rank of the module of derivatives -/

/-- If `f` satisfies an equation `∑ i ≤ r, pᵢ • f⁽ⁱ⁾ = 0` with `p_r ≠ 0`, then every derivative of
`f` has a nonzero `k[X]`-multiple in the `k[X]`-span of `f, f′, …, f⁽ʳ⁻¹⁾`. -/
theorem exists_smul_iterate_derivative_mem_span {f : K⟦X⟧} {r : ℕ} {p : Fin (r + 1) → k[X]}
    (hp : p (Fin.last r) ≠ 0) (hpf : ∑ i, p i • (d⁄dX)^[i] f = 0) (m : ℕ) :
    ∃ a : k[X], a ≠ 0 ∧ a • (d⁄dX)^[m] f ∈
      Submodule.span k[X] (Set.range fun i : Fin r ↦ (d⁄dX)^[i] f) := by
  set v : ℕ → K⟦X⟧ := fun i ↦ (d⁄dX)^[i] f
  set S := Submodule.span k[X] (Set.range fun i : Fin r ↦ v i)
  have hmem : ∀ i < r, v i ∈ S := fun i hi ↦ Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  -- The leading coefficient brings the `r`-th derivative into `S`.
  have hlast : p (Fin.last r) • v r ∈ S := by
    have h' : p (Fin.last r) • v r = -∑ i : Fin r, p i.castSucc • v i := by
      rw [Fin.sum_univ_castSucc] at hpf
      exact eq_neg_of_add_eq_zero_right (by simpa [v] using hpf)
    rw [h']
    exact S.neg_mem (S.sum_mem fun i _ ↦ S.smul_mem _ (hmem i i.isLt))
  have hle : ∀ i ≤ r, p (Fin.last r) • v i ∈ S := fun i hi ↦ by
    rcases hi.lt_or_eq with hi | rfl
    · exact S.smul_mem _ (hmem i hi)
    · exact hlast
  -- `S` is stable under `p_r • d⁄dX`.
  have hS : ∀ y ∈ S, p (Fin.last r) • d⁄dX y ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [show d⁄dX (v i) = v (i + 1) from (Function.iterate_succ_apply' _ _ _).symm]
      exact hle _ i.isLt
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, smul_add]; exact S.add_mem hy hz
    | smul q y hy' hy =>
      rw [derivative_polynomial_smul, smul_add, smul_smul, smul_comm]
      exact S.add_mem (S.smul_mem _ hy') (S.smul_mem _ hy)
  induction m with
  | zero => exact ⟨_, hp, hle 0 (Nat.zero_le r)⟩
  | succ m ih =>
    obtain ⟨a, ha0, ha⟩ := ih
    refine ⟨p (Fin.last r) * a ^ 2, mul_ne_zero hp (pow_ne_zero 2 ha0), ?_⟩
    rw [Function.iterate_succ_apply']
    exact smul_derivative_mem hS ha

/-- **Finite rank characterization of D-finiteness.** A power series `f` is D-finite over `k`
exactly when there is a finite set `s` of series such that every derivative of `f` has a nonzero
`k[X]`-multiple in the `k[X]`-span of `s`. -/
theorem isDFinite_iff_exists_smul_iterate_mem_span {f : K⟦X⟧} :
    IsDFinite k f ↔ ∃ s : Finset K⟦X⟧, ∀ m, ∃ r : k[X], r ≠ 0 ∧
      r • (d⁄dX)^[m] f ∈ Submodule.span k[X] (s : Set K⟦X⟧) := by
  classical
  constructor
  · rintro ⟨n, p, hp, h⟩
    refine ⟨Finset.univ.image fun i : Fin n ↦ (d⁄dX)^[i] f, fun m ↦ ?_⟩
    simpa using exists_smul_iterate_derivative_mem_span hp h m
  · rintro ⟨s, hs⟩
    exact isDFinite_iff_not_linearIndependent.mpr
      (TauCeti.not_linearIndependent_of_forall_exists_smul_mem_span s hs)

/-! ### Closure properties -/

/-- For an equation of order `r`, at most `r` series suffice to span the derivatives up to any
given order after multiplying them by a common nonzero polynomial depending on that order. -/
theorem exists_smul_forall_iterate_derivative_mem_span {f : K⟦X⟧} {r : ℕ}
    {p : Fin (r + 1) → k[X]} (hp : p (Fin.last r) ≠ 0) (hpf : ∑ i, p i • (d⁄dX)^[i] f = 0) :
    ∃ A : Finset K⟦X⟧, A.card ≤ r ∧ ∀ N : ℕ, ∃ a : k[X], a ≠ 0 ∧
      ∀ i ≤ N, a • (d⁄dX)^[i] f ∈ Submodule.span k[X] (A : Set K⟦X⟧) := by
  classical
  refine ⟨Finset.univ.image fun i : Fin r ↦ (d⁄dX)^[i] f,
    Finset.card_image_le.trans (by simp), fun N ↦ ?_⟩
  obtain ⟨a, ha, h⟩ := Submodule.exists_smul_mem_of_forall_exists_smul_mem
    (Submodule.span k[X] (Set.range fun i : Fin r ↦ (d⁄dX)^[i] f))
    (Finset.range (N + 1)) fun i _ ↦ exists_smul_iterate_derivative_mem_span hp hpf i
  exact ⟨a, ha, fun i hi ↦ by simpa using h i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩

/-- **Order of a sum** (Melczer, Proposition 2.15(2)): if `f` and `g` satisfy equations of orders
`r` and `s`, then `f + g` satisfies an equation of order at most `r + s`. -/
theorem exists_equation_add_le {f g : K⟦X⟧} {r s : ℕ} {p : Fin (r + 1) → k[X]}
    {q : Fin (s + 1) → k[X]} (hp : p (Fin.last r) ≠ 0) (hpf : ∑ i, p i • (d⁄dX)^[i] f = 0)
    (hq : q (Fin.last s) ≠ 0) (hqg : ∑ j, q j • (d⁄dX)^[j] g = 0) :
    ∃ n ≤ r + s, ∃ c : Fin (n + 1) → k[X], c (Fin.last n) ≠ 0 ∧
      ∑ i, c i • (d⁄dX)^[i] (f + g) = 0 := by
  classical
  obtain ⟨A, hAc, hAder⟩ := exists_smul_forall_iterate_derivative_mem_span hp hpf
  obtain ⟨B, hBc, hBder⟩ := exists_smul_forall_iterate_derivative_mem_span hq hqg
  obtain ⟨a, ha0, ha⟩ := hAder (A ∪ B).card
  obtain ⟨b, hb0, hb⟩ := hBder (A ∪ B).card
  have hA := Submodule.span_mono (R := k[X]) (Finset.coe_subset.mpr (Finset.subset_union_left
    (s₁ := A) (s₂ := B)))
  have hB := Submodule.span_mono (R := k[X]) (Finset.coe_subset.mpr (Finset.subset_union_right
    (s₁ := A) (s₂ := B)))
  obtain ⟨n, hn, c, hc, hsum⟩ := TauCeti.exists_sum_smul_eq_zero_of_smul_mem_span (A ∪ B)
    (v := fun i ↦ (d⁄dX)^[i] (f + g)) (mul_ne_zero ha0 hb0) fun i hi ↦ by
      rw [iterate_map_add, smul_add]
      refine Submodule.add_mem _ ?_ ?_
      · rw [mul_comm a b, mul_smul]
        exact Submodule.smul_mem _ _ (hA (ha i hi))
      · rw [mul_smul]
        exact Submodule.smul_mem _ _ (hB (hb i hi))
  have hcard : (A ∪ B).card ≤ r + s := (Finset.card_union_le A B).trans (add_le_add hAc hBc)
  exact ⟨n, hn.trans hcard, c, hc, hsum⟩

/-- **Order of a product** (Melczer, Proposition 2.15(1)): if `f` and `g` satisfy equations of
orders `r` and `s`, then `f g` satisfies an equation of order at most `r s`. -/
theorem exists_equation_mul_le {f g : K⟦X⟧} {r s : ℕ} {p : Fin (r + 1) → k[X]}
    {q : Fin (s + 1) → k[X]} (hp : p (Fin.last r) ≠ 0) (hpf : ∑ i, p i • (d⁄dX)^[i] f = 0)
    (hq : q (Fin.last s) ≠ 0) (hqg : ∑ j, q j • (d⁄dX)^[j] g = 0) :
    ∃ n ≤ r * s, ∃ c : Fin (n + 1) → k[X], c (Fin.last n) ≠ 0 ∧
      ∑ i, c i • (d⁄dX)^[i] (f * g) = 0 := by
  classical
  obtain ⟨A, hAc, hAder⟩ := exists_smul_forall_iterate_derivative_mem_span hp hpf
  obtain ⟨B, hBc, hBder⟩ := exists_smul_forall_iterate_derivative_mem_span hq hqg
  obtain ⟨a, ha0, ha⟩ := hAder (A * B).card
  obtain ⟨b, hb0, hb⟩ := hBder (A * B).card
  have hspan : Submodule.span k[X] (A : Set K⟦X⟧) * Submodule.span k[X] (B : Set K⟦X⟧) ≤
      Submodule.span k[X] (A * B : Finset K⟦X⟧) := by
    rw [Finset.coe_mul, Submodule.span_mul_span]
  -- The general Leibniz rule writes `(f g)⁽ᵐ⁾` through products `f⁽ⁱ⁾ g⁽ʲ⁾`, `i + j = m`.
  obtain ⟨n, hn, c, hc, hsum⟩ := TauCeti.exists_sum_smul_eq_zero_of_smul_mem_span (A * B)
    (v := fun i ↦ (d⁄dX)^[i] (f * g)) (mul_ne_zero ha0 hb0) fun m hm ↦ by
      rw [Derivation.iterate_apply_mul, Finset.smul_sum]
      refine Submodule.sum_mem _ fun ij hij ↦ ?_
      have hij' := Finset.mem_antidiagonal.mp hij
      have hi : ij.1 ≤ (A * B).card := by omega
      have hj : ij.2 ≤ (A * B).card := by omega
      rw [smul_comm, ← smul_mul_smul_comm]
      exact Submodule.smul_of_tower_mem _ _ (hspan (Submodule.mul_mem_mul (ha _ hi) (hb _ hj)))
  have hcard : (A * B).card ≤ r * s := Finset.card_mul_le.trans (Nat.mul_le_mul hAc hBc)
  exact ⟨n, hn.trans hcard, c, hc, hsum⟩

namespace IsDFinite

variable {f g : K⟦X⟧}

/-- The derivative of a D-finite series is D-finite. -/
protected theorem derivative (hf : IsDFinite k f) : IsDFinite k (d⁄dX f) := by
  obtain ⟨s, hs⟩ := isDFinite_iff_exists_smul_iterate_mem_span.mp hf
  refine isDFinite_iff_exists_smul_iterate_mem_span.mpr ⟨s, fun m ↦ ?_⟩
  simpa only [Function.iterate_succ_apply] using hs (m + 1)

/-- Iterated derivatives of a D-finite series are D-finite. -/
protected theorem iterate_derivative (hf : IsDFinite k f) (m : ℕ) :
    IsDFinite k ((d⁄dX)^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih.derivative

/-- The sum of two D-finite series is D-finite. -/
protected theorem add (hf : IsDFinite k f) (hg : IsDFinite k g) : IsDFinite k (f + g) := by
  obtain ⟨_, _, hp, hpf⟩ := hf
  obtain ⟨_, _, hq, hqg⟩ := hg
  obtain ⟨n, _, c, hc, h⟩ := exists_equation_add_le hp hpf hq hqg
  exact ⟨n, c, hc, h⟩

/-- The negation of a D-finite series is D-finite. -/
protected theorem neg (hf : IsDFinite k f) : IsDFinite k (-f) := by
  obtain ⟨n, p, hp, h⟩ := hf
  exact ⟨n, p, hp, by simp [iterate_map_neg, h]⟩

/-- The difference of two D-finite series is D-finite. -/
protected theorem sub (hf : IsDFinite k f) (hg : IsDFinite k g) : IsDFinite k (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- The product of two D-finite series is D-finite. -/
protected theorem mul (hf : IsDFinite k f) (hg : IsDFinite k g) : IsDFinite k (f * g) := by
  obtain ⟨_, _, hp, hpf⟩ := hf
  obtain ⟨_, _, hq, hqg⟩ := hg
  obtain ⟨n, _, c, hc, h⟩ := exists_equation_mul_le hp hpf hq hqg
  exact ⟨n, c, hc, h⟩

/-- D-finiteness over `k` implies D-finiteness over any field `k'` between `k` and `K`, that is,
with compatible algebra maps `k → k' → K`. -/
theorem tower_top {k' : Type*} [Field k'] [Algebra k k'] [Algebra k' K]
    [IsScalarTower k k' K] (hf : IsDFinite k f) : IsDFinite k' f := by
  obtain ⟨n, p, hp, h⟩ := hf
  refine ⟨n, fun i ↦ (p i).map (algebraMap k k'), ?_, by
    simpa only [polynomial_map_algebraMap_smul (S := k')] using h⟩
  exact (Polynomial.map_ne_zero_iff (algebraMap k k').injective).mpr hp

end IsDFinite

/-- An injective change of coefficients preserves and reflects each homogeneous differential
equation over the base field. -/
theorem sum_smul_iterate_derivative_map_eq_zero_iff {k K L : Type*}
    [CommSemiring k] [CommSemiring K] [CommSemiring L]
    [Algebra k K] [Algebra k L] {σ : K →ₐ[k] L} (hσ : Function.Injective σ) {f : K⟦X⟧}
    {n : ℕ} {p : Fin (n + 1) → k[X]} :
    ∑ i, p i • (d⁄dX)^[i] (map (σ : K →+* L) f) = 0 ↔
      ∑ i, p i • (d⁄dX)^[i] f = 0 := by
  conv_rhs => rw [← (PowerSeries.map_injective (σ : K →+* L) hσ).eq_iff]
  simp only [map_zero, map_sum, map_polynomial_smul (σ : K →+* L) σ.commutes,
    iterate_derivative_map]

/-- An injective change of coefficients preserves and reflects D-finiteness over `k`. -/
theorem isDFinite_map_iff {L : Type*} [CommRing L] [Algebra k L] {σ : K →ₐ[k] L}
    (hσ : Function.Injective σ) {f : K⟦X⟧} :
    IsDFinite k (map (σ : K →+* L) f) ↔ IsDFinite k f := by
  simp only [isDFinite_def, sum_smul_iterate_derivative_map_eq_zero_iff hσ]

/-- Extending coefficients to a nontrivial algebra preserves and reflects D-finiteness
over the original field. -/
@[simp]
theorem isDFinite_map_algebraMap [Nontrivial K] {f : k⟦X⟧} :
    IsDFinite k (map (algebraMap k K) f) ↔ IsDFinite k f :=
  isDFinite_map_iff (σ := Algebra.ofId k K) (algebraMap k K).injective

/-- Formal differentiation preserves and reflects D-finiteness over `k`. -/
@[simp]
theorem isDFinite_derivative_iff {f : K⟦X⟧} :
    IsDFinite k (d⁄dX f) ↔ IsDFinite k f := by
  refine ⟨fun ⟨n, p, hp, h⟩ ↦ ⟨n + 1, Fin.cons (α := fun _ ↦ k[X]) 0 p, ?_, ?_⟩,
    IsDFinite.derivative⟩
  · rw [← Fin.succ_last, Fin.cons_succ]
    exact hp
  · rw [Fin.sum_univ_succ, Fin.cons_zero, zero_smul, zero_add]
    simpa only [Fin.cons_succ, Fin.val_succ, Function.iterate_succ_apply] using h

/-! ### Examples -/

variable (k) in
/-- Every polynomial over `K` is D-finite over `k`: its derivative of order one more than its
degree vanishes. -/
@[simp]
theorem isDFinite_polynomial (p : K[X]) : IsDFinite k (p : K⟦X⟧) := by
  classical
  refine ⟨p.natDegree + 1, Pi.single (Fin.last _) 1, by simp, ?_⟩
  rw [Fintype.sum_eq_single (Fin.last _) fun i hi ↦ by simp [hi], Pi.single_eq_same, one_smul,
    Fin.val_last, iterate_derivative_coe,
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _), Polynomial.coe_zero]

/-- The image of a polynomial over `k` is D-finite over `k`. -/
@[simp]
theorem isDFinite_algebraMap (p : k[X]) : IsDFinite k (algebraMap k[X] K⟦X⟧ p) := by
  rw [algebraMap_apply', ← Polynomial.polynomial_map_coe]
  exact isDFinite_polynomial k _

/-- The zero series is D-finite. -/
@[simp]
theorem isDFinite_zero : IsDFinite k (0 : K⟦X⟧) := by
  simpa using isDFinite_algebraMap (k := k) (K := K) 0

/-- The constant series `1` is D-finite. -/
@[simp]
theorem isDFinite_one : IsDFinite k (1 : K⟦X⟧) := by
  simpa using isDFinite_algebraMap (k := k) (K := K) 1

/-- The exponential series satisfies the differential equation `f' - f = 0`, with coefficients
`![-1, 1]` in `k[X]`. -/
theorem sum_smul_iterate_derivative_exp [Algebra ℚ K] :
    ∑ i, (![-1, 1] : Fin 2 → k[X]) i • (d⁄dX)^[i] (exp K) = 0 := by
  simp [Fin.sum_univ_two, derivative_exp]

/-- For `q ∈ k[X]`, the series `q exp` satisfies the first-order equation
`q f' - (q' + q) f = 0`. -/
theorem sum_smul_iterate_derivative_polynomial_smul_exp [Algebra ℚ K] (q : k[X]) :
    ∑ i, ![-(Polynomial.derivative q + q), q] i • (d⁄dX)^[i] (q • exp K) = 0 := by
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
    Function.iterate_zero, id_eq, Function.iterate_one, derivative_polynomial_smul,
    derivative_exp, ← add_smul, smul_smul]
  convert zero_smul k[X] (exp K) using 2
  ring

/-- The exponential series is D-finite over every field `k`: it satisfies `f' - f = 0`. -/
@[simp]
theorem isDFinite_exp [Algebra ℚ K] : IsDFinite k (exp K) :=
  ⟨1, ![-1, 1], by simp, sum_smul_iterate_derivative_exp⟩

/-! ### Polynomial recurrences for the coefficients -/

section Recurrence

variable {f : K⟦X⟧}

variable (k) in
/-- The `k[X]`-span of the first `m` derivatives `f, f', …, f⁽ᵐ⁻¹⁾` of `f`. -/
private noncomputable abbrev derivSpan (f : K⟦X⟧) (m : ℕ) : Submodule k[X] K⟦X⟧ :=
  Submodule.span k[X] (Set.range fun l : Fin m ↦ (d⁄dX)^[l] f)

private theorem iterate_mem_derivSpan {l m : ℕ} (h : l < m) :
    (d⁄dX)^[l] f ∈ derivSpan k f m :=
  Submodule.subset_span ⟨⟨l, h⟩, rfl⟩

private theorem derivSpan_mono {m m' : ℕ} (h : m ≤ m') : derivSpan k f m ≤ derivSpan k f m' :=
  Submodule.span_mono <| Set.range_subset_iff.mpr fun l ↦ ⟨⟨l, l.isLt.trans_le h⟩, rfl⟩

private theorem derivative_mem_derivSpan {m : ℕ} {y : K⟦X⟧} (hy : y ∈ derivSpan k f m) :
    d⁄dX y ∈ derivSpan k f (m + 1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, rfl⟩ := hy
    rw [← Function.iterate_succ_apply' (d⁄dX)]
    exact iterate_mem_derivSpan (by omega)
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul q y hy' hy =>
    rw [derivative_polynomial_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (derivSpan_mono (Nat.le_succ m) hy'))
      (Submodule.smul_mem _ _ hy)

/-- If `y` agrees with `b • f⁽ᵐ⁾` modulo the lower derivatives, then `y⁽ʳ⁾` agrees with
`b • f⁽ᵐ⁺ʳ⁾` modulo the lower derivatives. -/
private theorem iterate_derivative_sub_smul_mem {b : k[X]} {m : ℕ} {y : K⟦X⟧}
    (hy : y - b • (d⁄dX)^[m] f ∈ derivSpan k f m) (r : ℕ) :
    (d⁄dX)^[r] y - b • (d⁄dX)^[m + r] f ∈ derivSpan k f (m + r) := by
  induction r with
  | zero => exact hy
  | succ r ih =>
    have key : (d⁄dX)^[r + 1] y - b • (d⁄dX)^[m + (r + 1)] f =
        d⁄dX ((d⁄dX)^[r] y - b • (d⁄dX)^[m + r] f) +
          Polynomial.derivative b • (d⁄dX)^[m + r] f := by
      rw [map_sub, derivative_polynomial_smul, Function.iterate_succ_apply',
        ← add_assoc m r 1, Function.iterate_succ_apply' _ (m + r)]
      abel
    rw [key, ← add_assoc]
    exact Submodule.add_mem _ (derivative_mem_derivSpan ih)
      (Submodule.smul_mem _ _ (iterate_mem_derivSpan (Nat.lt_succ_self _)))

/-- If a series `y` with vanishing `r`-th derivative is `b • f⁽ᵐ⁾` with `b ≠ 0` modulo the lower
derivatives of `f`, then `f` is D-finite. -/
private theorem isDFinite_of_sub_smul_mem {b : k[X]} (hb : b ≠ 0) {m r : ℕ} {y : K⟦X⟧}
    (hy : y - b • (d⁄dX)^[m] f ∈ derivSpan k f m) (hr : (d⁄dX)^[r] y = 0) :
    IsDFinite k f := by
  have h := iterate_derivative_sub_smul_mem hy r
  rw [hr, zero_sub, Submodule.neg_mem_iff] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  refine ⟨m + r, Fin.snoc (α := fun _ ↦ k[X]) (-c) b, by simpa using hb, ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp [hc]

/-- A series is D-finite over `k` iff it satisfies a linear differential equation with
coefficients in `k[X]`, nonzero leading coefficient and polynomial right side over `K`.
This allows polynomial error terms arising from initial values of recurrences.
See Stanley, *Enumerative Combinatorics*, vol. 2, 2nd ed., Proposition 6.4.1. -/
theorem isDFinite_iff_exists_inhomogeneous :
    IsDFinite k f ↔ ∃ (n : ℕ) (q : Fin (n + 1) → k[X]) (p : K[X]), q (Fin.last n) ≠ 0 ∧
      ∑ i, q i • (d⁄dX)^[i] f = (p : K⟦X⟧) := by
  constructor
  · rintro ⟨n, q, hq, h⟩
    exact ⟨n, q, 0, hq, by simpa using h⟩
  · rintro ⟨n, q, p, hq, h⟩
    refine isDFinite_of_sub_smul_mem hq (m := n) (y := (p : K⟦X⟧)) (r := p.natDegree + 1) ?_ ?_
    · rw [← h, Fin.sum_univ_castSucc, Fin.val_last, add_sub_cancel_right]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (iterate_mem_derivSpan i.isLt)
    · rw [iterate_derivative_coe, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _),
        Polynomial.coe_zero]

/-- **Falling factorial expansion.** If `P` has degree at most `e`, the series `∑ₘ P(m) aₘ Xᵐ`,
where `f = ∑ₘ aₘ Xᵐ`, is a `k[X]`-combination of `f, f', …, f⁽ᵉ⁾` whose coefficient on `f⁽ᵉ⁾` is
`P.coeff e • Xᵉ`. -/
private theorem exists_coeff_eq_eval_smul (f : K⟦X⟧) {e : ℕ} {P : k[X]} (hP : P.natDegree ≤ e) :
    ∃ G : K⟦X⟧, (∀ M : ℕ, coeff M G = P.eval (M : k) • coeff M f) ∧
      G - (Polynomial.C (P.coeff e) * Polynomial.X ^ e) • (d⁄dX)^[e] f ∈ derivSpan k f e := by
  induction e generalizing P with
  | zero =>
    refine ⟨(Polynomial.C (P.coeff 0) * Polynomial.X ^ 0) • (d⁄dX)^[0] f, fun M ↦ ?_, by simp⟩
    rw [mul_smul, polynomial_C_smul, polynomial_X_pow_smul, coeff_smul,
      coeff_X_pow_mul_iterate_derivative, Polynomial.eq_C_of_natDegree_le_zero hP]
    simp
  | succ e ih =>
    set a := P.coeff (e + 1)
    set P' := P - Polynomial.C a * descPochhammer k (e + 1) with hP'_def
    have hd := descPochhammer_natDegree k (e + 1)
    have hP' : P'.natDegree ≤ e := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rcases (Nat.succ_le_of_lt hN).eq_or_lt with rfl | hN
      · have h1 := (monic_descPochhammer k (e + 1)).coeff_natDegree
        rw [hd] at h1
        rw [hP'_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul, h1, mul_one, sub_self]
      · rw [hP'_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt hN),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact hN), mul_zero, sub_zero]
    obtain ⟨G, hG, hGmem⟩ := ih hP'
    refine ⟨G + (Polynomial.C a * Polynomial.X ^ (e + 1)) • (d⁄dX)^[e + 1] f, fun M ↦ ?_, ?_⟩
    · rw [map_add, hG, mul_smul, polynomial_C_smul, polynomial_X_pow_smul, coeff_smul,
        coeff_X_pow_mul_iterate_derivative, hP'_def,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        descPochhammer_eval_eq_descFactorial]
      simp only [Algebra.smul_def, map_sub, map_mul, map_natCast]
      ring
    · rw [add_sub_cancel_right]
      have hmem := Submodule.add_mem _ (derivSpan_mono (Nat.le_succ e) hGmem)
        (Submodule.smul_mem _ (Polynomial.C (P'.coeff e) * Polynomial.X ^ e)
          (iterate_mem_derivSpan (f := f) (Nat.lt_succ_self e)))
      rwa [sub_add_cancel] at hmem

/-- If the series `G t` have coefficients `q t (M - t) • aₘ`, where the `q t` give a recurrence for
the coefficients `aₘ` of `f`, then `∑ t, Xʳ⁻ᵗ • G t` has no coefficients of index `r` or more, so
its `r`-th derivative vanishes. -/
private theorem iterate_derivative_sum_X_pow_smul_eq_zero {r : ℕ} {q : Fin (r + 1) → k[X]}
    (h : ∀ n : ℕ, ∑ i, (q i).eval (n : k) • coeff (n + i) f = 0) {G : Fin (r + 1) → K⟦X⟧}
    (hG : ∀ t M, coeff M (G t) = (Polynomial.taylor (-(t : k)) (q t)).eval (M : k) • coeff M f) :
    (d⁄dX)^[r] (∑ t : Fin (r + 1), (Polynomial.X ^ (r - (t : ℕ)) : k[X]) • G t) = 0 := by
  ext M
  rw [coeff_iterate_derivative, map_zero]
  suffices hM : coeff (M + r)
      (∑ t : Fin (r + 1), (Polynomial.X ^ (r - (t : ℕ)) : k[X]) • G t) = 0 by
    rw [hM, mul_zero]
  rw [map_sum, ← h M]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have ht := t.isLt
  rw [polynomial_X_pow_smul, coeff_X_pow_mul']
  simp only [show r - (t : ℕ) ≤ M + r by omega, ↓reduceIte]
  rw [show M + r - (r - t) = M + t by omega, hG, Polynomial.taylor_eval]
  push_cast
  rw [add_neg_cancel_right]

/-- A series whose coefficients satisfy a polynomial recurrence with nonzero leading coefficient
is D-finite. -/
private theorem isDFinite_of_recurrence {r : ℕ} {q : Fin (r + 1) → k[X]}
    (hq : q (Fin.last r) ≠ 0) (h : ∀ n : ℕ, ∑ i, (q i).eval (n : k) • coeff (n + i) f = 0) :
    IsDFinite k f := by
  classical
  set e := Finset.univ.sup fun t ↦ (q t).natDegree
  have hle : ∀ t, (q t).natDegree ≤ e := fun t ↦
    Finset.le_sup (f := fun t ↦ (q t).natDegree) (Finset.mem_univ t)
  -- The series `G t` has coefficients `q t (M - t) • aₘ`.
  choose G hG hGmem using fun t : Fin (r + 1) ↦ exists_coeff_eq_eval_smul (k := k) f
    (P := Polynomial.taylor (-(t : k)) (q t)) ((Polynomial.natDegree_taylor _ _).trans_le (hle t))
  set c : Fin (r + 1) → k := fun t ↦ (Polynomial.taylor (-(t : k)) (q t)).coeff e
  refine isDFinite_of_sub_smul_mem
    (y := ∑ t : Fin (r + 1), (Polynomial.X ^ (r - (t : ℕ)) : k[X]) • G t)
    (b := ∑ t : Fin (r + 1), Polynomial.C (c t) * Polynomial.X ^ (r - (t : ℕ) + e))
    (m := e) (r := r) ?_ ?_ ?_
  · -- Some `q t` of maximal degree `e` is nonzero, and its leading coefficient survives.
    obtain ⟨t₀, -, ht₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun t ↦ (q t).natDegree
    obtain ⟨t₁, ht₁, hdeg⟩ : ∃ t, q t ≠ 0 ∧ (q t).natDegree = e := by
      by_cases h0 : q t₀ = 0
      · exact ⟨Fin.last r, hq, le_antisymm (hle _) (by simp [e, ht₀, h0])⟩
      · exact ⟨t₀, h0, ht₀.symm⟩
    have hc : c t₁ ≠ 0 := by
      simpa only [c, ← hdeg, Polynomial.coeff_taylor_natDegree] using
        Polynomial.leadingCoeff_ne_zero.mpr ht₁
    intro hb
    have hcoeff := congrArg (fun p : k[X] ↦ p.coeff (r - t₁ + e)) hb
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single t₁ (fun t _ ht ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (Fin.ext (by omega)) ht) (by simp)] at hcoeff
    exact hc (by simpa using hcoeff)
  · have hsum : ∑ t : Fin (r + 1), (Polynomial.X ^ (r - (t : ℕ)) : k[X]) • G t -
        (∑ t : Fin (r + 1), Polynomial.C (c t) * Polynomial.X ^ (r - (t : ℕ) + e)) •
          (d⁄dX)^[e] f =
        ∑ t : Fin (r + 1), (Polynomial.X ^ (r - (t : ℕ)) : k[X]) •
          (G t - (Polynomial.C (c t) * Polynomial.X ^ e) • (d⁄dX)^[e] f) := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [smul_sub, smul_smul, pow_add, mul_left_comm]
    rw [hsum]
    exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (hGmem t)
  · exact iterate_derivative_sum_X_pow_smul_eq_zero h hG

/-- For `p` of degree at most `d`, the coefficient of `Xᴺ⁺ᵈ` in `p • f⁽ⁱ⁾` is a combination of the
coefficients `a_{N + d - j + i}`, `j ≤ d`, of `f`. -/
private theorem coeff_add_smul_iterate_derivative (f : K⟦X⟧) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (i N : ℕ) :
    coeff (N + d) (p • (d⁄dX)^[i] f) = ∑ j : Fin (d + 1),
      (p.coeff j * ((N + (d - j + i)).descFactorial i : k)) • coeff (N + (d - j + i)) f := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp),
    ← Fin.sum_univ_eq_sum_range, Finset.sum_smul, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := j.isLt
  rw [mul_smul (Polynomial.C _), polynomial_C_smul, polynomial_X_pow_smul, coeff_smul,
    coeff_X_pow_mul']
  simp only [show (j : ℕ) ≤ N + d by omega, ↓reduceIte]
  rw [coeff_iterate_derivative_eq_descFactorial, show N + d - j + i = N + (d - j + i) by omega,
    mul_smul, Algebra.smul_def (A := K) ((N + (d - j + i)).descFactorial i : k), map_natCast]

/-- In a differential equation `∑ i ≤ n, pᵢ • f⁽ⁱ⁾ = 0` whose coefficients have degree at most `d`,
the term `pᵢⱼ Xʲ f⁽ⁱ⁾` contributes to the coefficient recurrence at the shift `d - j + i`. -/
private def recurrenceShift (n d : ℕ) (x : Fin (n + 1) × Fin (d + 1)) : Fin (d + n + 1) :=
  ⟨d - x.2 + x.1, by omega⟩

/-- The polynomial coefficient at shift `t` of the coefficient recurrence attached to the
differential equation `∑ i ≤ n, pᵢ • f⁽ⁱ⁾ = 0`, when every `pᵢ` has degree at most `d`. -/
private noncomputable def recurrencePoly {n : ℕ} (p : Fin (n + 1) → k[X]) (d : ℕ)
    (t : Fin (d + n + 1)) : k[X] :=
  ∑ x with recurrenceShift n d x = t,
    Polynomial.C ((p x.1).coeff x.2) * Polynomial.taylor (t : k) (descPochhammer k x.1)

/-- The recurrence attached to a differential equation with nonzero leading coefficient is
nontrivial: the leading coefficient of `pₙ` is the coefficient of degree `n` of one of its
polynomials. -/
private theorem recurrencePoly_ne_zero {n d : ℕ} {p : Fin (n + 1) → k[X]}
    (hp : p (Fin.last n) ≠ 0) (hle : (p (Fin.last n)).natDegree ≤ d) :
    recurrencePoly p d ≠ 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (d + 1), (j₀ : ℕ) = (p (Fin.last n)).natDegree :=
    ⟨⟨_, Nat.lt_succ_of_le hle⟩, rfl⟩
  intro hq
  have hcoeff := congrArg (fun p : k[X] ↦ p.coeff n)
    (congrFun hq (recurrenceShift n d (Fin.last n, j₀)))
  simp only [recurrencePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Pi.zero_apply,
    Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single (Fin.last n, j₀)] at hcoeff
  · have h1 := Polynomial.coeff_taylor_natDegree
      (r := ((recurrenceShift n d (Fin.last n, j₀) : ℕ) : k)) (f := descPochhammer k n)
    rw [descPochhammer_natDegree, (monic_descPochhammer k n).leadingCoeff] at h1
    rw [Fin.val_last, h1, mul_one, hj₀] at hcoeff
    exact hp (Polynomial.leadingCoeff_eq_zero.mp hcoeff)
  · rintro x hx hne
    rw [Finset.mem_filter] at hx
    by_cases hx1 : x.1 = Fin.last n
    · refine absurd (Prod.ext hx1 (Fin.ext (show (x.2 : ℕ) = j₀ from ?_))) hne
      have h2 : d - (x.2 : ℕ) + x.1 = d - j₀ + n := congrArg Fin.val hx.2
      rw [hx1, Fin.val_last] at h2
      have := x.2.isLt
      have := j₀.isLt
      omega
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (p := Polynomial.taylor _ (descPochhammer k x.1)), mul_zero]
      rw [Polynomial.natDegree_taylor, descPochhammer_natDegree]
      exact lt_of_le_of_ne (Nat.lt_succ_iff.mp x.1.isLt) (fun h ↦ hx1 (Fin.ext h))
  · simp

/-- The left side of the recurrence attached to `∑ i ≤ n, pᵢ • f⁽ⁱ⁾` at `N` is the coefficient of
`Xᴺ⁺ᵈ` in that sum. -/
private theorem sum_eval_recurrencePoly_smul {n d : ℕ} {p : Fin (n + 1) → k[X]}
    (hle : ∀ i, (p i).natDegree ≤ d) (N : ℕ) :
    ∑ t, (recurrencePoly p d t).eval (N : k) • coeff (N + t) f =
      coeff (N + d) (∑ i, p i • (d⁄dX)^[i] f) := by
  classical
  rw [map_sum]
  calc ∑ t, (recurrencePoly p d t).eval (N : k) • coeff (N + t) f
      = ∑ t, ∑ x with recurrenceShift n d x = t, ((p x.1).coeff x.2 *
          ((N + recurrenceShift n d x : ℕ).descFactorial x.1 : k)) •
            coeff (N + recurrenceShift n d x) f := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [recurrencePoly, Polynomial.eval_finsetSum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.mp hx).2, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.taylor_eval, ← descPochhammer_eval_eq_descFactorial, Nat.cast_add]
    _ = ∑ x : Fin (n + 1) × Fin (d + 1), ((p x.1).coeff x.2 *
          ((N + recurrenceShift n d x : ℕ).descFactorial x.1 : k)) •
            coeff (N + recurrenceShift n d x) f :=
        Finset.sum_fiberwise _ (recurrenceShift n d) fun x ↦ ((p x.1).coeff x.2 *
          ((N + recurrenceShift n d x : ℕ).descFactorial x.1 : k)) •
            coeff (N + recurrenceShift n d x) f
    _ = ∑ i, coeff (N + d) (p i • (d⁄dX)^[i] f) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ ↦
          (coeff_add_smul_iterate_derivative f (hle i) i N).symm

/-- The coefficients of a D-finite series satisfy a nontrivial polynomial recurrence. -/
private theorem exists_recurrence_of_isDFinite (hf : IsDFinite k f) :
    ∃ (r : ℕ) (q : Fin (r + 1) → k[X]), q ≠ 0 ∧
      ∀ n : ℕ, ∑ i, (q i).eval (n : k) • coeff (n + i) f = 0 := by
  obtain ⟨n, p, hp, h⟩ := hf
  have hle : ∀ i, (p i).natDegree ≤ Finset.univ.sup fun i ↦ (p i).natDegree := fun i ↦
    Finset.le_sup (f := fun i ↦ (p i).natDegree) (Finset.mem_univ i)
  refine ⟨_, recurrencePoly p _, recurrencePoly_ne_zero hp (hle _), fun N ↦ ?_⟩
  rw [sum_eval_recurrencePoly_smul hle, h, map_zero]

variable (k) in
/-- A sequence `a : ℕ → K` is P-recursive over `k` if `∑ i ≤ r, qᵢ(n) a(n + i) = 0` for every `n`,
with `qᵢ ∈ k[X]` and `q_r ≠ 0`, the polynomials evaluated at `(n : k)`. -/
def _root_.TauCeti.IsPRecursive (a : ℕ → K) : Prop :=
  ∃ (r : ℕ) (q : Fin (r + 1) → k[X]), q (Fin.last r) ≠ 0 ∧
    ∀ n : ℕ, ∑ i, (q i).eval (n : k) • a (n + i) = 0

/-- The defining property of `TauCeti.IsPRecursive`. -/
theorem _root_.TauCeti.isPRecursive_iff {a : ℕ → K} :
    TauCeti.IsPRecursive k a ↔ ∃ (r : ℕ) (q : Fin (r + 1) → k[X]), q (Fin.last r) ≠ 0 ∧
      ∀ n : ℕ, ∑ i, (q i).eval (n : k) • a (n + i) = 0 :=
  Iff.rfl

/-- **D-finite series are P-recursive.** A power series `f = ∑ aₙ Xⁿ` is D-finite over `k` exactly
when its coefficient sequence is P-recursive over `k`: it satisfies a linear recurrence
`∑ i ≤ r, qᵢ(n) aₙ₊ᵢ = 0` for every `n`, with polynomial coefficients `qᵢ ∈ k[X]` and nonzero
leading coefficient `q_r`. -/
theorem isDFinite_iff_isPRecursive :
    IsDFinite k f ↔ TauCeti.IsPRecursive k (fun n ↦ coeff n f) := by
  refine ⟨fun hf ↦ ?_, fun ⟨_, _, hq, h⟩ ↦ isDFinite_of_recurrence hq h⟩
  obtain ⟨r, q, hq, h⟩ := exists_recurrence_of_isDFinite hf
  -- A nontrivial recurrence can be shortened to one with nonzero leading coefficient.
  exact TauCeti.exists_last_ne_zero_of_ne_zero (P := fun r (q : Fin (r + 1) → k[X]) ↦
    ∀ n : ℕ, ∑ i, (q i).eval (n : k) • coeff (n + i) f = 0)
    (fun _ _ hlast h n ↦ by simpa [Fin.sum_univ_castSucc, hlast] using h n) hq h

end Recurrence

variable (k) in
/-- The geometric series `∑ aⁿ Xⁿ` with ratio `a ∈ k` is D-finite over `k`: its coefficients
satisfy the recurrence `aₙ₊₁ - a aₙ = 0`. -/
@[simp]
theorem isDFinite_mk_pow (a : k) : IsDFinite k (mk fun n ↦ algebraMap k K a ^ n) :=
  isDFinite_iff_isPRecursive.mpr ⟨1, ![Polynomial.C (-a), 1], by simp, fun n ↦ by
    simp only [Nat.reduceAdd, map_neg, coeff_mk, Algebra.smul_def, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Polynomial.eval_neg, Polynomial.eval_C, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, add_zero, neg_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.eval_one, map_one, Nat.mod_succ, pow_succ, one_mul]
    ring⟩

/-- Scalar multiplication by any element of `K` preserves D-finiteness over `k`. -/
protected theorem IsDFinite.smul {f : K⟦X⟧} (hf : IsDFinite k f) (c : K) :
    IsDFinite k (c • f) := by
  have h : c • f = (Polynomial.C c : K⟦X⟧) * f := by
    ext n
    simp [Polynomial.coe_C]
  rw [h]
  exact (isDFinite_polynomial k (Polynomial.C c)).mul hf

/-- Dropping the constant term and dividing by `X` preserves and reflects D-finiteness. -/
@[simp]
theorem isDFinite_mk_coeff_add_one_iff {f : K⟦X⟧} :
    IsDFinite k (mk fun n ↦ coeff (n + 1) f) ↔ IsDFinite k f := by
  refine ⟨fun hg ↦ ?_, fun hf ↦ ?_⟩
  · rw [eq_X_mul_shift_add_const f, ← Polynomial.coe_X, ← Polynomial.coe_C]
    exact ((isDFinite_polynomial k _).mul hg).add (isDFinite_polynomial k _)
  · obtain ⟨r, q, hq, h⟩ := isDFinite_iff_isPRecursive.mp hf
    refine isDFinite_iff_isPRecursive.mpr
      ⟨r, fun i ↦ Polynomial.taylor 1 (q i), (Polynomial.taylor_eq_zero 1 _).not.mpr hq, fun n ↦ ?_⟩
    -- unfolding `IsPRecursive` leaves the coefficient sequences as unreduced lambdas
    beta_reduce at h ⊢
    have hn := h (n + 1)
    convert hn using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.taylor_eval, coeff_mk, Nat.cast_add, Nat.cast_one, add_comm (n : k) 1]
    exact congrArg (fun m ↦ _ • coeff m f) (by omega)

/-- Shifting the coefficient sequence by `m` preserves and reflects D-finiteness. -/
@[simp]
theorem isDFinite_mk_coeff_add_iff {f : K⟦X⟧} (m : ℕ) :
    IsDFinite k (mk fun n ↦ coeff (n + m) f) ↔ IsDFinite k f := by
  induction m with
  | zero =>
    have h0 : (mk fun n ↦ coeff (n + 0) f) = f := by ext n; simp
    rw [h0]
  | succ m ih =>
    have hsucc : (mk fun n ↦ coeff (n + (m + 1)) f) =
        mk fun n ↦ coeff (n + 1) (mk fun l ↦ coeff (l + m) f) := by
      ext n
      simp [Nat.add_assoc, Nat.add_comm 1 m]
    rw [hsucc, isDFinite_mk_coeff_add_one_iff, ih]

/-- Shifting the coefficient sequence of a D-finite series by `m` gives a D-finite series. -/
protected theorem IsDFinite.mk_coeff_add {f : K⟦X⟧} (hf : IsDFinite k f) (m : ℕ) :
    IsDFinite k (mk fun n ↦ coeff (n + m) f) :=
  (isDFinite_mk_coeff_add_iff m).mpr hf

/-- Rescaling the variable by an element `c ∈ k` preserves D-finiteness over `k`. -/
protected theorem IsDFinite.rescale {f : K⟦X⟧} (hf : IsDFinite k f) (c : k) :
    IsDFinite k (rescale (algebraMap k K c) f) := by
  obtain ⟨r, q, hq, h⟩ := isDFinite_iff_isPRecursive.mp hf
  refine isDFinite_iff_isPRecursive.mpr
    ⟨r, fun i ↦ Polynomial.C (c ^ (r - (i : ℕ))) * q i, ?_, fun n ↦ ?_⟩
  · simpa using hq
  · calc ∑ i : Fin (r + 1), (Polynomial.C (c ^ (r - (i : ℕ))) * q i).eval (n : k) •
          coeff (n + i) (rescale (algebraMap k K c) f)
        = ∑ i : Fin (r + 1), (c ^ (n + r)) • ((q i).eval (n : k) • coeff (n + i) f) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi := i.isLt
          have hexp : r - (i : ℕ) + (n + (i : ℕ)) = n + r := by omega
          rw [Polynomial.eval_mul, Polynomial.eval_C, coeff_rescale, ← map_pow,
            ← Algebra.smul_def, smul_smul, smul_smul]
          exact congrArg (· • coeff (n + i) f) (by rw [mul_right_comm, ← pow_add, hexp])
      _ = (c ^ (n + r)) • ∑ i : Fin (r + 1), (q i).eval (n : k) • coeff (n + i) f := by
          rw [← Finset.smul_sum]
      _ = 0 := by rw [h n, smul_zero]

/-- Applying a ring homomorphism `σ : K →+* K'` compatible with `σ₀ : k →+* k'` preserves
D-finiteness. -/
protected theorem IsDFinite.map {k' K' : Type*} [Field k'] [CommRing K'] [Algebra k' K']
    {f : K⟦X⟧} (hf : IsDFinite k f) (σ₀ : k →+* k') (σ : K →+* K')
    (hσ : ∀ x, σ (algebraMap k K x) = algebraMap k' K' (σ₀ x)) :
    IsDFinite k' (map σ f) := by
  obtain ⟨r, q, hq, h⟩ := isDFinite_iff_isPRecursive.mp hf
  refine isDFinite_iff_isPRecursive.mpr ⟨r, fun i ↦ (q i).map σ₀,
    (Polynomial.map_ne_zero_iff σ₀.injective).mpr hq, fun n ↦ ?_⟩
  -- unfolding `IsPRecursive` leaves the coefficient sequences as unreduced lambdas
  beta_reduce at h ⊢
  have hn := congrArg σ (h n)
  rw [_root_.map_zero, map_sum] at hn
  rw [← hn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heval : Polynomial.eval₂ σ₀ (σ₀ (n : k)) (q i) = σ₀ ((q i).eval (n : k)) := by simp
  rw [Polynomial.eval_map, ← _root_.map_natCast σ₀ n, heval, coeff_map, Algebra.smul_def,
    Algebra.smul_def, _root_.map_mul, hσ]

/-- Scalar multiplication by a nonzero polynomial `p ∈ k[X]` preserves and reflects D-finiteness
over `k`. -/
theorem isDFinite_polynomial_smul_iff {p : k[X]} (hp : p ≠ 0) {f : K⟦X⟧} :
    IsDFinite k (p • f) ↔ IsDFinite k f := by
  refine ⟨fun ⟨n, q, hq, h⟩ ↦ ?_, fun hf ↦ ?_⟩
  · have h0 : p • f - p • (d⁄dX)^[0] f ∈ derivSpan k f 0 := by simp
    have hiter (j : ℕ) : (d⁄dX)^[j] (p • f) - p • (d⁄dX)^[j] f ∈ derivSpan k f j := by
      simpa using iterate_derivative_sub_smul_mem h0 j
    have hlt (j : Fin n) : (d⁄dX)^[j] (p • f) ∈ derivSpan k f n := by
      rw [← sub_add_cancel ((d⁄dX)^[j] (p • f)) (p • (d⁄dX)^[j] f)]
      exact Submodule.add_mem _ (derivSpan_mono j.isLt.le (hiter j))
        (Submodule.smul_mem _ p (iterate_mem_derivSpan j.isLt))
    refine isDFinite_of_sub_smul_mem (mul_ne_zero hq hp) (m := n) (r := 0) (y := 0) ?_ rfl
    have hsplit : (0 : K⟦X⟧) - (q (Fin.last n) * p) • (d⁄dX)^[n] f =
        (∑ j : Fin n, q j.castSucc • (d⁄dX)^[j] (p • f)) +
          q (Fin.last n) • ((d⁄dX)^[n] (p • f) - p • (d⁄dX)^[n] f) := by
      rw [← h, Fin.sum_univ_castSucc, Fin.val_last, mul_smul, add_sub_assoc, smul_sub]
      simp only [Fin.val_castSucc]
    rw [hsplit]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hlt j))
      (Submodule.smul_mem _ _ (hiter n))
  · rw [Algebra.smul_def]
    exact (isDFinite_algebraMap p).mul hf

/-- Multiplying by the image of a nonzero polynomial `p ∈ k[X]` preserves and reflects
D-finiteness over `k`. -/
theorem isDFinite_algebraMap_mul_iff {p : k[X]} (hp : p ≠ 0) {f : K⟦X⟧} :
    IsDFinite k (algebraMap k[X] K⟦X⟧ p * f) ↔ IsDFinite k f := by
  rw [← Algebra.smul_def]
  exact isDFinite_polynomial_smul_iff hp

/-- Multiplying by `1 - X` preserves and reflects D-finiteness over `k`. -/
@[simp]
theorem isDFinite_one_sub_X_mul_iff {f : K⟦X⟧} :
    IsDFinite k ((1 - X) * f) ↔ IsDFinite k f := by
  have hp : (1 - Polynomial.X : k[X]) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : k) ≠ 0) (by simpa using congrArg (fun q : k[X] ↦ q.coeff 0) h)
  simpa [algebraMap_apply'] using isDFinite_algebraMap_mul_iff (K := K) hp (f := f)

end PowerSeries
