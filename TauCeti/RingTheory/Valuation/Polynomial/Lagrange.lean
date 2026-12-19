/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Valuation.Integers

/-!
# Valuation bounds on polynomial coefficients via Lagrange interpolation

Over a field `K` equipped with a valuation `v : Valuation K Γ₀`, if `s : Finset ι` is a finite set
of integral nodes (`v (x i) ≤ 1`) whose pairwise differences are units (`v (x i - x j) = 1` for
`i ≠ j`), then every Lagrange basis polynomial `Lagrange.basis s x i` has integral coefficients
(`Valuation.coeff_lagrangeBasis_le_one`), and consequently any polynomial `P : Polynomial K` of
degree strictly less than `s.card` satisfies `v (P.coeff n) ≤ C` whenever `v (P.eval (x i)) ≤ C`
for all `i ∈ s` (`Valuation.coeff_le_of_eval_le`).

For ultrametric normed fields, the corresponding norm bound is the special case of
`Polynomial.norm_coeff_le_of_norm_eval_hasseDeriv_mul_pow_le` with all multiplicities `1` and
separation radius `1`.

## Provenance

Adapted and generalized from `New.norm_coeff_le_one_of_norm_eval_le_one` in `grh-lean`
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
file `grh/src/Lib/CM/Integrality/IntegralSections.lean`), generalized from `ℕ → ℂ_[p]` with
bound `1` to arbitrary valuations `Valuation K Γ₀`, arbitrary finite node sets `s : Finset ι` with
`P.degree < s.card`, and arbitrary upper bounds `C`.
-/

public section

open Polynomial

namespace Valuation

variable {K Γ₀ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- **Integrality of the Lagrange basis**: if the nodes `x j` (`j ∈ s`) are `v`-integral and their
pairwise differences are `v`-units, then every coefficient of the Lagrange basis polynomial
`Lagrange.basis s x i` (for `i ∈ s`) is `v`-integral. -/
theorem coeff_lagrangeBasis_le_one [DecidableEq ι] (v : Valuation K Γ₀) {s : Finset ι}
    {x : ι → K} (hx : ∀ i ∈ s, v (x i) ≤ 1)
    (hsub : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v (x i - x j) = 1) {i : ι} (hi : i ∈ s) (n : ℕ) :
    v ((Lagrange.basis s x i).coeff n) ≤ 1 := by
  let S : Subring (Polynomial K) := Polynomial.liftsRing v.integer.subtype
  have hC {a : K} (ha : v a ≤ 1) : Polynomial.C a ∈ S :=
    ⟨.C ⟨a, (v.mem_integer_iff a).mpr ha⟩, Polynomial.map_C _⟩
  have hX : Polynomial.X ∈ S := ⟨Polynomial.X, Polynomial.map_X _⟩
  have hmem : Lagrange.basis s x i ∈ S := by
    rw [Lagrange.basis]
    refine prod_mem fun j hj ↦ ?_
    have hj_s : j ∈ s := Finset.mem_of_mem_erase hj
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hinv : v (x i - x j)⁻¹ ≤ 1 := by
      rw [map_inv₀, hsub i hi j hj_s hne, inv_one]
    exact mul_mem (hC hinv) (sub_mem hX (hC (hx j hj_s)))
  obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).mp ((lifts_iff_liftsRing _ _).mpr hmem) n
  rw [← hc]
  exact (v.mem_integer_iff _).mp c.property

/-- **Lagrange interpolation valuation bound**: if `s` is a finite set of `v`-integral nodes whose
pairwise differences are `v`-units, and `P` has degree `< s.card` with `v (P.eval (x i)) ≤ C` for
every `i ∈ s`, then `v (P.coeff n) ≤ C` for every `n`. -/
theorem coeff_le_of_eval_le (v : Valuation K Γ₀) {s : Finset ι} {x : ι → K}
    (hx : ∀ i ∈ s, v (x i) ≤ 1) (hsub : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v (x i - x j) = 1)
    {P : Polynomial K} (hdeg : P.degree < s.card) {C : Γ₀}
    (hP : ∀ i ∈ s, v (P.eval (x i)) ≤ C) (n : ℕ) :
    v (P.coeff n) ≤ C := by
  classical
  have hinj : Set.InjOn x s := fun i hi j hj h ↦ by_contra fun hij ↦ by
    have h0 := hsub i hi j hj hij
    rw [h, sub_self, map_zero] at h0
    exact zero_ne_one h0
  rw [Lagrange.eq_interpolate hinj hdeg, Lagrange.interpolate_apply, finsetSum_coeff]
  refine v.map_sum_le fun i hi ↦ ?_
  rw [coeff_C_mul, map_mul]
  calc v (P.eval (x i)) * v ((Lagrange.basis s x i).coeff n)
      ≤ C * 1 := mul_le_mul' (hP i hi) (v.coeff_lagrangeBasis_le_one hx hsub hi n)
    _ = C := mul_one C

end Valuation
