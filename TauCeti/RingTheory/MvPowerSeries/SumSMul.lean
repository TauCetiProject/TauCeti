/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Power series of operators applied to a vector

Let `S` be a semiring, not necessarily commutative, and let `M` be an `S`-module. A power series
`Z = ∑_ν Z_ν t^ν` over `S` is a family of operators on `M`. If `Z_ν m = 0` for all but finitely many
`ν`, then the value of `Z` at `t = 1` can be applied to `m`. This file defines the result
`Z.sumSMul m = ∑_ν Z_ν m`, and proves that it is compatible with products of power series.

The compatibility `(Z W) m = Z (W m)` holds when `W_ν m = 0` for all but finitely many `ν` and
`Z_μ W_ν m = 0` for all but finitely many pairs `(μ, ν)`. Both conditions follow from a condition on
degrees (`MvPowerSeries.finite_smul_ne_zero_of_mem`,
`MvPowerSeries.finite_smul_smul_ne_zero_of_graded`): if the coefficients of degree `ν` of
`Z` and of `W` lie in `T ν`, where `T μ * T ν ⊆ T (μ + ν)`, and `T ν` kills `m` for all but finitely
many `ν`.

An example is the quasi-R-matrix of a quantized enveloping algebra. It is an infinite sum of
elements of a tensor square, and only finitely many of its terms act nontrivially on a given vector
of a suitable module.

## Main definitions

* `MvPowerSeries.sumSMul`: the sum `∑_ν Z_ν m`. It is `0` if infinitely many terms are nonzero.

## Main results

* `MvPowerSeries.sumSMul_eq_sum`: `Z.sumSMul m` as a finite sum.
* `MvPowerSeries.mul_sumSMul`: `(Z W) m = Z (W m)`, if `W_ν m = 0` for all but finitely many `ν` and
  `Z_μ W_ν m = 0` for all but finitely many pairs `(μ, ν)`.
* `MvPowerSeries.mul_sumSMul_of_graded`: `(Z W) m = Z (W m)`, for `Z` and `W` homogeneous for a
  grading in which all but finitely many degrees kill `m`.
* `MvPowerSeries.mul_monomial_sumSMul`, `MvPowerSeries.monomial_mul_sumSMul`: products with
  monomials. The second needs `Z_μ m = 0` for all but finitely many `μ`.
* `MvPowerSeries.map_sumSMul`: compatibility with semilinear maps, if `Z_ν m = 0` for all but
  finitely many `ν`.
-/

public section

open Finset Function

namespace MvPowerSeries

variable {σ S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]

/-- The sum `∑_ν Z_ν m` of the coefficients of a power series `Z` applied to a vector `m`. It is
`0` if `Z_ν m ≠ 0` for infinitely many `ν`. -/
noncomputable def sumSMul (Z : MvPowerSeries σ S) (m : M) : M :=
  ∑ᶠ ν, coeff ν Z • m

theorem sumSMul_def (Z : MvPowerSeries σ S) (m : M) : Z.sumSMul m = ∑ᶠ ν, coeff ν Z • m := (rfl)

@[simp] theorem sumSMul_zero (Z : MvPowerSeries σ S) : Z.sumSMul (0 : M) = 0 := by
  simp [sumSMul_def]

@[simp] theorem zero_sumSMul (m : M) : (0 : MvPowerSeries σ S).sumSMul m = 0 := by
  simp [sumSMul_def]

/-- `Z.sumSMul m` is the sum over any finite set that contains every `ν` with `Z_ν m ≠ 0`. -/
theorem sumSMul_eq_sum {Z : MvPowerSeries σ S} {m : M} {s : Finset (σ →₀ ℕ)}
    (hs : (support fun ν => coeff ν Z • m) ⊆ s) : Z.sumSMul m = ∑ ν ∈ s, coeff ν Z • m :=
  finsum_eq_sum_of_support_subset _ hs

/-- `Z.sumSMul m` is `0` by convention if `Z_ν m ≠ 0` for infinitely many `ν`. -/
theorem sumSMul_of_infinite {Z : MvPowerSeries σ S} {m : M}
    (h : (support fun ν => coeff ν Z • m).Infinite) : Z.sumSMul m = 0 :=
  finsum_of_infinite_support h

/-- `Z.sumSMul m = Z_ν m`, if `Z_μ m = 0` for all `μ ≠ ν`. -/
theorem sumSMul_eq_single {Z : MvPowerSeries σ S} {m : M} (ν : σ →₀ ℕ)
    (h : ∀ μ, μ ≠ ν → coeff μ Z • m = 0) : Z.sumSMul m = coeff ν Z • m :=
  finsum_eq_single _ ν h

@[simp] theorem monomial_sumSMul (ν : σ →₀ ℕ) (s : S) (m : M) :
    (monomial ν s).sumSMul m = s • m := by
  classical
  rw [sumSMul_eq_single ν fun μ hμ => by rw [coeff_monomial_ne hμ, zero_smul],
    coeff_monomial_same]

@[simp] theorem C_sumSMul (s : S) (m : M) : (C s : MvPowerSeries σ S).sumSMul m = s • m := by
  rw [← monomial_zero_eq_C_apply, monomial_sumSMul]

@[simp] theorem one_sumSMul (m : M) : (1 : MvPowerSeries σ S).sumSMul m = m := by
  rw [← map_one (C (σ := σ) (R := S)), C_sumSMul, one_smul]

theorem add_sumSMul {Z W : MvPowerSeries σ S} {m : M}
    (hZ : (support fun ν => coeff ν Z • m).Finite) (hW : (support fun ν => coeff ν W • m).Finite) :
    (Z + W).sumSMul m = Z.sumSMul m + W.sumSMul m := by
  simp only [sumSMul_def, map_add, add_smul]
  exact finsum_add_distrib hZ hW

theorem sumSMul_add {Z : MvPowerSeries σ S} {m n : M}
    (hm : (support fun ν => coeff ν Z • m).Finite) (hn : (support fun ν => coeff ν Z • n).Finite) :
    Z.sumSMul (m + n) = Z.sumSMul m + Z.sumSMul n := by
  simp only [sumSMul_def, smul_add]
  exact finsum_add_distrib hm hn

/-- **Products act by composition**: `(Z W) m = Z (W m)`, if `W_ν m = 0` for all but finitely many
`ν` and `Z_μ W_ν m = 0` for all but finitely many pairs `(μ, ν)`. -/
theorem mul_sumSMul {Z W : MvPowerSeries σ S} {m : M}
    (hW : (support fun ν => coeff ν W • m).Finite)
    (h : (support fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => coeff p.1 Z • coeff p.2 W • m).Finite) :
    (Z * W).sumSMul m = Z.sumSMul (W.sumSMul m) := by
  classical
  set g : (σ →₀ ℕ) × (σ →₀ ℕ) → M := fun p => coeff p.1 Z • coeff p.2 W • m
  have hr : Z.sumSMul (W.sumSMul m) = ∑ p ∈ h.toFinset, g p := by
    rw [← finsum_eq_sum_of_support_toFinset_subset _ h subset_rfl, finsum_curry _ h]
    simp only [sumSMul_def, smul_finsum' _ hW, g]
  have hl (ν : σ →₀ ℕ) :
      coeff ν (Z * W) • m = ∑ p ∈ h.toFinset with p.1 + p.2 = ν, g p := by
    rw [coeff_mul, sum_smul]
    simp only [mul_smul]
    refine (sum_subset (fun p hp => mem_antidiagonal.2 (mem_filter.1 hp).2) fun p hp hp' => ?_).symm
    by_contra hne
    exact hp' (mem_filter.2 ⟨h.mem_toFinset.2 hne, mem_antidiagonal.1 hp⟩)
  rw [hr, sumSMul_def, funext hl, finsum_eq_sum_of_support_subset _
    (h.toFinset.support_of_fiberwise_sum_subset_image g fun p => p.1 + p.2)]
  exact sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem _ hp) _

/-- `(Z · s t^ν) m = Z (s m)`. The nonzero terms on the two sides correspond, so no finiteness
hypothesis is needed. -/
@[simp]
theorem mul_monomial_sumSMul (Z : MvPowerSeries σ S) (ν : σ →₀ ℕ) (s : S) (m : M) :
    (Z * monomial ν s).sumSMul m = Z.sumSMul (s • m) := by
  classical
  have hs : (support fun μ => coeff μ (Z * monomial ν s) • m) ⊆ Set.range (· + ν) := by
    refine fun μ hμ => by_contra fun hne => hμ ?_
    have hle : ¬ν ≤ μ := fun hle => hne ⟨μ - ν, tsub_add_cancel_of_le hle⟩
    simp only [coeff_mul_monomial, ite_eq_right hle, zero_smul]
  rw [sumSMul_def, sumSMul_def, ← Set.indicator_eq_self.2 hs, ← finsum_mem_def,
    finsum_mem_range (add_left_injective ν)]
  exact finsum_congr fun μ => by rw [coeff_add_mul_monomial, mul_smul]

/-- `(s t^ν · Z) m = s (Z m)`, if `Z_μ m = 0` for all but finitely many `μ`. -/
theorem monomial_mul_sumSMul {Z : MvPowerSeries σ S} {m : M} (ν : σ →₀ ℕ) (s : S)
    (h : (support fun μ => coeff μ Z • m).Finite) :
    (monomial ν s * Z).sumSMul m = s • Z.sumSMul m := by
  classical
  rw [mul_sumSMul h, monomial_sumSMul]
  refine (h.image fun μ => (ν, μ)).subset fun p hp => ?_
  have hp1 : p.1 = ν := by_contra fun hne => hp (by simp [coeff_monomial_ne hne])
  exact ⟨p.2, fun h0 => hp (by simp only [h0, smul_zero]), by rw [← hp1]⟩

/-- `(Z s) m = Z (s m)`. -/
@[simp]
theorem mul_C_sumSMul (Z : MvPowerSeries σ S) (s : S) (m : M) :
    (Z * C s).sumSMul m = Z.sumSMul (s • m) := by
  rw [← monomial_zero_eq_C_apply, mul_monomial_sumSMul]

/-- `(s Z) m = s (Z m)`, if `Z_μ m = 0` for all but finitely many `μ`. -/
theorem C_mul_sumSMul {Z : MvPowerSeries σ S} {m : M} (s : S)
    (h : (support fun μ => coeff μ Z • m).Finite) :
    (C s * Z).sumSMul m = s • Z.sumSMul m := by
  rw [← monomial_zero_eq_C_apply, monomial_mul_sumSMul 0 s h]

/-- Semilinear maps commute with the action: if `f (s m) = τ(s) f m`, and `Z_ν m = 0` for all but
finitely many `ν`, then `f (Z m) = τ(Z) (f m)`, where `τ(Z)` is the power series with coefficients
`τ(Z_ν)`. -/
theorem map_sumSMul {S' M' : Type*} [Semiring S'] [AddCommMonoid M'] [Module S' M'] {τ : S →+* S'}
    (f : M →ₛₗ[τ] M') {Z : MvPowerSeries σ S} {m : M}
    (h : (support fun ν => coeff ν Z • m).Finite) :
    f (Z.sumSMul m) = (map τ Z).sumSMul (f m) := by
  rw [sumSMul_def, sumSMul_def]
  refine (f.toAddMonoidHom.map_finsum h).trans (finsum_congr fun ν => ?_)
  simp

section Graded

variable {P : Type*} [SetLike P S] {T : (σ →₀ ℕ) → P} {m : M}

/-- If the coefficients of `Z` of degree `ν` lie in `T ν`, and `T ν` kills `m` for all but finitely
many `ν`, then `Z_ν m = 0` for all but finitely many `ν`. -/
theorem finite_smul_ne_zero_of_mem {Z : MvPowerSeries σ S} (hZ : ∀ ν, coeff ν Z ∈ T ν)
    (h : {ν | ∃ s ∈ T ν, s • m ≠ 0}.Finite) : (support fun ν => coeff ν Z • m).Finite :=
  h.subset fun ν hν => ⟨_, hZ ν, hν⟩

/-- If the coefficients of `Z` and `W` of degree `ν` lie in `T ν`, where `T μ * T ν ⊆ T (μ + ν)`,
and `T ν` kills `m` for all but finitely many `ν`, then `Z_μ W_ν m = 0` for all but finitely many
pairs `(μ, ν)`. -/
theorem finite_smul_smul_ne_zero_of_graded [SetLike.GradedMul T] {Z W : MvPowerSeries σ S}
    (hZ : ∀ ν, coeff ν Z ∈ T ν) (hW : ∀ ν, coeff ν W ∈ T ν)
    (h : {ν | ∃ s ∈ T ν, s • m ≠ 0}.Finite) :
    (support fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => coeff p.1 Z • coeff p.2 W • m).Finite := by
  classical
  refine (h.biUnion fun ν _ => (antidiagonal ν).finite_toSet).subset fun p hp => ?_
  refine Set.mem_biUnion (x := p.1 + p.2)
    ⟨_, SetLike.mul_mem_graded (hZ p.1) (hW p.2), ?_⟩ (by simp)
  rwa [mul_smul]

/-- Products act by composition, for power series that are homogeneous for a grading `T` such that
`T ν` kills `m` for all but finitely many `ν`. -/
theorem mul_sumSMul_of_graded [SetLike.GradedMul T] {Z W : MvPowerSeries σ S}
    (hZ : ∀ ν, coeff ν Z ∈ T ν) (hW : ∀ ν, coeff ν W ∈ T ν)
    (h : {ν | ∃ s ∈ T ν, s • m ≠ 0}.Finite) : (Z * W).sumSMul m = Z.sumSMul (W.sumSMul m) :=
  mul_sumSMul (finite_smul_ne_zero_of_mem hW h) (finite_smul_smul_ne_zero_of_graded hZ hW h)

end Graded

end MvPowerSeries
