/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.FieldDivision
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Vieta sums over multisets of indexed values

For a multiset `s` of indices, counted with multiplicity, and values `a : ι → R`, not necessarily
distinct, the weighted sums `∑_{i ∈ s} f(i) e_k(a(s ∖ i))` appear when the elementary symmetric
functions of a family of functions are differentiated. They extend the sums
`∑_{w ∈ s} f(w) e_k(s ∖ w)` over a multiset of values (`Multiset.sum_map_mul_esymm_erase_cons`) to
families with repeated indices.

## Main results

* `Multiset.sum_map_mul_esymm_map_erase`: Euler's identity
  `∑_{i ∈ s} a(i) e_k(a(s ∖ i)) = (k + 1) e_{k+1}(a(s))`.
* `Multiset.sum_map_esymm_map_erase_smul_add_smul`: Euler's identity with weights in a module,
  `∑_{i ∈ s} e_k(a(s ∖ i)) (a(i) ν + g(i) μ)` is
  `(k + 1) e_{k+1}(a(s)) ν + (∑_{i ∈ s} g(i) e_k(a(s ∖ i))) μ`.
* `Multiset.eq_zero_of_forall_sum_map_esymm_map_erase_smul_eq_zero`: if `a` is injective on `s`,
  the triangular system `∑_{i ∈ s} e_j(a(s ∖ i)) f(i) = 0`, `0 ≤ j < card s`, has only the zero
  solution in a vector space over a field of characteristic zero, repeated indices included.
-/

public section

namespace Multiset

open Polynomial

variable {ι : Type*} [DecidableEq ι]

/-- **Euler's identity for indexed values.** For a multiset `s` of indices and values `a : ι → R`,
`∑_{i ∈ s} a(i) e_k(a(s ∖ i)) = (k + 1) e_{k+1}(a(s))`. Indices are counted with multiplicity, and
the values need not be distinct. -/
theorem sum_map_mul_esymm_map_erase {R : Type*} [CommSemiring R] (s : Multiset ι) (a : ι → R)
    (k : ℕ) :
    (s.map fun i ↦ a i * ((s.erase i).map a).esymm k).sum = (k + 1) * (s.map a).esymm (k + 1) := by
  induction s using Multiset.induction_on generalizing k with
  | empty => rw [map_zero, map_zero, sum_zero, esymm_of_card_lt (by simp), mul_zero]
  | cons i₁ t ih =>
    have h (k : ℕ) : (t.map fun i ↦ a i * (((i₁ ::ₘ t).erase i).map a).esymm k) =
        t.map fun i ↦ a i * (a i₁ ::ₘ (t.erase i).map a).esymm k :=
      map_congr rfl fun i hi ↦ by rw [erase_cons_tail_of_mem hi, map_cons]
    rw [map_cons, sum_cons, erase_cons_head, h, map_cons]
    cases k with
    | zero =>
      have := ih 0
      simp only [esymm_zero, mul_one, zero_add] at this ⊢
      rw [this, Multiset.esymm_cons, esymm_zero]
      ring
    | succ k =>
      have hs : (t.map fun i ↦ a i * (a i₁ ::ₘ (t.erase i).map a).esymm (k + 1)) =
          t.map fun i ↦ a i * ((t.erase i).map a).esymm (k + 1) +
            a i₁ * (a i * ((t.erase i).map a).esymm k) :=
        map_congr rfl fun i _ ↦ by rw [Multiset.esymm_cons]; ring
      rw [hs, sum_map_add, sum_map_mul_left, ih (k + 1), ih k, Multiset.esymm_cons]
      push_cast
      ring

/-- **Euler's identity with weights in a module.** For a multiset `s` of indices, values
`a, g : ι → R` and vectors `ν`, `μ` of an `R`-module, the sum
`∑_{i ∈ s} e_k(a(s ∖ i)) (a(i) ν + g(i) μ)` is
`(k + 1) e_{k+1}(a(s)) ν + (∑_{i ∈ s} g(i) e_k(a(s ∖ i))) μ`. This is the module-weighted form of
`Multiset.sum_map_mul_esymm_map_erase`. -/
theorem sum_map_esymm_map_erase_smul_add_smul {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (s : Multiset ι) (a g : ι → R) (ν μ : M) (k : ℕ) :
    (s.map fun i ↦ ((s.erase i).map a).esymm k • (a i • ν + g i • μ)).sum =
      (((k + 1 : ℕ) : R) * (s.map a).esymm (k + 1)) • ν +
        (s.map fun i ↦ g i * ((s.erase i).map a).esymm k).sum • μ := by
  rw [Nat.cast_succ, ← sum_map_mul_esymm_map_erase, sum_smul, sum_smul, map_map, map_map,
    ← sum_map_add]
  refine congrArg sum (map_congr rfl fun i _ ↦ ?_)
  rw [Function.comp_apply, Function.comp_apply, smul_add, smul_smul, smul_smul, mul_comm (a i),
    mul_comm (g i)]

/-- **A triangular system with repeated roots.** Let `s` be a multiset of indices with
`card s = m`, let `a : ι → K` be injective on `s`, and let `f : ι → M` take values in a vector
space over a field of characteristic zero. If

`∑_{i ∈ s} e_j(a(s ∖ i)) f(i) = 0`  for `0 ≤ j < m`,

the sums running over `s` with multiplicity, then `f` vanishes on `s`. When the values `a(i)` are
the branches of a multiset of roots, this says that the first-order equations satisfied by the
elementary symmetric functions of the roots determine the derivatives of the branches, even when
the branches are multiple. -/
theorem eq_zero_of_forall_sum_map_esymm_map_erase_smul_eq_zero {K M : Type*} [Field K]
    [CharZero K] [AddCommGroup M] [Module K M] {s : Multiset ι} {a : ι → K}
    (ha : Set.InjOn a {i | i ∈ s}) {f : ι → M}
    (h : ∀ j < card s, (s.map fun i ↦ ((s.erase i).map a).esymm j • f i).sum = 0) {i₀ : ι}
    (hi₀ : i₀ ∈ s) : f i₀ = 0 := by
  classical
  -- The sums are the coefficients of `∑_{i ∈ s} f(i) ∏_{u ∈ s ∖ i} (X - a(u))` (Vieta). For `i₀`
  -- of multiplicity `k`, `a(i₀)` is a root of multiplicity `k - 1` of the product for `i₀` and `k`
  -- of the others, so the derivative of order `k - 1` at `a(i₀)` isolates `f(i₀)`.
  set k := s.count i₀ with hk
  have hk0 : 0 < k := count_pos.2 hi₀
  set P : ι → K[X] := fun i ↦ (((s.erase i).map a).map fun t ↦ X - C t).prod with hP
  -- the value `a i₀` counts in `a(t)` as often as `i₀` in `t`, for `t` inside `s`
  have hcount (t : Multiset ι) (ht : ∀ u ∈ t, u ∈ s) : (t.map a).count (a i₀) = t.count i₀ := by
    rw [count_map, count_eq_card_filter_eq]
    exact congrArg card (filter_congr fun u hu ↦ ⟨fun h ↦ ha hi₀ (ht u hu) h, fun h ↦ h ▸ rfl⟩)
  have hmult (i : ι) : (P i).rootMultiplicity (a i₀) = (s.erase i).count i₀ := by
    rw [← count_roots, hP, roots_multiset_prod_X_sub_C,
      hcount _ fun u hu ↦ mem_of_mem_erase hu]
  have hzero (i : ι) (hne : i ≠ i₀) : (derivative^[k - 1] (P i)).eval (a i₀) = 0 :=
    isRoot_iterate_derivative_of_lt_rootMultiplicity
      (by rw [hmult, count_erase_of_ne hne.symm]; omega)
  have hne : (derivative^[k - 1] (P i₀)).eval (a i₀) ≠ 0 := by
    have h1 : (P i₀).rootMultiplicity (a i₀) = k - 1 := by rw [hmult, count_erase_self]
    rw [← h1]
    exact eval_iterate_derivative_rootMultiplicity_ne_zero
      (monic_multiset_prod_of_monic _ _ fun t _ ↦ monic_X_sub_C t).ne_zero _
  -- Vieta's formula expands the evaluated derivative of `P i` in the `e_j(a(s ∖ i))`
  set c : ℕ → K := fun j ↦
    (-1) ^ j * (derivative^[k - 1] (X ^ (card s - 1 - j) : K[X])).eval (a i₀) with hc
  have hL (i : ι) (hi : i ∈ s) : (derivative^[k - 1] (P i)).eval (a i₀) =
      ∑ j ∈ Finset.range (card s), c j * ((s.erase i).map a).esymm j := by
    have hcard : card ((s.erase i).map a) + 1 = card s := by
      rw [card_map, card_erase_add_one hi]
    simp only [hP]
    rw [prod_X_sub_X_eq_sum_esymm, hcard, iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : ((-1 : K[X]) ^ j * (C (((s.erase i).map a).esymm j) *
        X ^ (card ((s.erase i).map a) - j))) =
        ((-1) ^ j * ((s.erase i).map a).esymm j) • (X ^ (card s - 1 - j) : K[X]) := by
      rw [smul_eq_C_mul, ← hcard, Nat.add_sub_cancel]
      simp only [map_mul, map_pow, map_neg, map_one]
      ring
    rw [hpow, iterate_derivative_smul, eval_smul, smul_eq_mul, hc]
    ring
  have hsum : (s.map fun i ↦ (derivative^[k - 1] (P i)).eval (a i₀) • f i).sum = 0 := by
    rw [map_congr rfl fun i hi ↦ by rw [hL i hi, Finset.sum_smul], sum_map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' := congrArg (c j • ·) (h j (Finset.mem_range.1 hj))
    simpa only [Multiset.smul_sum, Multiset.map_map, Function.comp_def, smul_zero, mul_smul]
      using hj'
  rw [sum_map_eq_nsmul_single i₀ fun i hne _ ↦ by rw [hzero i hne, zero_smul], ← hk,
    ← Nat.cast_smul_eq_nsmul K, smul_smul, smul_eq_zero] at hsum
  exact hsum.resolve_left (mul_ne_zero (Nat.cast_ne_zero.2 hk0.ne') hne)

end Multiset
