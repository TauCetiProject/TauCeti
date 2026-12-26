/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.Polynomial.Quotient
import TauCeti.RingTheory.OrderOfVanishing.Basic

/-!
# Lengths of quotients of a polynomial ring by a split polynomial

Let `R` be a commutative ring, `g : R[X]` a polynomial and `b₁, …, bₙ` elements of `R`. This file
computes the `R`-length of `R[X] ⧸ (g, ∏ᵢ (X - bᵢ))`: when every value `g(bᵢ)` is a
non-zero-divisor of `R`, it is `Σᵢ ord_R (g(bᵢ))`, where `ord_R x` is the length of `R ⧸ (x)`
(`Ring.ord`). For `g = ∏ⱼ (X - aⱼ)` as well, with every difference `aⱼ - bᵢ` a non-zero-divisor,
the length is `Σⱼ Σᵢ ord_R (aⱼ - bᵢ)`, the order of `∏ⱼ ∏ᵢ (aⱼ - bᵢ)`.

The proof peels off one linear factor at a time. Multiplication by `X - b` and the quotient map
give an exact sequence

`0 → R[X] ⧸ (g, h) → R[X] ⧸ (g, (X - b) h) → R[X] ⧸ (g, X - b) → 0`,

which is injective on the left because `g(b)` is a non-zero-divisor, and the last term is
`R ⧸ (g(b))`, evaluation at `b` identifying `R[X] ⧸ (X - b)` with `R`. No hypothesis such as
Noetherianity or a bound on the dimension of `R` is needed, and the lengths are taken in `ℕ∞`.

## Main results

* `Polynomial.length_quotient_span_pair_X_sub_C`: the length of `R[X] ⧸ (g, X - b)` is
  `ord_R (g(b))`.
* `Polynomial.mem_span_pair_of_X_sub_C_mul_mem`: if `g(b)` is a non-zero-divisor and `(X - b) y`
  lies in `(g, (X - b) h)`, then `y` lies in `(g, h)`.
* `Polynomial.length_quotient_span_pair_X_sub_C_mul`: if `g(b)` is a non-zero-divisor, the length
  of `R[X] ⧸ (g, (X - b) h)` is that of `R[X] ⧸ (g, h)` plus `ord_R (g(b))`.
* `Polynomial.length_quotient_span_pair_prod_X_sub_C`: if every `g(bᵢ)` is a non-zero-divisor,
  the length of `R[X] ⧸ (g, ∏ᵢ (X - bᵢ))` is `Σᵢ ord_R (g(bᵢ))`.
* `Polynomial.length_quotient_span_pair_prod_X_sub_C_prod_X_sub_C`: if every `aⱼ - bᵢ` is a
  non-zero-divisor, the length of `R[X] ⧸ (∏ⱼ (X - aⱼ), ∏ᵢ (X - bᵢ))` is `Σⱼ Σᵢ ord_R (aⱼ - bᵢ)`.
-/

public section

open Ideal

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The quotient of `R[X]` by a polynomial `g` and `X - b` is `R ⧸ (g(b))`, so its `R`-length is
the order `ord_R (g(b))`. -/
theorem length_quotient_span_pair_X_sub_C (g : R[X]) (b : R) :
    Module.length R (R[X] ⧸ Ideal.span {g, X - C b}) = Ring.ord R (g.eval b) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := g) (a := b)
  have hspan : (Ideal.span {g, X - C b} : Ideal R[X]) = Ideal.span {C (g.eval b), X - C b} := by
    rw [← span_pair_add_mul_right (x := C (g.eval b)) (y := X - C b) (z := q),
      mul_comm q, ← hq, add_sub_cancel]
  rw [hspan, Ring.ord, (quotientSpanCXSubCAlgEquiv (g.eval b) b).toLinearEquiv.length_eq]

/-- **Cancelling a linear factor modulo `g`.** If `g(b)` is a non-zero-divisor of `R` and
`(X - b) y` lies in the ideal `(g, (X - b) h)`, then `y` lies in `(g, h)`. -/
theorem mem_span_pair_of_X_sub_C_mul_mem {g h y : R[X]} {b : R}
    (hb : g.eval b ∈ nonZeroDivisors R)
    (hy : (X - C b) * y ∈ Ideal.span {g, (X - C b) * h}) : y ∈ Ideal.span {g, h} := by
  obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.1 hy
  simp only [smul_eq_mul] at huv
  -- Evaluating at `b` shows that `X - b` divides `u`, since `g(b)` is a non-zero-divisor.
  have hu : u.IsRoot b := by
    have := congrArg (eval b) huv
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, mul_zero,
      add_zero] at this
    exact (mem_nonZeroDivisors_iff.1 hb).2 _ this
  rw [← mul_divByMonic_eq_iff_isRoot] at hu
  refine Submodule.mem_span_pair.2 ⟨u /ₘ (X - C b), v, (monic_X_sub_C b).isRegular.left ?_⟩
  simp only [smul_eq_mul]
  linear_combination g * hu + huv

/-- **Peeling off a linear factor.** If `g(b)` is a non-zero-divisor of `R`, the `R`-length of
`R[X] ⧸ (g, (X - b) h)` is the length of `R[X] ⧸ (g, h)` plus `ord_R (g(b))`. -/
theorem length_quotient_span_pair_X_sub_C_mul (g h : R[X]) {b : R}
    (hb : g.eval b ∈ nonZeroDivisors R) :
    Module.length R (R[X] ⧸ Ideal.span {g, (X - C b) * h}) =
      Module.length R (R[X] ⧸ Ideal.span {g, h}) + Ring.ord R (g.eval b) := by
  set I : Ideal R[X] := Ideal.span {g, h}
  set J : Ideal R[X] := Ideal.span {g, (X - C b) * h}
  set L : Ideal R[X] := Ideal.span {g, X - C b}
  have hIJ : I ≤ Submodule.comap (LinearMap.mulLeft R[X] (X - C b)) J := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact J.mul_mem_left _ (subset_span (by simp))
    · exact subset_span (by simp)
  have hJL : J ≤ L := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact subset_span (by simp)
    · exact L.mul_mem_right _ (subset_span (by simp))
  -- Multiplication by `X - b`, followed by the quotient map, is a short exact sequence.
  let f : (R[X] ⧸ I) →ₗ[R[X]] R[X] ⧸ J := Submodule.mapQ I J _ hIJ
  let p : (R[X] ⧸ J) →ₗ[R[X]] R[X] ⧸ L := Submodule.factor hJL
  have hf : Function.Injective (f.restrictScalars R) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_restrictScalars, Submodule.restrictScalars_eq_bot_iff,
      LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I x
    rw [Submodule.mapQ_apply, LinearMap.mulLeft_apply, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    exact mem_span_pair_of_X_sub_C_mul_mem hb hx
  have hp : Function.Surjective (p.restrictScalars R) := Submodule.factor_surjective hJL
  have hexact : Function.Exact (f.restrictScalars R) (p.restrictScalars R) := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective J x
    have hpy : p (Submodule.Quotient.mk y) = Submodule.Quotient.mk y := Submodule.factor_mk hJL y
    rw [LinearMap.coe_restrictScalars, hpy, Submodule.Quotient.mk_eq_zero, Set.mem_range]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · obtain ⟨u, v, rfl⟩ := Submodule.mem_span_pair.1 hy
      refine ⟨Submodule.Quotient.mk v, ?_⟩
      rw [LinearMap.coe_restrictScalars, Submodule.mapQ_apply, LinearMap.mulLeft_apply, eq_comm,
        Submodule.Quotient.eq, smul_eq_mul, smul_eq_mul, mul_comm v, add_sub_cancel_right]
      exact J.mul_mem_left _ (subset_span (by simp))
    · rintro ⟨x, hx⟩
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective I x
      rw [LinearMap.coe_restrictScalars, Submodule.mapQ_apply, LinearMap.mulLeft_apply,
        Submodule.Quotient.eq] at hx
      have hv : (X - C b) * v ∈ L := L.mul_mem_right _ (subset_span (by simp))
      simpa using L.sub_mem hv (hJL hx)
  rw [Module.length_eq_add_of_exact _ _ hf hp hexact, length_quotient_span_pair_X_sub_C]

/-- **The length of `R[X] ⧸ (g, ∏ᵢ (X - bᵢ))`.** If every value `g(bᵢ)` is a non-zero-divisor
of `R`, the `R`-length of `R[X] ⧸ (g, ∏ᵢ (X - bᵢ))` is `Σᵢ ord_R (g(bᵢ))`. -/
theorem length_quotient_span_pair_prod_X_sub_C (g : R[X]) {ι : Type*} (s : Finset ι)
    {b : ι → R} (hb : ∀ i ∈ s, g.eval (b i) ∈ nonZeroDivisors R) :
    Module.length R (R[X] ⧸ Ideal.span {g, ∏ i ∈ s, (X - C (b i))}) =
      ∑ i ∈ s, Ring.ord R (g.eval (b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Module.length_eq_zero_iff,
      Submodule.Quotient.subsingleton_iff]
    exact Ideal.eq_top_of_isUnit_mem _ (subset_span (by simp)) isUnit_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      length_quotient_span_pair_X_sub_C_mul _ _ (hb a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hb i (Finset.mem_insert_of_mem hi), add_comm]

/-- **The length of the quotient by two split polynomials.** If every difference `aⱼ - bᵢ` is a
non-zero-divisor of `R`, as when `R` is a domain and no `aⱼ` is a `bᵢ`, the `R`-length of
`R[X] ⧸ (∏ⱼ (X - aⱼ), ∏ᵢ (X - bᵢ))` is `Σⱼ Σᵢ ord_R (aⱼ - bᵢ)`. -/
theorem length_quotient_span_pair_prod_X_sub_C_prod_X_sub_C {κ ι : Type*} (t : Finset κ)
    (s : Finset ι) {a : κ → R} {b : ι → R}
    (hab : ∀ j ∈ t, ∀ i ∈ s, a j - b i ∈ nonZeroDivisors R) :
    Module.length R
        (R[X] ⧸ Ideal.span {∏ j ∈ t, (X - C (a j)), ∏ i ∈ s, (X - C (b i))}) =
      ∑ j ∈ t, ∑ i ∈ s, Ring.ord R (a j - b i) := by
  -- The differences `bᵢ - aⱼ = (-1) (aⱼ - bᵢ)` are non-zero-divisors as well.
  have hba (i : ι) (hi : i ∈ s) (j : κ) (hj : j ∈ t) : b i - a j ∈ nonZeroDivisors R := by
    rw [← neg_sub, neg_eq_neg_one_mul]
    exact mul_mem_nonZeroDivisors_of_mem_nonZeroDivisors isUnit_one.neg.mem_nonZeroDivisors
      (hab j hj i hi)
  rw [length_quotient_span_pair_prod_X_sub_C _ s fun i hi ↦ ?_, Finset.sum_comm]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [eval_prod, TauCeti.Ring.ord_prod fun j hj ↦ by simpa using hba i hi j hj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_sub, eval_X, eval_C, ← Ring.ord_neg, neg_sub]
  · simpa [eval_prod] using Submonoid.prod_mem _ fun j hj ↦ hba i hi j hj

end Polynomial
