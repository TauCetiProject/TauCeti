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

The proof peels off one linear factor at a time. Over `S = R[X] ⧸ (g)`, multiplication by `X - b`
and the quotient map give Mathlib's exact sequence (`Ideal.mulQuot`, `Ideal.quotOfMul`)

`0 → S ⧸ (h) → S ⧸ ((X - b) h) → S ⧸ (X - b) → 0`,

which is injective on the left because `X - b` is a non-zero-divisor of `S` when `g(b)` is a
non-zero-divisor of `R`. The third isomorphism theorem identifies `S ⧸ (y)` with `R[X] ⧸ (g, y)`,
and the last term is `R ⧸ (g(b))`, evaluation at `b` identifying `R[X] ⧸ (X - b)` with `R`. No
hypothesis such as Noetherianity or a bound on the dimension of `R` is needed, and the lengths are
taken in `ℕ∞`.

## Main results

* `Polynomial.length_quotient_span_pair_X_sub_C`: the length of `R[X] ⧸ (g, X - b)` is
  `ord_R (g(b))`.
* `Polynomial.mk_X_sub_C_mem_nonZeroDivisors`: if `g(b)` is a non-zero-divisor, the image of
  `X - b` in `R[X] ⧸ (g)` is a non-zero-divisor.
* `Polynomial.length_quotient_span_pair_X_sub_C_mul`: if `g(b)` is a non-zero-divisor, the length
  of `R[X] ⧸ (g, (X - b) h)` is that of `R[X] ⧸ (g, h)` plus `ord_R (g(b))`.
* `Polynomial.length_quotient_span_pair_prod_X_sub_C`: if every `g(bᵢ)` is a non-zero-divisor,
  the length of `R[X] ⧸ (g, ∏ᵢ (X - bᵢ))` is `Σᵢ ord_R (g(bᵢ))`.
* `Polynomial.length_quotient_span_pair_prod_X_sub_C_prod_X_sub_C`: if every `aⱼ - bᵢ` is a
  non-zero-divisor, the length of `R[X] ⧸ (∏ⱼ (X - aⱼ), ∏ᵢ (X - bᵢ))` is `Σⱼ Σᵢ ord_R (aⱼ - bᵢ)`.
-/

public section

open Ideal
open scoped Pointwise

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

/-- **`X - b` is a non-zero-divisor modulo `g`.** If `g(b)` is a non-zero-divisor of `R`, the image
of `X - b` in `R[X] ⧸ (g)` is a non-zero-divisor. -/
theorem mk_X_sub_C_mem_nonZeroDivisors {g : R[X]} {b : R} (hb : g.eval b ∈ nonZeroDivisors R) :
    Ideal.Quotient.mk (Ideal.span {g}) (X - C b) ∈ nonZeroDivisors (R[X] ⧸ Ideal.span {g}) := by
  refine mem_nonZeroDivisors_iff_right.2 fun z hz ↦ ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hz
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨q, hq⟩ := hz
  -- Evaluating at `b` shows that `X - b` divides `q`, since `g(b)` is a non-zero-divisor.
  have hqb : q.IsRoot b := by
    have := congrArg (eval b) hq
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero] at this
    exact mem_nonZeroDivisors_iff_left.1 hb _ this.symm
  obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hqb
  refine ⟨q', (monic_X_sub_C b).isRegular.right ?_⟩
  linear_combination hq

/-- The `R`-length of `(R[X] ⧸ (g)) ⧸ (y)` is the length of `R[X] ⧸ (g, y)`, by the third
isomorphism theorem. -/
private theorem length_quotient_span_mk (g y : R[X]) :
    Module.length R
        ((R[X] ⧸ Ideal.span {g}) ⧸ Ideal.span {Ideal.Quotient.mk (Ideal.span {g}) y}) =
      Module.length R (R[X] ⧸ Ideal.span {g, y}) := by
  rw [Ideal.span_insert, ← (DoubleQuot.quotQuotEquivQuotSupₐ R (Ideal.span {g})
    (Ideal.span {y})).toLinearEquiv.length_eq, Ideal.map_span, Set.image_singleton]

/-- **Peeling off a linear factor.** If `g(b)` is a non-zero-divisor of `R`, the `R`-length of
`R[X] ⧸ (g, (X - b) h)` is the length of `R[X] ⧸ (g, h)` plus `ord_R (g(b))`. -/
theorem length_quotient_span_pair_X_sub_C_mul (g h : R[X]) {b : R}
    (hb : g.eval b ∈ nonZeroDivisors R) :
    Module.length R (R[X] ⧸ Ideal.span {g, (X - C b) * h}) =
      Module.length R (R[X] ⧸ Ideal.span {g, h}) + Ring.ord R (g.eval b) := by
  -- Multiplication by `X - b` and the quotient map are Mathlib's short exact sequence
  -- `0 → S ⧸ (h) → S ⧸ ((X - b) h) → S ⧸ (X - b) → 0` over `S = R[X] ⧸ (g)`.
  have hexact := Module.length_eq_add_of_exact
    ((Ideal.mulQuot (Ideal.Quotient.mk (Ideal.span {g}) (X - C b))
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {g}) h})).restrictScalars R)
    ((Ideal.quotOfMul _ _).restrictScalars R)
    (Ideal.mulQuot_injective _ (mk_X_sub_C_mem_nonZeroDivisors hb))
    (Ideal.quotOfMul_surjective _) (Ideal.exact_mulQuot_quotOfMul _)
  -- The middle term is the quotient by `(X - b) h`, as in Mathlib's proof of `Ring.ord_mul`.
  have hsmul : Ideal.Quotient.mk (Ideal.span {g}) (X - C b) •
      Ideal.span {Ideal.Quotient.mk (Ideal.span {g}) h} =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {g}) ((X - C b) * h)} := by
    rw [← Submodule.singleton_set_smul, map_mul]
    simp [← Ideal.submodule_span_eq, Submodule.set_smul_span]
  rw [hsmul] at hexact
  simpa only [length_quotient_span_mk, length_quotient_span_pair_X_sub_C] using hexact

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
