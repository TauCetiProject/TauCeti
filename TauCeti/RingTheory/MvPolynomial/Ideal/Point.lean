/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Ideals of rational points

For a rational point `a : σ → k` of affine space over a field `k`, the vanishing ideal
`MvPolynomial.vanishingIdeal k {a}` is the kernel of evaluation at `a`.

## Main results

* `MvPolynomial.vanishingIdeal_singleton_eq_ker_eval`: the vanishing ideal of a rational point is
  the kernel of evaluation at that point.
* `TauCeti.pairwise_isCoprime_ker_eval`: distinct points over a field have pairwise coprime
  evaluation kernels.
* `MvPolynomial.exists_forall_eval_eq`: arbitrary values at finitely many distinct points over a
  field can be interpolated by a polynomial, by the Chinese remainder theorem.

## References

* L. Alpöge and L. Sernau, grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0,
  Copyright 2026 Anthropic, PBC), `src/Lib/General/Algebra/MultivariatePolynomials.lean`
  (`New.exists_le_weight_of_mem_vanishingIdeal_pow`).
-/

public section

namespace TauCeti

open MvPolynomial

variable {σ : Type*}

/-- The evaluation kernels of a family of distinct points over a field are pairwise coprime. -/
theorem pairwise_isCoprime_ker_eval {k ι : Type*} [Field k] {P : ι → σ → k}
    (hP : P.Injective) : Pairwise (Function.onFun IsCoprime fun i ↦ RingHom.ker (eval (P i))) := by
  intro i j hij
  obtain ⟨s, hs⟩ := Function.ne_iff.1 (hP.ne hij)
  rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
  refine Ideal.eq_top_of_isUnit_mem _ (x := C (P j s - P i s)) ?_
    ((isUnit_iff_ne_zero.2 (sub_ne_zero.2 hs.symm)).map C)
  have hC : C (P j s - P i s) = (X s - C (P i s)) - (X s - C (P j s)) := by
    simp [map_sub]
  rw [hC]
  exact Ideal.sub_mem _ (Ideal.mem_sup_left (by simp)) (Ideal.mem_sup_right (by simp))

end TauCeti

namespace MvPolynomial

/-- The vanishing ideal of a rational point is the kernel of evaluation at that point. -/
theorem vanishingIdeal_singleton_eq_ker_eval {σ k : Type*} [Field k] (a : σ → k) :
    vanishingIdeal k {a} = RingHom.ker (eval a) := by
  ext f
  simp only [mem_vanishingIdeal_singleton_iff, RingHom.mem_ker, aeval_eq_eval]

/-- Given finitely many distinct points `z t` over a field `K`, a multivariate polynomial
can take any prescribed values `y t` at those points. -/
theorem exists_forall_eval_eq {K ι S : Type*} [Field K] [Finite S] {z : S → ι → K}
    (hz : z.Injective) (y : S → K) :
    ∃ p : MvPolynomial ι K, ∀ t, eval (z t) p = y t := by
  classical
  let := Fintype.ofFinite S
  obtain ⟨p, hp⟩ := Ideal.exists_forall_sub_mem_ideal (TauCeti.pairwise_isCoprime_ker_eval hz)
    fun t ↦ C (y t)
  exact ⟨p, fun t ↦ by simpa only [RingHom.mem_ker, map_sub, eval_C, sub_eq_zero] using hp t⟩

end MvPolynomial
