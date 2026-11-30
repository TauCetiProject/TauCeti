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
`MvPolynomial.vanishingIdeal k {a}` is the kernel of evaluation at `a`. Distinct points
over a field have coprime evaluation kernels, so the Chinese remainder theorem gives
interpolation at finitely many distinct points. For interpolation of higher-order data, see
`MvPolynomial.exists_forall_coeff_taylor_eq` in `TauCeti/RingTheory/MvPolynomial/TaylorJet.lean`.

## Main results

* `MvPolynomial.vanishingIdeal_singleton_eq_ker_eval`: the vanishing ideal of a rational point is
  the kernel of evaluation at that point.
* `TauCeti.isCoprime_ker_eval`: two distinct points over a field have coprime evaluation kernels.
* `TauCeti.pairwise_isCoprime_ker_eval`: the evaluation kernels of an injective family of points
  over a field are pairwise coprime.
* `MvPolynomial.exists_forall_eval_eq`: interpolation of arbitrary values at finitely many
  distinct points over a field.

## References

* L. Alpöge and L. Sernau, grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0,
  Copyright 2026 Anthropic, PBC), `src/Lib/General/Algebra/MultivariatePolynomials.lean`
  (`New.exists_le_weight_of_mem_vanishingIdeal_pow`).
-/

public section

namespace TauCeti

open MvPolynomial

variable {σ : Type*}

/-- The evaluation kernels of two distinct points `P` and `Q` over a field are coprime. -/
theorem isCoprime_ker_eval {k : Type*} [Field k] {P Q : σ → k} (h : P ≠ Q) :
    IsCoprime (RingHom.ker (eval P)) (RingHom.ker (eval Q)) := by
  obtain ⟨s, hs⟩ := Function.ne_iff.1 h
  rw [Ideal.isCoprime_iff_sup_eq]
  refine Ideal.eq_top_of_isUnit_mem _ (x := C (Q s - P s)) ?_
    ((isUnit_iff_ne_zero.2 (sub_ne_zero.2 hs.symm)).map C)
  have hC : C (Q s - P s) = (X s - C (P s)) - (X s - C (Q s)) := by
    simp [map_sub]
  rw [hC]
  exact Ideal.sub_mem _ (Ideal.mem_sup_left (by simp)) (Ideal.mem_sup_right (by simp))

/-- If `P` is injective, its evaluation kernels over a field are pairwise coprime. -/
theorem pairwise_isCoprime_ker_eval {k ι : Type*} [Field k] {P : ι → σ → k}
    (hP : P.Injective) : Pairwise (Function.onFun IsCoprime fun i ↦ RingHom.ker (eval (P i))) :=
  fun _ _ hij ↦ isCoprime_ker_eval (hP.ne hij)

end TauCeti

namespace MvPolynomial

/-- By the Chinese remainder theorem, any values `y` at finitely many distinct points `z`
over a field are evaluations of a single polynomial. -/
theorem exists_forall_eval_eq {σ K S : Type*} [Field K] [Finite S] {z : S → σ → K}
    (hz : z.Injective) (y : S → K) : ∃ p : MvPolynomial σ K, ∀ t, eval (z t) p = y t := by
  let := Fintype.ofFinite S
  obtain ⟨p, hp⟩ := Ideal.exists_forall_sub_mem_ideal
    (TauCeti.pairwise_isCoprime_ker_eval hz) (fun t ↦ C (y t))
  refine ⟨p, fun t ↦ sub_eq_zero.mp ?_⟩
  simpa only [RingHom.mem_ker, map_sub, eval_C] using hp t

/-- The vanishing ideal of a rational point is the kernel of evaluation at that point. -/
theorem vanishingIdeal_singleton_eq_ker_eval {σ k : Type*} [Field k] (a : σ → k) :
    vanishingIdeal k {a} = RingHom.ker (eval a) := by
  ext f
  simp only [mem_vanishingIdeal_singleton_iff, RingHom.mem_ker, aeval_eq_eval]

end MvPolynomial
