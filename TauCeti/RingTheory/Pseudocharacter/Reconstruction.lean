/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Idempotents
public import TauCeti.RingTheory.Pseudocharacter.Basic
import TauCeti.RingTheory.Idempotents.Algebraic
import TauCeti.RingTheory.PolynomialLaw.Determinant.Pseudocharacter
import TauCeti.RingTheory.Pseudocharacter.CayleyHamilton
import TauCeti.RingTheory.Semisimple.Algebraic
import TauCeti.RingTheory.TraceFunctional.Realization

/-!
# Taylor–Rouquier reconstruction

Let `T` be a `d`-dimensional pseudocharacter on an algebra `R` over a field `k` in which `d!` is
not zero, and let `B` be the quotient of `R` by the radical of the trace pairing of `T`. No
finiteness of `R` is assumed. The Cayley–Hamilton identity shows that `B` is algebraic over `k`. Its
Jacobson radical is nil, and `T` is zero on nilpotent elements, so the Jacobson radical is zero.
Finally `T` takes values in `{0, …, d}` on idempotents and is not zero on a nonzero idempotent of
`B`, which bounds the number of nonzero orthogonal idempotents. So `B` is a semisimple ring, and it
is finite-dimensional if `k` is algebraically closed.

If `k` is algebraically closed of characteristic zero, it follows that `T` is the trace of a
representation `R →ₐ[k] M_d(k)`. This is the theorem of Taylor and Rouquier.

## Main results

* `TauCeti.IsPseudocharacter.isAlgebraic_quotient_traceRadical`,
  `TauCeti.IsPseudocharacter.isSemisimpleRing_quotient_traceRadical` and
  `TauCeti.IsPseudocharacter.finite_quotient_traceRadical`: the structure of the quotient `B`.
* `TauCeti.IsPseudocharacter.exists_algHom_trace_eq`: the Taylor–Rouquier theorem.
* `TauCeti.isPseudocharacter_iff_exists_algHom_trace_eq`: over an algebraically closed field of
  characteristic zero, the pseudocharacters are the traces of representations.

## References

* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*,
  Duke Math. J. 63 (1991), 281–332, Theorem 1.
* R. Rouquier, *Caractérisation des caractères et pseudo-caractères*, J. Algebra 180 (1996),
  571–586.
* J. Bellaïche, G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque 324 (2009), Section 1.2.
-/

public section

open Finset Polynomial

namespace TauCeti.IsPseudocharacter

section CommRing

variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R] {T : R →ₗ[k] k} {d : ℕ}

/-- Each element of the quotient by the radical of the trace pairing of a `d`-dimensional
pseudocharacter is algebraic over the coefficient ring, if `d!` is not zero there. This follows from
the Cayley–Hamilton identity. -/
theorem isAlgebraic_quotient_traceRadical (hT : IsPseudocharacter T d)
    (hd : (d.factorial : k) ≠ 0) :
    Algebra.IsAlgebraic k (R ⧸ T.traceRadical hT.map_mul_comm) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  let c (j : ℕ) : k := (-1) ^ j * d.descFactorial j * cycleSum T fun _ : Fin (d - j) ↦ x
  have hc : c d ≠ 0 := by
    have h1 : cycleSum T (fun _ : Fin (d - d) ↦ x) = 1 := by rw [Nat.sub_self, cycleSum_fin_zero]
    simpa [c, h1, Nat.descFactorial_self] using hd
  refine ⟨∑ j ∈ range (d + 1), C (c j) * X ^ j, fun h ↦ hc ?_, ?_⟩
  · simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow] using congr(($h).coeff d)
  · have := Ideal.Quotient.eq_zero_iff_mem.mpr (hT.sum_smul_pow_mem_traceRadical x)
    rw [← Ideal.Quotient.mkₐ_eq_mk k, map_sum] at this
    simpa only [map_sum, map_smul, map_mul, map_pow, aeval_C, aeval_X, ← Algebra.smul_def,
      Ideal.Quotient.mkₐ_eq_mk] using this

/-- In the quotient by the radical of the trace pairing of a `d`-dimensional pseudocharacter with
values in a ring without zero divisors, a family of nonzero orthogonal idempotents has at most `d`
members, if `d!` is not zero. -/
theorem card_le_of_orthogonalIdempotents [NoZeroDivisors k] (hT : IsPseudocharacter T d)
    (hd : (d.factorial : k) ≠ 0) {n : ℕ} {e : Fin n → R ⧸ T.traceRadical hT.map_mul_comm}
    (he : OrthogonalIdempotents e) (he0 : ∀ i, e i ≠ 0) : n ≤ d := by
  set τ := T.quotientTrace hT.map_mul_comm
  have hτ : IsPseudocharacter τ d := hT.quotientTrace
  have hτ0 {f : R ⧸ T.traceRadical hT.map_mul_comm} (hf : IsIdempotentElem f) (h : τ f = 0) :
      f = 0 :=
    T.quotientTrace_nondegenerate hT.map_mul_comm f <|
      LinearMap.mem_traceRadical _ _ |>.mp <|
        hτ.mem_traceRadical_of_isIdempotentElem (.of_ne_zero' hd) hf h
  -- The partial sums of the family are idempotents, so `τ` takes values in `{0, …, d}` on them.
  let s (i : Fin (n + 1)) : Finset (Fin n) := {l | l.castSucc < i}
  choose c hcd hc using fun i ↦
    hτ.exists_nat_eq_of_isIdempotentElem (he.isIdempotentElem_sum (s := s i))
  -- The values are different, because the difference of two partial sums is a nonzero idempotent.
  have hinj : Function.Injective c := by
    refine .of_lt_imp_ne fun i j hij h ↦ ?_
    have hsub : s i ⊆ s j := monotone_filter_right _ fun _ _ hl ↦ lt_trans hl hij
    have h0 := hτ0 he.isIdempotentElem_sum (by
      rw [sum_sdiff_eq_sub hsub, map_sub, hc, hc, h, sub_self])
    obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hij)
    have hl := he.mul_sum_of_mem (i := l) (s := s j \ s l.castSucc) (by simpa [s] using hij)
    exact he0 l (by rw [← hl, h0, mul_zero])
  have hcard := card_le_card_of_injOn (s := univ) (t := range (d + 1)) c
    (fun i _ ↦ mem_coe.mpr (mem_range_succ_iff.mpr (hcd i))) hinj.injOn
  simpa using hcard

end CommRing

section Field

variable {k R : Type*} [Field k] [Ring R] [Algebra k R] {T : R →ₗ[k] k} {d : ℕ}

/-- The quotient by the radical of the trace pairing of a pseudocharacter with values in a field has
zero Jacobson radical, if `d!` is not zero. -/
theorem jacobson_quotient_traceRadical_eq_bot (hT : IsPseudocharacter T d)
    (hd : (d.factorial : k) ≠ 0) :
    Ring.jacobson (R ⧸ T.traceRadical hT.map_mul_comm) = ⊥ := by
  have := hT.isAlgebraic_quotient_traceRadical hd
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦
    T.quotientTrace_nondegenerate hT.map_mul_comm x fun y ↦ ?_
  -- The multiples of `x` are in the radical, so they are nilpotent.
  exact hT.quotientTrace.map_eq_zero_of_isNilpotent <|
    (Algebra.IsAlgebraic.isAlgebraic (R := k) _).isNilpotent_of_mem_jacobson <|
      Ideal.mul_mem_right y _ hx

/-- **The quotient by the radical of the trace pairing of a pseudocharacter is semisimple.** Here
the pseudocharacter has dimension `d` and values in a field in which `d!` is not zero, and no
finiteness of the algebra is assumed. -/
theorem isSemisimpleRing_quotient_traceRadical (hT : IsPseudocharacter T d)
    (hd : (d.factorial : k) ≠ 0) : IsSemisimpleRing (R ⧸ T.traceRadical hT.map_mul_comm) :=
  have := hT.isAlgebraic_quotient_traceRadical hd
  Algebra.IsAlgebraic.isSemisimpleRing_of_jacobson_eq_bot k
    (hT.jacobson_quotient_traceRadical_eq_bot hd)
    fun _ _ he he0 ↦ hT.card_le_of_orthogonalIdempotents hd he he0

/-- The quotient by the radical of the trace pairing of a `d`-dimensional pseudocharacter with
values in an algebraically closed field is finite-dimensional, if `d!` is not zero. -/
theorem finite_quotient_traceRadical [IsAlgClosed k] (hT : IsPseudocharacter T d)
    (hd : (d.factorial : k) ≠ 0) : Module.Finite k (R ⧸ T.traceRadical hT.map_mul_comm) :=
  have := hT.isAlgebraic_quotient_traceRadical hd
  have := hT.isSemisimpleRing_quotient_traceRadical hd
  Algebra.IsAlgebraic.finite_of_isSemisimpleRing k

section Reconstruction

variable [IsAlgClosed k] [CharZero k] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The Taylor–Rouquier theorem.** Over an algebraically closed field `k` of characteristic zero,
each pseudocharacter on a `k`-algebra `R` is the trace of a homomorphism from `R` to a matrix
algebra whose size is the dimension of the pseudocharacter. -/
theorem exists_algHom_trace_eq (hT : IsPseudocharacter T (Fintype.card n)) :
    ∃ φ : R →ₐ[k] Matrix n n k, ∀ x, (φ x).trace = T x := by
  have := hT.finite_quotient_traceRadical (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  refine T.exists_algHom_trace_eq_of_quotient_newton hT.map_mul_comm hT.map_one fun x ↦ ?_
  rw [← cycleSum_const_eq_eval_integralNewtonPolynomial, hT.quotientTrace.cycleSum_eq_zero]

end Reconstruction

end Field

end TauCeti.IsPseudocharacter

/-- Over an algebraically closed field `k` of characteristic zero, the pseudocharacters on a
`k`-algebra are the traces of its homomorphisms to matrix algebras. -/
theorem TauCeti.isPseudocharacter_iff_exists_algHom_trace_eq {k R n : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] [Ring R] [Algebra k R] [Fintype n] [DecidableEq n]
    {T : R →ₗ[k] k} :
    IsPseudocharacter T (Fintype.card n) ↔ ∃ φ : R →ₐ[k] Matrix n n k, ∀ x, (φ x).trace = T x := by
  refine ⟨fun hT ↦ hT.exists_algHom_trace_eq, fun ⟨φ, hφ⟩ ↦ ?_⟩
  obtain rfl : Matrix.traceLinearMap n k k ∘ₗ φ.toLinearMap = T := LinearMap.ext hφ
  exact (isPseudocharacter_traceLinearMap n k).comp φ
