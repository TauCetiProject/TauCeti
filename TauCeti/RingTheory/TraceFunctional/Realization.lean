/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TraceFunctional.Identities
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Realization
import TauCeti.RingTheory.TraceFunctional.Newton
import TauCeti.RingTheory.TraceFunctional.Semisimple
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# Realization of tracial linear forms

Over an algebraically closed field of characteristic zero, a normalized cyclic linear form
with finite-dimensional trace quotient satisfying the integral Newton identity is the trace of
an algebra map to matrices. In particular, this applies to a linear form satisfying all
polynomial matrix trace identities. The matrix index type can be any finite type, including
an empty one.

## Provenance

`LinearMap.exists_algHom_trace_eq_of_trace_identities` adapts the trace-quotient and Wedderburn
steps of `New.exists_rep_of_trace_identities` in
`src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean` in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC). The formulation for arbitrary algebras is new here.

## References

* R. Rouquier, *Caractérisation des caractères et pseudo-caractères*, J. Algebra 180 (1996),
  571–586. https://www.math.ucla.edu/~rouquier/papers.html
-/

public section

open Matrix LinearMap Module Ideal.Quotient MvPolynomial

namespace LinearMap

/-- A normalized cyclic linear form whose finite-dimensional trace quotient satisfies the
integral Newton identity is the trace of an algebra homomorphism to matrices of that size. -/
theorem exists_algHom_trace_eq_of_quotient_newton
    {k A n : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Ring A] [Algebra k A] [Fintype n] [DecidableEq n]
    (t : A →ₗ[k] k) (t_comm : ∀ x y, t (x * y) = t (y * x))
    [Module.Finite k (A ⧸ t.traceRadical t_comm)] (hone : t 1 = Fintype.card n)
    (hnewton : ∀ x : A ⧸ t.traceRadical t_comm,
      eval (fun i : ℕ ↦ t.quotientTrace t_comm (x ^ i))
        (TauCeti.integralNewtonPolynomial (Fintype.card n + 1) 1) = 0) :
    ∃ φ : A →ₐ[k] Matrix n n k, ∀ a, (φ a).trace = t a := by
  classical
  let I : Ideal A := t.traceRadical t_comm
  let τ : A ⧸ I →ₗ[k] k := t.quotientTrace t_comm
  have hτ (x : A) : τ (Ideal.Quotient.mk I x) = t x := t.quotientTrace_mk t_comm x
  have τ_nat (l : k) (x : A ⧸ I) (hx : x * x = l • x) :
      ∃ j : ℕ, j ≤ Fintype.card n ∧ τ x = j * l :=
    τ.exists_nat_mul_of_integralNewtonPolynomial_eq_zero hx
      (hnewton x)
  have : IsArtinianRing (A ⧸ I) := IsArtinianRing.of_finite k _
  have : IsSemisimpleRing (A ⧸ I) :=
    t.isSemisimpleRing_quotient_traceRadical t_comm fun x hx ↦ by
      obtain ⟨j, -, hj⟩ := τ_nat 0 x (by simpa using hx)
      simpa using hj
  have hτone : τ 1 = Fintype.card n := (t.quotientTrace_one t_comm).trans hone
  obtain ⟨m, d, _, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k (A ⧸ I)
  obtain ⟨φ, hφ⟩ := (τ.comp e.symm.toLinearMap).exists_algHom_trace_eq_pi_matrix
    (N := n)
    (τ.comp_algHom_mul_comm (t.quotientTrace_mul_comm t_comm) e.symm.toAlgHom)
    (fun i b ↦ by
      have hi : IsIdempotentElem (Pi.single i
          (Matrix.single b b (1 : k)) :
            Π j, Matrix (Fin (d j)) (Fin (d j)) k) := by
        simp [IsIdempotentElem, ← Pi.single_mul]
      obtain ⟨j, -, hj⟩ := τ_nat 1 _ (by simpa using (hi.map e.symm).eq)
      exact ⟨j, by simpa using hj⟩)
    (by simpa using hτone)
  let φ' := φ.comp e.toAlgHom
  have hφ' (x : A ⧸ I) : (φ' x).trace = τ x := by simpa [φ'] using hφ (e x)
  refine ⟨φ'.comp (mkₐ k I), fun a ↦ ?_⟩
  simpa only [AlgHom.comp_apply, mkₐ_eq_mk, hτ] using hφ' (Ideal.Quotient.mk I a)

/-- A linear form satisfying all polynomial matrix trace identities over an algebraically closed
field of characteristic zero is the trace of an algebra homomorphism to matrices of that size. -/
theorem exists_algHom_trace_eq_of_trace_identities
    {k A n : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Ring A] [Algebra k A] [Fintype n] [DecidableEq n]
    (t : A →ₗ[k] k)
    (h_alg : ∀ B : MvPolynomial A k,
      (∀ ρ : A →ₐ[k] Matrix n n k, eval (fun x ↦ (ρ x).trace) B = 0) → eval t B = 0) :
    ∃ φ : A →ₐ[k] Matrix n n k, ∀ a, (φ a).trace = t a := by
  have : Module.Finite k (A ⧸ t.traceRadical (t.map_mul_comm_of_trace_identities h_alg)) :=
    t.finite_quotient_traceRadical_of_trace_identities h_alg
  apply t.exists_algHom_trace_eq_of_quotient_newton (t.map_mul_comm_of_trace_identities h_alg)
    (n := n) _ (t.eval_integralNewtonPolynomial_quotientTrace_eq_zero h_alg)
  have h := h_alg (X 1 - ∑ _ : n, 1) fun ρ ↦ by simp
  simpa [sub_eq_zero] using h

end LinearMap
