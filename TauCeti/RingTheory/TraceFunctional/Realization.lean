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
# Realization of linear forms satisfying all matrix trace identities

Over an algebraically closed field of characteristic zero, a linear form on an algebra that
satisfies all polynomial identities among traces of algebra maps to matrices is itself the
trace of such an algebra map. The matrix index type can be any finite type, including an empty one.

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

/-- A linear form satisfying all polynomial matrix trace identities over an algebraically closed
field of characteristic zero is the trace of an algebra homomorphism to matrices of that size. -/
theorem exists_algHom_trace_eq_of_trace_identities
    {k A n : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Ring A] [Algebra k A] [Fintype n] [DecidableEq n]
    (t : A →ₗ[k] k)
    (h_alg : ∀ B : MvPolynomial A k,
      (∀ ρ : A →ₐ[k] Matrix n n k, eval (fun x ↦ (ρ x).trace) B = 0) → eval t B = 0) :
    ∃ φ : A →ₐ[k] Matrix n n k, ∀ a, (φ a).trace = t a := by
  classical
  let t_comm := t.map_mul_comm_of_trace_identities h_alg
  let I : Ideal A := t.traceRadical t_comm
  let τ : A ⧸ I →ₗ[k] k := t.quotientTrace t_comm
  have hτ (x : A) : τ (Ideal.Quotient.mk I x) = t x := t.quotientTrace_mk t_comm x
  have τ_nat (l : k) (x : A ⧸ I) (hx : x * x = l • x) :
      ∃ j : ℕ, j ≤ Fintype.card n ∧ τ x = j * l :=
    τ.exists_nat_mul_of_integralNewtonPolynomial_eq_zero hx
      (t.eval_integralNewtonPolynomial_quotientTrace_eq_zero h_alg x)
  have : Module.Finite k (A ⧸ I) :=
    t.finite_quotient_traceRadical_of_trace_identities h_alg
  have : IsArtinianRing (A ⧸ I) := IsArtinianRing.of_finite k _
  have : IsSemisimpleRing (A ⧸ I) :=
    t.isSemisimpleRing_quotient_traceRadical t_comm fun x hx ↦ by
      obtain ⟨j, -, hj⟩ := τ_nat 0 x (by simpa using hx)
      simpa using hj
  have hτone : τ 1 = Fintype.card n := by
    have h := h_alg (X 1 - ∑ _ : n, 1) fun ρ ↦ by simp
    rw [t.quotientTrace_one t_comm]
    simpa [sub_eq_zero] using h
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

end LinearMap
