/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

import TauCeti.LinearAlgebra.Matrix.Valuation.Dominant

/-!
# Integrality of `G - 1` from a translated frame

Let `x` be an `n' × n` matrix over the finite adeles of a Dedekind domain, some `n` of whose rows
form the identity matrix, and let `z` be a finite adele. If `G` is integral at every place where
`z` is integral, `U` is integral, and `(z • x + U) * G - z • x` is integral, then `G - 1` and
`z • (G - 1)` are integral (`IsDedekindDomain.FiniteAdeleRing.mem_integralAdeles_of_mul_sub_mem`).
At a place where `z` is not integral, the rows of the hypothesis indexed by the identity rows give
the column bound `Valuation.map_le_one_of_map_mul_add_mulVec_le_one`.

This is the step of the theta lift (GaloisRep 7.1) that shows that an element of the unitary group
fixing the vacuum translated by `z • x` lies in a given level.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.mem_integralAdeles_of_mul_sub_mem`: `G - 1` and `z • (G - 1)`
  are integral.

## Provenance

Adapted from `mem_Ô_of_mul_add_sum_mem_Ô` and `mem_stdLevel_and_mul_mem_Ô_of_kroneckerMap_mem_Ô`
in `src/Lib/GaloisRep/Main/ThetaLift.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean): there the
translation is through a Kronecker product and `G = g⁻¹` for a unitary `g`; here `G` is any matrix.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {n n' : Type*} [Fintype n] [DecidableEq n]

/-- Let the row `ρ p` of `x` be the `p`-th unit vector, let `G` be integral at every place where
`z` is integral, let `D = G - 1`, and let `U` be integral. If `(z • x + U) * G - z • x` is
integral, then so are `D` and `z • D`. -/
theorem mem_integralAdeles_of_mul_sub_mem {z : FiniteAdeleRing R K}
    {x : Matrix n' n (FiniteAdeleRing R K)} {ρ : n ↪ n'} (hρ : ∀ i, x (ρ i) = Pi.single i 1)
    {G : Matrix n n (FiniteAdeleRing R K)}
    (hG : ∀ v : HeightOneSpectrum R, z v ∈ v.adicCompletionIntegers K →
      ∀ i j, G i j v ∈ v.adicCompletionIntegers K)
    {U : Matrix n' n (FiniteAdeleRing R K)} (hU : ∀ i j, U i j ∈ integralAdeles R K)
    (h : ∀ i j, ((z • x + U) * G - z • x) i j ∈ integralAdeles R K) (i j : n) :
    (G - 1) i j ∈ integralAdeles R K ∧ z * (G - 1) i j ∈ integralAdeles R K := by
  set D := G - 1
  set U' : Matrix n n (FiniteAdeleRing R K) := U.submatrix ρ id
  -- Row `ρ p` of the hypothesis is `z * D p j + (U' * D) p j + U' p j`.
  have h_row (p j : n) : z * D p j + (U' * D) p j ∈ integralAdeles R K := by
    have h_eq : ((z • x + U) * G - z • x) (ρ p) j = z * D p j + (U' * D) p j + U' p j := by
      simp [D, U', hρ, Matrix.add_mul, Matrix.mul_apply, Pi.single_apply, Matrix.one_apply,
        mul_sub, Finset.sum_sub_distrib]
      simp only [eq_comm (a := j) (b := p)]
      ring
    have := sub_mem (h (ρ p) j) (hU (ρ p) j)
    rw [h_eq] at this
    convert this using 1
    simp [U']
  have hD_int (i j : n) : D i j ∈ integralAdeles R K := by
    rw [mem_integralAdeles]
    intro v
    by_cases hz : z v ∈ v.adicCompletionIntegers K
    · -- where `z` is integral, so is `G`, hence `D`
      have := hG v hz i j
      simp only [D, Matrix.sub_apply, Matrix.one_apply]
      split_ifs
      · exact sub_mem this (one_mem _)
      · simpa using this
    · -- where `z` is not integral, the column bound applies
      rw [mem_adicCompletionIntegers, not_le] at hz
      rw [mem_adicCompletionIntegers]
      refine Valuation.map_le_one_of_map_mul_add_mulVec_le_one Valued.v hz
        (u := fun p k ↦ U' p k v) (x := fun k ↦ D k j v)
        (fun p k ↦ (mem_adicCompletionIntegers ..).mp (mem_integralAdeles.mp (hU (ρ p) k) v))
        (fun p ↦ ?_) i
      have := (mem_adicCompletionIntegers ..).mp (mem_integralAdeles.mp (h_row p j) v)
      have h_sum : (∑ k, U' p k * D k j) v = ∑ k, U' p k v * D k j v := by
        -- evaluation at `v` is a ring homomorphism, applied entrywise by definition
        exact map_sum (RestrictedProduct.evalRingHom (adicCompletion K) v)
          (fun k ↦ U' p k * D k j) Finset.univ
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, h_sum] using this
  refine ⟨hD_int i j, ?_⟩
  have h_sum : (U' * D) i j ∈ integralAdeles R K :=
    Subalgebra.sum_mem _ fun k _ ↦ mul_mem (hU (ρ i) k) (hD_int k j)
  simpa using sub_mem (h_row i j) h_sum

end IsDedekindDomain.FiniteAdeleRing
