/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.LinearAlgebra.Matrix.Valuation.Dominant
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

/-!
# Integrality of `G - 1` from a translated frame

Let `x` be an `n' × n` matrix over the finite adeles of a Dedekind domain, some `n` of whose rows
form the identity matrix, and let `z` be a finite adele. If `G` is integral at every place where
`z` is integral, `U` is integral, and `(z • x + U) * G - z • x` is integral, then `G - 1` and
`z • (G - 1)` are integral
(`IsDedekindDomain.FiniteAdeleRing.sub_one_mem_integralAdeles_and_mul_sub_one_mem`).
At a place where `z` is not integral, the rows of the hypothesis indexed by the identity rows give
the column bound
`Valuation.forall_map_le_one_of_map_mul_add_mulVec_le_one`.

This is the step of the theta lift that shows that an element of the unitary group
fixing the vacuum translated by `z • x` lies in a given level.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.sub_one_mem_integralAdeles_and_mul_sub_one_mem`: `G - 1` and
  `z • (G - 1)` are integral.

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
theorem sub_one_mem_integralAdeles_and_mul_sub_one_mem {z : FiniteAdeleRing R K}
    {x : Matrix n' n (FiniteAdeleRing R K)} {ρ : n → n'} (hρ : ∀ i, x (ρ i) = Pi.single i 1)
    {G : Matrix n n (FiniteAdeleRing R K)}
    (hG : ∀ v : HeightOneSpectrum R, z v ∈ v.adicCompletionIntegers K →
      ∀ i j, G i j v ∈ v.adicCompletionIntegers K)
    {U : Matrix n' n (FiniteAdeleRing R K)} (hU : ∀ i j, U i j ∈ integralAdeles R K)
    (h : ∀ i j, ((z • x + U) * G - z • x) i j ∈ integralAdeles R K) (i j : n) :
    (G - 1) i j ∈ integralAdeles R K ∧ z * (G - 1) i j ∈ integralAdeles R K := by
  obtain ⟨D, rfl⟩ : ∃ D, G = D + 1 := ⟨G - 1, (sub_add_cancel G 1).symm⟩
  rw [add_sub_cancel_right]
  let U' : Matrix n n (FiniteAdeleRing R K) := U.submatrix ρ id
  have hU' (p k : n) : U' p k ∈ integralAdeles R K := hU (ρ p) k
  -- Row `ρ p` of the hypothesis is `z * D p j + (U' * D) p j + U' p j`.
  have h_row (p j : n) : z * D p j + (U' * D) p j ∈ integralAdeles R K := by
    have h_mul : ((z • x + U) * (D + 1) : Matrix n' n (FiniteAdeleRing R K)) (ρ p) j =
        z * (D + 1) p j + (U' * (D + 1)) p j := by
      have hr : (z • x + U) (ρ p) = z • Pi.single p 1 + U' p := by
        ext k
        simp only [Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, hρ, U',
          Matrix.submatrix_apply, id_eq]
      rw [Matrix.mul_apply', hr, add_dotProduct, smul_dotProduct, single_one_dotProduct,
        smul_eq_mul, ← Matrix.mul_apply']
    have h_eq : ((z • x + U) * (D + 1) - z • x : Matrix n' n (FiniteAdeleRing R K)) (ρ p) j -
        U' p j =
        z * D p j + (U' * D) p j := by
      rw [Matrix.sub_apply, h_mul, Matrix.smul_apply, hρ, smul_eq_mul, ← Matrix.one_eq_pi_single,
        Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.add_apply]
      ring
    exact h_eq ▸ sub_mem (h (ρ p) j) (hU' p j)
  -- `D` is integral where `z` is, since `G` is, and elsewhere by the column bound.
  have hv (v : HeightOneSpectrum R) (a : FiniteAdeleRing R K) :
      Valued.v.comap (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K) a ≤ 1 ↔
        a v ∈ v.adicCompletionIntegers K := by
    rw [Valuation.comap_apply, RingHom.coe_coe, proj_apply, mem_adicCompletionIntegers]
  have hD_int (i j : n) : D i j ∈ integralAdeles R K :=
    mem_integralAdeles.2 fun v ↦ (hv v _).1 <|
      Valuation.forall_map_le_one_of_map_mul_add_mulVec_le_one
        (fun v : HeightOneSpectrum R ↦
          Valued.v.comap (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K))
        (z := z) (u := U') (x := fun k ↦ D k j)
        (fun v hz i ↦ (hv v _).2 <| by
          have h_one := mem_integralAdeles.1
            (one_mem (integralAdeles R K).toSubring.matrix i j) v
          simpa using sub_mem (hG v ((hv v z).1 hz) i j) h_one)
        (fun v p k ↦ (hv v _).2 (mem_integralAdeles.1 (hU' p k) v))
        (fun v p ↦ (hv v _).2 (mem_integralAdeles.1 (h_row p j) v)) v i
  exact ⟨hD_int i j, by simpa using sub_mem (h_row i j) (Matrix.mul_apply_mem hU' hD_int i j)⟩

end IsDedekindDomain.FiniteAdeleRing
