/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.RepresentationTheory.PeriodRing.Regular
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import TauCeti.Data.Matrix.Transition

/-!
# Transition matrices and crystalline Frobenius normalization over period rings

Over a regular period ring `B` for `G` with invariant field `E`, we specialize the general
transition-matrix lifting theorem `Matrix.exists_transition_matrix_of_mul_map_eq` to show that
`M⁻¹ * N` lifts to an invertible matrix over `E`, and establish the Frobenius transition-matrix
normalization for scaled period matrices `U` lifting `(e * τ) ^ a • M`.

## Main results

* `TauCeti.IsRegularPeriodRing.exists_transition_matrix`: the transition matrix between two
  solutions of `R g * g(M) = M` lifts to an invertible matrix over `E`.
* `Matrix.exists_map_eq_pow_smul_mul_of_map_eq_pow_smul`: constructs the invertible Frobenius
  transition matrix `F = (φA e) ^ a • X` over `S` satisfying `U.map φA = v ^ a • (U * F)`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean` (`exists_transition_matrix` and
`exists_frob_of_hasInvariantColumns`).
-/

public section

namespace TauCeti.IsRegularPeriodRing

/-- Over a regular period ring `B` for `G` with invariant field `E`, the transition matrix
`M⁻¹ * N` between two solutions of `R g * g(M) = M` lifts to an invertible matrix over `E`. -/
theorem exists_transition_matrix {κ F E G B : Type*} [Fintype κ] [DecidableEq κ]
    [Field F] [Field E] [CommRing B] [Algebra F B] [Algebra E B]
    [Monoid G] [MulSemiringAction G B] (h : IsRegularPeriodRing F E G B)
    {R : G → Matrix κ κ B} {M N : (Matrix κ κ B)ˣ}
    (hM : ∀ g, R g * M.val.map (MulSemiringAction.toRingHom G B g) = M.val)
    (hN : ∀ g, R g * N.val.map (MulSemiringAction.toRingHom G B g) = N.val) :
    ∃ X X' : Matrix κ κ E, X.map (algebraMap E B) = M⁻¹.val * N.val ∧
      X'.map (algebraMap E B) = N⁻¹.val * M.val ∧ X' * X = 1 ∧ X * X' = 1 := by
  have := h.isDomain
  obtain ⟨X, X', -, -, hX, hX', h1, h2⟩ :=
    Matrix.exists_transition_matrix_of_mul_map_eq
      (S := ⊤) (algebraMap E B).injective hM hN fun b hb ↦ by
        obtain ⟨e, he⟩ := h.exists_algebraMap_mul_eq one_ne_zero fun g ↦ by simpa using hb g
        exact ⟨e, trivial, by simpa using he⟩
  exact ⟨X, X', hX, hX', h1, h2⟩

end TauCeti.IsRegularPeriodRing

namespace Matrix

/-- If `U` lifts `(e * τ) ^ a • M`, `φ(ι τ) = ι(e * τ * v)`, `φA e ∈ S` has inverse `w ∈ S`, and
`X, X'` over `S` satisfy `X' * X = 1` and `X.map ι = M⁻¹ * φ(M)`, then the Frobenius transition
matrices `F = (φA e) ^ a • X` and `F' = w ^ a • X'` lie over `S`, satisfy `F' * F = F * F' = 1`,
and give `U.map φA = v ^ a • (U * F)`. -/
theorem exists_map_eq_pow_smul_mul_of_map_eq_pow_smul {κ A B : Type*} [Fintype κ] [DecidableEq κ]
    [CommSemiring A] [CommSemiring B] {ι : A →+* B} (hι : Function.Injective ι)
    {φA : A →+* A} {φ : B →+* B} (hcomp : ∀ x, ι (φA x) = φ (ι x)) {S : Subsemiring A}
    {e τ v w : A} {a : ℕ} {M : (Matrix κ κ B)ˣ} {U : Matrix κ κ A}
    (hU : U.map ι = ι (e * τ) ^ a • M.val) (hφτ : φ (ι τ) = ι (e * τ * v)) (hφe : φA e ∈ S)
    (hw : w ∈ S) (hwe : w * φA e = 1) {X X' : Matrix κ κ A} (hX_mem : ∀ i j, X i j ∈ S)
    (hX'_mem : ∀ i j, X' i j ∈ S) (hX : X.map ι = M⁻¹.val * M.val.map φ) (hX'X : X' * X = 1) :
    ∃ F F' : Matrix κ κ A, (∀ i j, F i j ∈ S) ∧ (∀ i j, F' i j ∈ S) ∧
      F' * F = 1 ∧ F * F' = 1 ∧ U.map φA = v ^ a • (U * F) := by
  have hXX' : X * X' = 1 := mul_eq_one_comm.mp hX'X
  refine ⟨φA e ^ a • X, w ^ a • X', fun i j ↦ S.mul_mem (S.pow_mem hφe a) (hX_mem i j),
    fun i j ↦ S.mul_mem (S.pow_mem hw a) (hX'_mem i j),
    by rw [smul_mul_smul, ← mul_pow, hwe, one_pow, one_smul, hX'X],
    by rw [smul_mul_smul, ← mul_pow, mul_comm (φA e), hwe, one_pow, one_smul, hXX'],
    Matrix.map_injective hι ?_⟩
  have hUφ : (U.map φA).map ι = (φ (ι e) * ι (e * τ * v)) ^ a • M.val.map φ := by
    ext i j; simpa [hcomp, hφτ, map_mul, mul_pow] using congrArg φ (congrFun (congrFun hU i) j)
  have hF : (φA e ^ a • X).map ι = φ (ι e) ^ a • (M⁻¹.val * M.val.map φ) := by
    ext i j; simpa [hcomp] using congrArg (φ (ι e) ^ a * ·) (congrFun (congrFun hX i) j)
  have hmul : (U * (φA e ^ a • X)).map ι = (ι (e * τ) * φ (ι e)) ^ a • M.val.map φ := by
    rw [Matrix.map_mul, hU, hF, smul_mul_smul, ← mul_pow, ← mul_assoc, M.mul_inv, one_mul]
  dsimp only; rw [hUφ]; ext i j
  have he := congrFun (congrFun hmul i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow] at he ⊢
  rw [he]; simp only [mul_pow]; ac_rfl

end Matrix
