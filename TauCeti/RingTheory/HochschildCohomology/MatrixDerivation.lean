/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildCohomology.Separable
import Mathlib.Algebra.Central.Matrix
import TauCeti.Algebra.Subalgebra.Center
import TauCeti.LinearAlgebra.Matrix.Derivation

/-!
# Derivations and centre of a matrix algebra as Hochschild cocycles

For a commutative ring `K`, the degree-one Hochschild cocycles of `Matrix ι ι K` with coefficients
in itself are its derivations. The matrix algebra is separable, so they are all inner
(`TauCeti.IsSeparabilityIdempotent.hochschildBimoduleCocycles_one_eq_range`), and
`m ↦ (a ↦ a m - m a)` identifies them with the inner derivations `ad(Matrix ι ι K)`. The
degree-zero cocycles are the centre, the scalar matrices.

## Main results

* `TauCeti.finrank_hochschildBimoduleCocycles_one_matrix`: over a nontrivial commutative ring
  `K`, the derivations of `Matrix ι ι K` have dimension `card ι ^ 2 - 1`.
* `TauCeti.finrank_hochschildBimoduleCocycles_zero_matrix`: for nonempty `ι`, the centre of
  `Matrix ι ι K` has dimension `1`.
-/

public section

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K ι : Type*) [Fintype ι] [DecidableEq ι] [CommRing K]

/-- The centre of `Matrix ι ι K` for nonempty `ι`, as the degree-zero Hochschild cocycles, is
one-dimensional. -/
theorem finrank_hochschildBimoduleCocycles_zero_matrix [Nonempty ι] :
    Module.finrank K (hochschildBimoduleCocycles K (Matrix ι ι K) (Matrix ι ι K) 0) = 1 := by
  let c := (MultilinearMap.constLinearEquivOfIsEmpty K (RingHom.id K)
    (fun _ : Fin 0 ↦ Matrix ι ι K) (Matrix ι ι K)).symm
  have hc : (hochschildBimoduleCocycles K _ _ 0).map c.toLinearMap =
      Subalgebra.toSubmodule (Subalgebra.center K (Matrix ι ι K)) := by
    ext m
    rw [Submodule.mem_map_equiv, mem_hochschildBimoduleCocycles_zero_iff,
      Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff]
    simp [c, eq_comm]
  have : FaithfulSMul K (Matrix ι ι K) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    fun r s h ↦ by simpa [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_eq_diagonal_iff] using h
  rw [← c.finrank_map_eq, hc]
  exact finrank_center_of_isCentral K (Matrix ι ι K)

variable [Nontrivial K]

/-- **The derivations of `Matrix ι ι K` have dimension `card ι ^ 2 - 1`.** They are the
degree-one Hochschild cocycles; they are all inner, and `m ↦ (a ↦ a m - m a)` identifies them
with the inner derivations `ad(Matrix ι ι K)`. -/
theorem finrank_hochschildBimoduleCocycles_one_matrix :
    Module.finrank K (hochschildBimoduleCocycles K (Matrix ι ι K) (Matrix ι ι K) 1) =
      Fintype.card ι ^ 2 - 1 := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have : Subsingleton ((Fin 1 → Matrix ι ι K) →ₘₗ[K] Matrix ι ι K) :=
      ⟨fun _ _ ↦ MultilinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
    simp [Module.finrank_zero_of_subsingleton]
  | inr h =>
    let c := MultilinearMap.constLinearEquivOfIsEmpty K (RingHom.id K)
      (fun _ : Fin 0 ↦ Matrix ι ι K) (Matrix ι ι K)
    let φ := MultilinearMap.ofSubsingletonₗ K (RingHom.id K) (Matrix ι ι K) (Matrix ι ι K)
      (0 : Fin 1)
    have hc : hochschildBimoduleCoboundary K _ _ 0 ∘ₗ c.toLinearMap =
        φ.toLinearMap ∘ₗ (-(LieAlgebra.ad K (Matrix ι ι K)).toLinearMap) := by
      refine LinearMap.ext fun m ↦ MultilinearMap.ext fun a ↦ ?_
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, MultilinearMap.constLinearEquivOfIsEmpty_apply,
        hochschildBimoduleCoboundary_constOfIsEmpty]
      simp [φ, Ring.lie_def]
    rw [(isSeparabilityIdempotent_matrix_sum_single K (Classical.arbitrary ι)
      ).hochschildBimoduleCocycles_one_eq_range (Matrix ι ι K),
      ← LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range c), hc, LinearMap.range_comp,
      LinearMap.range_neg, φ.finrank_map_eq]
    exact Matrix.finrank_adRange K ι

end TauCeti
