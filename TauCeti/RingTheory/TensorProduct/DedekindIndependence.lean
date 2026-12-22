/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Trace.Basic
import TauCeti.RingTheory.Localization.IntegerMultiple

/-!
# The evaluation of a base change at the embeddings

Let `B` be an `A`-algebra that is free of finite rank, and `C` an `A`-algebra that is a domain.
By Dedekind's independence of characters, the embeddings `B →ₐ[A] C` are linearly independent
over `C`, so the matrix `(η (b i))` of their values on a basis `b` of `B` has a right inverse over
the fraction field of `C`. Clearing denominators, it has a right inverse up to a nonzero scalar
of `C` (`TauCeti.exists_ne_zero_sum_algHom_mul_eq_ite`).

Equivalently, the evaluation map `C ⊗[A] B → ((B →ₐ[A] C) → C)`, sending `c ⊗ b` to the family
`η ↦ c * η b`, has cokernel killed by a nonzero element of `C`
(`TauCeti.exists_ne_zero_forall_exists_liftEquivRight_eq_mul`).
-/

public section

open TensorProduct

namespace TauCeti

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

open scoped Classical in
/-- The matrix `(η (b i))` of the values of the embeddings on a basis `b` of `B` has a right
inverse up to a nonzero scalar of the domain `C`. -/
theorem exists_ne_zero_sum_algHom_mul_eq_ite [IsDomain C] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A B) :
    ∃ c : C, c ≠ 0 ∧ ∃ W : ι → (B →ₐ[A] C) → C,
      ∀ η' η, ∑ i, η' (b i) * W i η = if η' = η then c else 0 := by
  classical
  let E := B →ₐ[A] C
  have : Module.Free A B := .of_basis b
  have : Module.Finite A B := .of_basis b
  have : Fintype E := Fintype.ofFinite E
  let L := FractionRing C
  -- The rows of the matrix are linearly independent over `C` by Dedekind's independence of the
  -- embeddings, hence over the fraction field `L`.
  let Mx : Matrix E ι C := (Algebra.embeddingsMatrix A C b).transpose
  have hrowC : LinearIndependent C Mx.row := by
    convert (linearIndependent_algHom_toLinearMap A B C).map'
      (b.constr C).symm.toLinearMap (b.constr C).symm.ker using 1
    ext η i
    simp [Mx]
  have hrowL : LinearIndependent L (Mx.map (algebraMap C L)).row := by
    rw [← LinearIndependent.iff_fractionRing C L]
    convert hrowC.map' (LinearMap.compLeft (Algebra.linearMap C L) ι)
      (LinearMap.ker_eq_bot.mpr fun f g h ↦ funext fun i ↦
        IsFractionRing.injective C L (congrFun h i)) using 1
    ext η i
    rw [Matrix.row_apply, Matrix.map_apply, Function.comp_apply, LinearMap.compLeft_apply,
      Function.comp_apply, Matrix.row_apply, Algebra.linearMap_apply]
  -- So `Mx` has a right inverse over `L`; clearing its denominators gives the claim.
  obtain ⟨R, hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hrowL.mulVec_surjective
  obtain ⟨⟨c, hc⟩, W, hW⟩ := IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors C) R
  refine ⟨c, nonZeroDivisors.ne_zero hc, fun i η ↦ W i η, fun η' η ↦ ?_⟩
  apply IsFractionRing.injective C L
  have hRW : Mx.map (algebraMap C L) * W.map (algebraMap C L) = algebraMap C L c • 1 := by
    rw [hW, Matrix.mul_smul, hR, algebraMap_smul]
  have := congrFun (congrFun hRW η') η
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Mx,
    Matrix.transpose_apply, Algebra.embeddingsMatrix_apply, smul_eq_mul] at this
  rw [map_sum]
  simpa [apply_ite] using this

/-- The evaluation map `C ⊗[A] B → ((B →ₐ[A] C) → C)` of a free `A`-algebra of finite rank in a
domain `C` has cokernel killed by a nonzero element of `C`: some `c ≠ 0` multiplies every family
of values at the embeddings into the values of a single tensor. -/
theorem exists_ne_zero_forall_exists_liftEquivRight_eq_mul [IsDomain C] [Module.Free A B]
    [Module.Finite A B] :
    ∃ c : C, c ≠ 0 ∧ ∀ y : (B →ₐ[A] C) → C, ∃ x : C ⊗[A] B,
      ∀ η, Algebra.TensorProduct.liftEquivRight A C B C η x = c * y η := by
  classical
  have : Fintype (B →ₐ[A] C) := Fintype.ofFinite _
  let b := Module.Free.chooseBasis A B
  obtain ⟨c, hc, W, hW⟩ := exists_ne_zero_sum_algHom_mul_eq_ite (C := C) b
  have hev (η : B →ₐ[A] C) (c : C) (x : B) :
      Algebra.TensorProduct.liftEquivRight A C B C η (c ⊗ₜ x) = c * η x := by
    simp
  refine ⟨c, hc, fun y ↦ ⟨∑ i, (∑ η, W i η * y η) ⊗ₜ b i, fun η' ↦ ?_⟩⟩
  calc Algebra.TensorProduct.liftEquivRight A C B C η' (∑ i, (∑ η, W i η * y η) ⊗ₜ b i)
      = ∑ η, (∑ i, η' (b i) * W i η) * y η := by
        simp only [map_sum, hev, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = c * y η' := by simp [hW]

end TauCeti
