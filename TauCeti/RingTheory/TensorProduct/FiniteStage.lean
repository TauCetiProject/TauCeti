/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Unit ideals over finitely generated tensor stages

If an ideal of `A ⊗[R] S` becomes the unit ideal in `B ⊗[R] S`, the unit relation
already holds after enlarging the finitely generated coefficient subalgebra `A` to
another finitely generated subalgebra of `B`.
-/

public section

open TensorProduct

namespace Ideal

variable {R B S : Type*} [CommSemiring R] [CommSemiring B] [CommSemiring S]
  [Algebra R B] [Algebra R S]

/-- Lift the coefficients in a unit relation to a finitely generated stage. -/
private theorem exists_fg_mem_map_over_one {A : Subalgebra R B} (hA : A.FG)
    (J : Ideal (A ⊗[R] S))
    (hJ : J.map (Algebra.TensorProduct.rTensor S A.val).toRingHom = ⊤) :
    ∃ (E : Subalgebra R B) (hAE : A ≤ E), E.FG ∧ ∃ z : E ⊗[R] S,
      z ∈ J.map (Algebra.TensorProduct.rTensor S (Subalgebra.inclusion hAE)).toRingHom ∧
        Algebra.TensorProduct.rTensor S E.val z = 1 := by
  classical
  let f := Algebra.TensorProduct.map A.val (AlgHom.id R S)
  have h1 : (1 : B ⊗[R] S) ∈ Submodule.span (B ⊗[R] S) (f '' (J : Set _)) := by
    -- The span of the image is the underlying submodule of the mapped ideal.
    rw [Ideal.submodule_span_eq, ← AlgHom.coe_toRingHom, ← AlgHom.toRingHom_eq_coe,
      ← Ideal.map_span, Ideal.span_eq, hJ]
    exact Submodule.mem_top
  obtain ⟨n, a, x, hx⟩ := Submodule.mem_span_set'.mp h1
  choose x' hx' hxx using fun i ↦ (x i).property
  choose D hD ha using fun i ↦ TensorProduct.Algebra.exists_of_fg (a i)
  choose a' ha' using ha
  let E := A ⊔ Finset.univ.sup D
  have hAE : A ≤ E := le_sup_left
  have hDE (i : Fin n) : D i ≤ E := le_sup_of_le_right (Finset.le_sup (Finset.mem_univ i))
  have hE : E.FG := hA.sup (Finset.sup_induction Subalgebra.fg_bot
    (fun _ ha _ hb ↦ ha.sup hb) (fun i _ ↦ hD i))
  let g := Algebra.TensorProduct.map (Subalgebra.inclusion hAE) (AlgHom.id R S)
  let b (i : Fin n) :=
    Algebra.TensorProduct.map (Subalgebra.inclusion (hDE i)) (AlgHom.id R S) (a' i)
  let z : E ⊗[R] S := ∑ i, b i * g (x' i)
  refine ⟨E, hAE, hE, z, Ideal.sum_mem _ fun i _ ↦ ?_, ?_⟩
  · exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem g.toRingHom (hx' i))
  · rw [map_sum, ← hx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, ← hxx i, smul_eq_mul]
    congr 1
    · simp only [b, ← AlgHom.comp_apply, Subalgebra.rTensor_val_comp_rTensor_inclusion]
      rw [← AlgHom.rTensor_toLinearMap_apply]
      exact ha' i
    · simp only [g, f, ← AlgHom.comp_apply, Subalgebra.rTensor_val_comp_rTensor_inclusion]

/-- Given a finitely generated coefficient subalgebra `A`, an ideal in `A ⊗[R] S` that becomes
the unit ideal over `B` already becomes the unit ideal at a finitely generated coefficient
stage containing `A`. -/
theorem exists_fg_map_eq_top_tensorProduct {A : Subalgebra R B} (hA : A.FG)
    (J : Ideal (A ⊗[R] S))
    (hJ : J.map (Algebra.TensorProduct.rTensor S A.val).toRingHom = ⊤) :
    ∃ (C : Subalgebra R B) (hAC : A ≤ C), C.FG ∧
      J.map (Algebra.TensorProduct.rTensor S (Subalgebra.inclusion hAC)).toRingHom = ⊤ := by
  obtain ⟨E, hAE, hE, z, hzJ, hz₁⟩ := exists_fg_mem_map_over_one hA J hJ
  -- Pass from the algebra maps to the linear tensor maps used in finite-stage descent.
  have hz : E.val.toLinearMap.rTensor S z = E.val.toLinearMap.rTensor S 1 := by
    rw [AlgHom.rTensor_toLinearMap_apply, AlgHom.rTensor_toLinearMap_apply, map_one]
    exact hz₁
  -- The relation in the full coefficient ring already holds at some larger finite stage.
  obtain ⟨C, hEC, hC, hzC⟩ := TensorProduct.Algebra.eq_of_fg_of_subtype_eq hE hz
  let g := Algebra.TensorProduct.map (Subalgebra.inclusion hEC) (AlgHom.id R S)
  have hunit : g z = 1 := by
    rw [AlgHom.rTensor_toLinearMap_apply, AlgHom.rTensor_toLinearMap_apply, map_one] at hzC
    exact hzC
  refine ⟨C, hAE.trans hEC, hC, (Ideal.eq_top_iff_one _).mpr ?_⟩
  rw [← hunit, ← Ideal.map_rTensor_inclusion_map_rTensor_inclusion hAE hEC J]
  exact Ideal.mem_map_of_mem g.toRingHom hzJ

end Ideal
