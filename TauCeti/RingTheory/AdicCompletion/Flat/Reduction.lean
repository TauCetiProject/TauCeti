/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Ideal.Maps

/-!
# Finite reductions of a completed algebra

Membership in an extended ideal implies the corresponding congruence at each finite level.
For a finitely generated ideal, completion preserves flatness modulo its powers.
-/

public section

open scoped TensorProduct

variable {A T : Type*} [CommRing A] [CommRing T] [Algebra A T] {r d : A}

/-- Completing along a finitely generated ideal preserves flatness of the reductions
modulo its powers, since these reductions do not change. -/
theorem Ideal.FG.flat_quotient_of_flat_quotient {I : Ideal A} (hI : I.FG)
    {n : ℕ} (hflat : Module.Flat (A ⧸ I ^ n) ((A ⧸ I ^ n) ⊗[A] T)) :
    Module.Flat (A ⧸ I ^ n)
      ((A ⧸ I ^ n) ⊗[A] AdicCompletion (I.map (algebraMap A T)) T) := by
  exact Module.Flat.of_linearEquiv (LinearEquiv.extendScalarsOfSurjective
    (Ideal.Quotient.mk_surjective (I := I ^ n))
    ((TensorProduct.quotTensorEquivQuotSMul _ _).trans
      ((AdicCompletion.quotientPowSMulTopEquiv hI n).trans
        (TensorProduct.quotTensorEquivQuotSMul T _).symm)))

open AdicCompletion

/-- Reduction of a congruence in the completed algebra to a finite level. -/
theorem Ideal.mem_sup_of_adicCompletion_mem_map {T : Type*} [CommRing T] [Algebra A T]
    (J K : Ideal A) {x : T}
    (h : of (J.map (algebraMap A T)) T x ∈
      K.map (algebraMap A (AdicCompletion (J.map (algebraMap A T)) T))) (n : ℕ) :
    x ∈ ((J ^ n ⊔ K) • ⊤ : Submodule A T) := by
  let L := J.map (algebraMap A T)
  have h' : of L T x ∈ (K.map (algebraMap A T)).map (algebraMap T (AdicCompletion L T)) := by
    rw [Ideal.map_algebraMap_map_algebraMap]
    exact h
  obtain ⟨a, ha, he⟩ := AdicCompletion.exists_mem_mk_eq_evalₐ h' n
  rw [evalₐ_of] at he
  have hx : x - a ∈ L ^ n := Ideal.Quotient.eq.mp he.symm
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_sup, Ideal.map_pow]
  exact Submodule.mem_sup.mpr ⟨x - a, hx, a, ha, sub_add_cancel _ _⟩
