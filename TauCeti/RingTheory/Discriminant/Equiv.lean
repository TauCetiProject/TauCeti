/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Discriminant.Regular
import TauCeti.Algebra.Algebra.Bilinear

/-!
# The regular discriminant under isomorphisms

An algebra isomorphism preserves the regular discriminant of any finite family.
In particular, isomorphic rings with finite integral bases have the same signed discriminant.
This allows a computation in a convenient presentation, such as a matrix ring, to be used with
any basis of the original ring.
-/

public section

open Algebra Module

/-- An algebra isomorphism preserves the regular discriminant of any finite family. -/
@[simp]
theorem Algebra.regularDiscr_algEquiv {R S T ι : Type*} [CommRing R] [Ring S] [Ring T]
    [Algebra R S] [Algebra R T] [Fintype ι] [DecidableEq ι] (e : S ≃ₐ[R] T) (b : ι → S) :
    regularDiscr R (e ∘ b) = regularDiscr R b := by
  rw [regularDiscr_def, regularDiscr_def]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Function.comp_apply, regularTraceForm_apply, ← map_mul,
    TauCeti.Algebra.lmul_eq_lsmul, TauCeti.Algebra.lsmul_eq_mulLeft]
  rw [← AlgEquiv.linearEquivConj_mulLeft, LinearMap.trace_conj']

/-- Isomorphic rings have equal regular discriminants in arbitrary finite integral bases,
even when the bases have different index types. -/
theorem RingEquiv.regularDiscr_eq {S T ι κ : Type*} [Ring S] [Ring T]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : S ≃+* T) (b : Basis ι ℤ S) (c : Basis κ ℤ T) :
    regularDiscr ℤ b = regularDiscr ℤ c := by
  let d := b.map e.toIntAlgEquiv.toLinearEquiv
  have h : regularDiscr ℤ d = regularDiscr ℤ b := by
    simpa only [d, Basis.coe_map, AlgEquiv.coe_toLinearEquiv] using
      regularDiscr_algEquiv e.toIntAlgEquiv b
  rw [← h, regularDiscr_eq_regularDiscr d (c.reindex (c.indexEquiv d)),
    Basis.coe_reindex, regularDiscr_reindex]
