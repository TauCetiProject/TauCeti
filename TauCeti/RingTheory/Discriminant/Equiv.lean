/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Discriminant.Regular

/-!
# The regular discriminant under ring isomorphisms

An isomorphism of rings with finite integral bases preserves their signed regular discriminant.
This allows a computation in a convenient presentation, such as a matrix ring, to be used with
any basis of the original ring.
-/

public section

open Algebra Module

/-- Isomorphic rings have equal regular discriminants in arbitrary finite integral bases,
even when the bases have different index types. -/
theorem RingEquiv.regularDiscr_eq {S T ι κ : Type*} [Ring S] [Ring T]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : S ≃+* T) (b : Basis ι ℤ S) (c : Basis κ ℤ T) :
    regularDiscr ℤ b = regularDiscr ℤ c := by
  let d := b.map e.toIntAlgEquiv.toLinearEquiv
  have h : d.toMatrix (e.toIntAlgEquiv.toAlgHom ∘ b) = 1 := by
    simpa [d, Basis.coe_map] using d.toMatrix_self
  rw [regularDiscr_eq_det_toMatrix_comp_sq_mul e.toIntAlgEquiv.toAlgHom e.injective b d,
    h, Matrix.det_one, one_pow, one_mul]
  rw [regularDiscr_eq_regularDiscr d (c.reindex (c.indexEquiv d)),
    Basis.coe_reindex, regularDiscr_reindex]
