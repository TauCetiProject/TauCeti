/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Linear maps on generated subalgebras

A linear map satisfying a twisted Leibniz rule preserves an algebra-generated subalgebra when
it sends the unit and the generators into that subalgebra and the twist preserves it.
This applies to the differential of a graded subalgebra through its Koszul twist.
-/

public section

namespace Subalgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- A twisted Leibniz linear map preserves a generated subalgebra if it preserves the generators
and the unit, and its twist preserves the subalgebra. -/
theorem map_mem_of_adjoin_eq (T : Subalgebra R A) (d : A →ₗ[R] A) (σ : A → A)
    (hl : ∀ a b, d (a * b) = d a * b + σ a * d b) (h1 : d 1 ∈ T)
    (hσ : ∀ a ∈ T, σ a ∈ T) {S : Set A} (hS : Algebra.adjoin R S = T)
    (hdS : ∀ a ∈ S, d a ∈ T) {a : A} (ha : a ∈ T) : d a ∈ T := by
  rw [← hS] at ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact hdS a ha
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    exact T.smul_mem h1 r
  | add a b ha hb iha ihb =>
    simpa only [map_add] using T.add_mem iha ihb
  | mul a b ha hb iha ihb =>
    rw [hl]
    exact T.add_mem (T.mul_mem iha (hS ▸ hb)) (T.mul_mem (hσ a (hS ▸ ha)) ihb)

end Subalgebra
