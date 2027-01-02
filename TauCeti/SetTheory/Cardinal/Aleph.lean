/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Univ

/-!
# Finite-index aleph bounds

Bounds by a finite-index aleph persist under shrinking, dependent sums and finite products.
-/

public section

universe v u

namespace Cardinal

/-- Any type of cardinality at most `ℵₙ` (for finite `n`) is `v`-small in every universe `v`. -/
theorem small_of_mk_le_aleph {α : Type u} {n : ℕ}
    (hα : #α ≤ Cardinal.aleph.{u} n) : Small.{v} α :=
  Cardinal.small_of_lift_mk_le_lift (c := Cardinal.aleph.{v} n) (by
    simpa only [Cardinal.lift_aleph, Ordinal.lift_natCast] using Cardinal.lift_le.{v}.2 hα)

/-- If `A` is small in `v` and `#A ≤ ℵₙ`, then the shrunk copy `Shrink.{v} A` has cardinality at
most `ℵₙ` (in `v`). -/
theorem mk_shrink_le_aleph (A : Type u) [Small.{v} A] {n : ℕ}
    (hA : #A ≤ Cardinal.aleph.{u} n) :
    #(Shrink.{v} A) ≤ Cardinal.aleph.{v} n := by
  rw [← Cardinal.lift_le.{u}, Cardinal.lift_mk_shrink']
  simpa only [Cardinal.lift_aleph, Ordinal.lift_natCast] using Cardinal.lift_le.{v}.2 hA

/-- The cardinality of a sigma type of size at most `ℵₙ` with fibres of size at most `ℵₙ` is at
most `ℵₙ`. -/
lemma mk_sigma_le_aleph {n : ℕ} {α : Type v} {β : α → Type v}
    (hα : #α ≤ Cardinal.aleph.{v} n) (hβ : ∀ i, #(β i) ≤ Cardinal.aleph.{v} n) :
    #(Σ i, β i) ≤ Cardinal.aleph.{v} n := by
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_mk_mul_iSup _).trans <|
    Cardinal.mul_le_of_le (aleph0_le_aleph _) hα (ciSup_le' hβ)

/-- The cardinality of a finite product of types of cardinality at most `ℵₙ` is at most `ℵₙ`. -/
lemma mk_pi_fin_le_aleph {n k : ℕ} {α : Fin k → Type v}
    (hα : ∀ i, #(α i) ≤ Cardinal.aleph.{v} n) :
    #(∀ i, α i) ≤ Cardinal.aleph.{v} n := by
  rw [Cardinal.mk_pi]
  refine (Cardinal.prod_le_prod _ (fun _ ↦ Cardinal.aleph.{v} n) hα).trans ?_
  rw [Cardinal.prod_const, Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero]
  exact Cardinal.power_nat_le (aleph0_le_aleph _)

end Cardinal
