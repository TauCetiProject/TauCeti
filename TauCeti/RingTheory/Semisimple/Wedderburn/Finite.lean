/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Public: the types occurring in the exported statement.
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Jacobson.Radical
-- Non-public: used only inside the proof. A finite ring is Artinian, so its radical quotient is
-- semisimple; Wedderburn--Artin presents it with division rings, which are fields by Wedderburn's
-- little theorem.
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# The radical quotient of a finite ring

For a finite ring `A`, the quotient `A ⧸ J(A)` by the Jacobson radical is a finite product
`∏ᵢ Mat_{nᵢ}(Kᵢ)` of matrix rings of positive size over finite fields: `A` is Artinian, so the
quotient is semisimple and Wedderburn–Artin presents it as a product of matrix rings over division
rings, and each of these division rings is finite, hence a field by Wedderburn's little theorem.

## Main results

* `TauCeti.exists_ringEquiv_quotient_jacobson_pi_matrix_field`: the radical quotient of a finite
  ring is a finite product of matrix rings over finite fields.
-/

public section

namespace TauCeti

universe u

/-- **The radical quotient of a finite ring.** For a finite ring `A`, the quotient `A ⧸ J(A)` by
the Jacobson radical is a finite product `∏ᵢ Mat_{nᵢ}(Kᵢ)` of matrix rings of positive size over
finite fields. -/
theorem exists_ringEquiv_quotient_jacobson_pi_matrix_field (A : Type u) [Ring A] [Finite A] :
    ∃ (r : ℕ) (K : Fin r → Type u) (_ : ∀ i, Field (K i)) (_ : ∀ i, Finite (K i))
      (n : Fin r → ℕ), (∀ i, NeZero (n i)) ∧
      Nonempty (A ⧸ Ring.jacobson A ≃+* ∀ i, Matrix (Fin (n i)) (Fin (n i)) (K i)) := by
  have : IsArtinianRing A := isArtinian_of_finite
  have : Finite (A ⧸ Ring.jacobson A) := .of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨r, D, d, _, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (A ⧸ Ring.jacobson A)
  -- Each `D i` is finite, being the image of the top-left entry of the `i`-th block; so it is a
  -- field by Wedderburn's little theorem.
  have hD (i : Fin r) : Finite (D i) := by
    have : Finite (∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) := .of_equiv _ e.toEquiv
    exact .of_surjective (fun x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i) ↦ x i 0 0)
      fun y ↦ ⟨Pi.single i (Matrix.of fun _ _ ↦ y), by simp⟩
  exact ⟨r, D, fun i ↦ littleWedderburn (D i), hD, d, hd, ⟨e⟩⟩

end TauCeti
