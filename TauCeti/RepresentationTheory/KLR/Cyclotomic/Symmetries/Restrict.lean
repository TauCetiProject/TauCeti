/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Restrict.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Symmetries.Basic
public import TauCeti.RepresentationTheory.KLR.Symmetries.Restrict

/-!
# Colour restriction and cyclotomic horizontal reflection

Horizontal reflection on the cyclotomic quiver Hecke algebra commutes with restriction along
an embedding of colour sets. This compares the anti-involutions on finite-colour realizations
of a cyclotomic block.
-/

public section

open MulOpposite

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ} {Λ : I → ℕ}

variable {J : Type*} [Fintype J] [DecidableEq J] {A' : SymmetrizableDatum J}
  {P' : Parameters A' k} {Λ' : J → ℕ} (f : J ↪ I)
  (hQ : ∀ i j, P.Q (f i) (f j) = P'.Q i j) (hΛ : ∀ c, Λ (f c) = Λ' c)

/-- Cyclotomic colour restriction commutes with horizontal reflection. -/
@[simp]
theorem restrictColors_unop_reverseOpEquiv (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    restrictColors f hQ hΛ (unop (reverseOpEquiv P n Λ x)) =
      unop (reverseOpEquiv P' n Λ' (restrictColors f hQ hΛ x)) := by
  obtain ⟨a, rfl⟩ := mkAlgHom_surjective x
  simp [reverseOpEquiv_mkAlgHom, restrictColors_mkAlgHom]

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
