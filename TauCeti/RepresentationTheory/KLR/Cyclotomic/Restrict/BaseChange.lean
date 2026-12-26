/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Restrict.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.BaseChange.Basic
public import TauCeti.RepresentationTheory.KLR.Restrict.BaseChange

/-!
# Colour restriction and change of coefficients for cyclotomic quiver Hecke algebras

Colour restriction commutes with arbitrary coefficient change on cyclotomic quotients,
as follows from the same commutation on the ambient quiver Hecke algebras.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I k k' : Type*} [Fintype I] [DecidableEq I] [CommRing k] [CommRing k']
  {A : SymmetrizableDatum I} {P : Parameters A k} {P' : Parameters A k'} {n : ℕ} {Λ : I → ℕ}

/-- Cyclotomic colour restriction commutes with arbitrary coefficient change. -/
theorem restrictColors_map {J : Type*} [Fintype J] [DecidableEq J]
    {B : SymmetrizableDatum J} {Q : Parameters B k} {Q' : Parameters B k'}
    {Λ' : J → ℕ} (g : k →+* k') (hP : P.map g = P') (hQ : Q.map g = Q')
    (f : J ↪ I) (h : ∀ i j, P.Q (f i) (f j) = Q.Q i j)
    (hΛ : ∀ j, Λ (f j) = Λ' j) (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    restrictColors f (Parameters.Q_comp_eq_of_map_eq g hP hQ f h) hΛ (map g hP x) =
      map g hQ (restrictColors f h hΛ x) := by
  obtain ⟨w, rfl⟩ := mkAlgHom_surjective x
  simp only [map_mkAlgHom, restrictColors_mkAlgHom]
  rw [QuiverHeckeAlgebra.restrictColors_map]

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
