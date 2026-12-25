/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Grading
public import TauCeti.RepresentationTheory.KLR.Graded.Finite

/-!
# Finiteness of the homogeneous pieces of cyclotomic quiver Hecke algebras

Each homogeneous piece of the cyclotomic quotient `R^Λ` is the image of the piece of the same
degree of the quiver Hecke algebra. For homogeneous parameters those pieces are finitely
generated over the coefficient ring and vanish in sufficiently negative degree, so the same holds
for `R^Λ`, over every commutative ring and for every weight `Λ`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ) (Λ : I → ℕ) [Fact P.IsHomogeneous]

/-- For homogeneous parameters, every homogeneous piece of the cyclotomic quotient is a finitely
generated module over the coefficient ring. -/
instance instFiniteGradedPiece (d : ℤ) : Module.Finite k (gradedPiece P n Λ d) := by
  rw [Module.Finite.iff_fg, gradedPiece_def]
  exact (Module.Finite.iff_fg.mp inferInstance).map _

/-- For homogeneous parameters, the homogeneous pieces of the cyclotomic quotient vanish in
sufficiently negative degree. -/
theorem exists_forall_lt_gradedPiece_eq_bot :
    ∃ N : ℤ, ∀ d < N, gradedPiece P n Λ d = ⊥ := by
  obtain ⟨N, hN⟩ := QuiverHeckeAlgebra.exists_forall_lt_gradedPiece_eq_bot P (n := n)
  exact ⟨N, fun d hd => by rw [gradedPiece_def, hN d hd, Submodule.map_bot]⟩

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
