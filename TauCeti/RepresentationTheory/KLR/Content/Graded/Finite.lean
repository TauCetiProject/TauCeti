/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Grading
public import TauCeti.RepresentationTheory.KLR.Graded.Finite

/-!
# Finiteness of the homogeneous pieces of fixed-content quiver Hecke algebras

For homogeneous parameters, each homogeneous piece of a fixed-content algebra `R(ν)` is the
image of the ambient piece under the content projection. Hence the pieces are finitely generated
over every commutative coefficient ring and vanish in sufficiently negative degree.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) {n : ℕ} [Fact P.IsHomogeneous]

/-- For homogeneous parameters, every homogeneous piece of a fixed-content algebra `R(ν)` is a
finitely generated module over the coefficient ring. -/
instance instFiniteContentGradedPiece (ν : I →₀ ℕ) (d : ℤ) :
    Module.Finite k (contentGradedPiece P (n := n) ν d) := by
  rw [Module.Finite.iff_fg, contentGradedPiece_eq_map]
  exact (Module.Finite.iff_fg.mp inferInstance).map _

/-- For homogeneous parameters, the homogeneous pieces of a fixed-content algebra `R(ν)` vanish in
sufficiently negative degree. -/
theorem exists_forall_lt_contentGradedPiece_eq_bot (ν : I →₀ ℕ) :
    ∃ N : ℤ, ∀ d < N, contentGradedPiece P (n := n) ν d = ⊥ := by
  obtain ⟨N, hN⟩ := exists_forall_lt_gradedPiece_eq_bot P (n := n)
  exact ⟨N, fun d hd => by rw [contentGradedPiece_eq_map, hN d hd, Submodule.map_bot]⟩

end TauCeti.KLR.QuiverHeckeAlgebra
