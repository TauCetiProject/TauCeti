/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.GradedFinite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Grading

/-!
# Finiteness of fixed-content cyclotomic homogeneous pieces

Each homogeneous piece is an image of the corresponding finite piece of the quiver Hecke
algebra, hence is finite over the coefficient ring.
-/

public section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) {n : ℕ}
  [Fact P.IsHomogeneous]

/-- Every homogeneous piece of a fixed-content cyclotomic algebra is a finite module. -/
instance instFiniteContentGradedPiece (ν : I →₀ ℕ) (d : ℤ) :
    Module.Finite k (contentGradedPiece P Λ (n := n) ν d) := by
  rw [contentGradedPiece_eq_map]
  exact Module.Finite.map _ _

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
