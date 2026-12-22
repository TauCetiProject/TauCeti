/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Graded.Finite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Grading

/-!
# Finiteness of fixed-content cyclotomic homogeneous pieces

Each homogeneous piece of `R^Λ(ν)` is the image of the corresponding piece of `R(ν)`, so it is
finite over the coefficient ring whenever that piece is, in particular for homogeneous
parameters.
-/

public section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) {n : ℕ}

/-- A homogeneous piece of a fixed-content cyclotomic algebra is a finite module whenever the
corresponding piece of the fixed-content quiver Hecke algebra is, for example for homogeneous
parameters. -/
instance instFiniteContentGradedPiece (ν : I →₀ ℕ) (d : ℤ)
    [Module.Finite k (QuiverHeckeAlgebra.contentGradedPiece P (n := n) ν d)] :
    Module.Finite k (contentGradedPiece P Λ (n := n) ν d) := by
  rw [contentGradedPiece_eq_map]
  exact Module.Finite.map _ _

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
