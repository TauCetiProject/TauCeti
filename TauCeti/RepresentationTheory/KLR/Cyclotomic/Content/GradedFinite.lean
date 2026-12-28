/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.EulerCharacteristic.GradedDimension
public import TauCeti.RepresentationTheory.KLR.Content.Graded.Finite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Grading
import TauCeti.Algebra.Module.GradedModule.Basis
import TauCeti.RepresentationTheory.KLR.Cyclotomic.Finite

/-!
# Finiteness of fixed-content cyclotomic homogeneous pieces

Each homogeneous piece of `R^Λ(ν)` is the image of the corresponding piece of `R(ν)`, so it is
finite over the coefficient ring whenever that piece is, in particular for homogeneous
parameters. Over a field, each block decomposed by its homogeneous pieces has finite Laurent
support.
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

/-- Over a field, a fixed-content cyclotomic block that is decomposed by its homogeneous pieces,
for example for homogeneous parameters, has finite Laurent support. -/
theorem hasFiniteLaurentSupport_contentGradedPiece {K : Type*} [Field K]
    (Q : Parameters A K) (Λ : I → ℕ) (ν : I →₀ ℕ)
    [DirectSum.Decomposition (contentGradedPiece Q Λ (n := n) ν)] :
    HasFiniteLaurentSupport K (fun p ↦ contentGradedPiece Q Λ (n := n) ν p) := by
  let G := InternalGrading.ofDecomposition (contentGradedPiece Q Λ (n := n) ν)
  have hg : G.piece = _ := InternalGrading.ofDecomposition_piece _
  have hs := G.hasFiniteLaurentSupport
  rw [hg] at hs
  exact hs

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
