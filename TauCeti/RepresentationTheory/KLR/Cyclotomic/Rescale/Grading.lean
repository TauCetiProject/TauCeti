/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Rescale.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Grading
public import TauCeti.RepresentationTheory.KLR.Rescale.Grading

/-!
# Graded rescaling of cyclotomic quiver Hecke algebras

The rescaling of Rouquier's quiver Hecke presentation preserves the span of words of each
degree. This carries over to the images of these spans in the cyclotomic quotient. For homogeneous
parameters the rescaling identifies the graded algebras degree by degree.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I k : Type*} [CommRing k] [Fintype I] [DecidableEq I] {A : SymmetrizableDatum I}
  {P P' : Parameters A k} {n : ℕ} {Λ : I → ℕ} {μ : I → kˣ} {κ : ∀ i j : I, i ≠ j → kˣ}
  (hP : P.rescale μ κ = P')

/-- Cyclotomic rescaling preserves each word-degree span. -/
theorem rescaleAlgEquiv_mem_gradedPiece {d : ℤ} {x : CyclotomicQuiverHeckeAlgebra P' n Λ}
    (hx : x ∈ gradedPiece P' n Λ d) : rescaleAlgEquiv hP x ∈ gradedPiece P n Λ d := by
  obtain ⟨a, ha, rfl⟩ := mem_gradedPiece_iff.mp hx
  rw [rescaleAlgEquiv_mkAlgHom]
  exact mkAlgHom_mem_gradedPiece (QuiverHeckeAlgebra.rescaleAlgHom_mem_gradedPiece hP ha)

/-- Cyclotomic rescaling also reflects membership in word-degree spans. -/
@[simp high]
theorem rescaleAlgEquiv_mem_gradedPiece_iff {d : ℤ} {x : CyclotomicQuiverHeckeAlgebra P' n Λ} :
    rescaleAlgEquiv hP x ∈ gradedPiece P n Λ d ↔ x ∈ gradedPiece P' n Λ d := by
  refine ⟨fun hx ↦ ?_, rescaleAlgEquiv_mem_gradedPiece hP⟩
  simpa only [← rescaleAlgEquiv_symm hP, AlgEquiv.symm_apply_apply] using
    rescaleAlgEquiv_mem_gradedPiece (Parameters.rescale_inv_of_rescale_eq hP) hx

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
