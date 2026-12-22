/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Rescale.Basic
public import TauCeti.RepresentationTheory.KLR.Grading

/-!
# Graded rescaling of quiver Hecke algebras

Rescaling dots and crossings by units gives a degree-preserving isomorphism between the
quiver Hecke algebras of the two parameter families. Each coloured generator is multiplied by
a scalar, so its degree is unchanged. In fact the isomorphism identifies the coloured word
spans degree by degree even without homogeneous parameters.

For homogeneous parameters, `rescaleGradedAlgHom` bundles the rescaling as a graded algebra
map. Its inverse is the graded rescaling by inverse units. The equivalence
`rescaleGradedPieceEquiv` identifies the homogeneous pieces as coefficient-ring modules;
in particular rescaling preserves their ranks and graded dimensions.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
* J. Brundan, *On the definition of Kac–Moody 2-category*, §§1–2.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P P' : Parameters A k} {n : ℕ}
  {μ : I → kˣ} {κ : ∀ i j : I, i ≠ j → kˣ} (hP : P.rescale μ κ = P')

/-- Rescaling preserves each coloured word span, without requiring homogeneous parameters. -/
theorem rescaleAlgHom_mem_gradedPiece {d : ℤ} {a : QuiverHeckeAlgebra P' n}
    (ha : a ∈ gradedPiece P' n d) : rescaleAlgHom μ κ hP a ∈ gradedPiece P n d := by
  rw [gradedPiece_def] at ha
  refine TauCeti.GradedAlgebra.map_mem_of_mem_wordSpan (rescaleAlgHom μ κ hP)
    (AddMonoidHom.id ℤ) (ℬ := gradedPiece P n) ?_ ha
  rintro ⟨g, i⟩
  cases g with
  | idempotent j =>
    by_cases hji : j = i <;> simp [hji, e_mem_gradedPiece]
  | dot r =>
    simpa using (gradedPiece P n (2 * A.symmetrizer (i r))).smul_mem
      (μ (i r) : k) (y_mul_e_mem_gradedPiece P r i)
  | crossing r =>
    simpa using (gradedPiece P n _).smul_mem
      (crossingScale μ κ (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩) : k)
      (psi_mul_e_mem_gradedPiece P r i)

/-- Rescaling identifies the coloured word spans in both directions. -/
@[simp]
theorem rescaleAlgHom_mem_gradedPiece_iff {d : ℤ} {a : QuiverHeckeAlgebra P' n} :
    rescaleAlgHom μ κ hP a ∈ gradedPiece P n d ↔ a ∈ gradedPiece P' n d := by
  refine ⟨fun ha => ?_, rescaleAlgHom_mem_gradedPiece hP⟩
  simpa using rescaleAlgHom_mem_gradedPiece (Parameters.rescale_inv_of_rescale_eq hP) ha

/-- The rescaling isomorphism maps each coloured word span onto the span of the same degree. -/
theorem map_gradedPiece_rescaleAlgEquiv (d : ℤ) :
    (gradedPiece P' n d).map (rescaleAlgEquiv hP).toLinearMap = gradedPiece P n d := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa using rescaleAlgHom_mem_gradedPiece hP hb
  · intro ha
    refine ⟨(rescaleAlgEquiv hP).symm a, ?_, (rescaleAlgEquiv hP).apply_symm_apply a⟩
    simpa using rescaleAlgHom_mem_gradedPiece (Parameters.rescale_inv_of_rescale_eq hP) ha

/-- Rescaling restricts to a linear equivalence between the pieces of every degree. This
applies to coloured word spans for arbitrary parameters and to homogeneous pieces when the
parameters are homogeneous. -/
def rescaleGradedPieceEquiv (d : ℤ) : gradedPiece P' n d ≃ₗ[k] gradedPiece P n d :=
  (rescaleAlgEquiv hP).toLinearEquiv.ofSubmodules _ _ (map_gradedPiece_rescaleAlgEquiv hP d)

/-- The equivalence on pieces acts by the original rescaling. -/
@[simp]
theorem coe_rescaleGradedPieceEquiv (d : ℤ) (a : gradedPiece P' n d) :
    (rescaleGradedPieceEquiv hP d a : QuiverHeckeAlgebra P n) = rescaleAlgEquiv hP a :=
  LinearEquiv.ofSubmodules_apply ..

/-- The inverse equivalence on pieces acts by inverse rescaling. -/
@[simp]
theorem coe_rescaleGradedPieceEquiv_symm (d : ℤ) (a : gradedPiece P n d) :
    ((rescaleGradedPieceEquiv hP d).symm a : QuiverHeckeAlgebra P' n) =
      (rescaleAlgEquiv hP).symm a :=
  LinearEquiv.ofSubmodules_symm_apply ..

section Homogeneous

variable [Fact P.IsHomogeneous] [Fact P'.IsHomogeneous]

/-- Rescaling of homogeneous parameters as a graded algebra map. The inverse is rescaling by
the inverse dot and crossing scales. -/
def rescaleGradedAlgHom : gradedPiece P' n →ₐᵍ[k] gradedPiece P n where
  toAlgHom := rescaleAlgHom μ κ hP
  map_mem := rescaleAlgHom_mem_gradedPiece hP

/-- Forgetting the grading recovers the rescaling homomorphism. -/
@[simp]
theorem rescaleGradedAlgHom_toAlgHom :
    (rescaleGradedAlgHom (n := n) hP).toAlgHom = rescaleAlgHom μ κ hP := (rfl)

/-- The graded rescaling has the same action on elements as the algebra isomorphism. -/
@[simp]
theorem rescaleGradedAlgHom_apply (a : QuiverHeckeAlgebra P' n) :
    rescaleGradedAlgHom hP a = rescaleAlgEquiv hP a :=
  (rescaleAlgEquiv_apply hP a).symm

/-- Graded rescaling followed by its inverse is the identity graded map. -/
@[simp]
theorem rescaleGradedAlgHom_comp_inv :
    (rescaleGradedAlgHom (n := n) hP).comp
      (rescaleGradedAlgHom (Parameters.rescale_inv_of_rescale_eq hP)) =
        GradedAlgHom.id k (gradedPiece P n) := by
  apply GradedAlgHom.coe_toAlgHom_injective
  apply AlgHom.ext
  intro a
  exact rescaleAlgHom_rescaleAlgHom_inv hP a

end Homogeneous

end TauCeti.KLR.QuiverHeckeAlgebra
