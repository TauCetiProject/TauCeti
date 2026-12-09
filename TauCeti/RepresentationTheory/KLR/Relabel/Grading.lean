/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Relabel.Basic
public import TauCeti.RepresentationTheory.KLR.Grading
public import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Graded colour relabelling of quiver Hecke algebras

A bijection of colours preserving the Cartan matrix, symmetrizer and relation polynomials
identifies the coloured word spans in every degree. This holds without homogeneity of the
parameters. For homogeneous parameters, the relabelling and its inverse are graded algebra
maps and commute with homogeneous projections. Thus colour symmetries preserve the degrees
used in graded representations and their shifts.

The degreewise linear equivalence is the restriction of the existing algebra equivalence:
sequence idempotents are relabelled and dots and crossings are fixed. Preserving the
symmetrizer is essential, since the degree of a coloured dot is twice its symmetrizer.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.1, for the degrees of coloured generators.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I J k : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [CommRing k]
  {A : SymmetrizableDatum I} {A' : SymmetrizableDatum J}
  {P : Parameters A k} {P' : Parameters A' k} {n : ℕ} {σ : I ≃ J}
  (hA : ∀ i j, A'.cartan (σ i) (σ j) = A.cartan i j)
  (hd : ∀ i, A'.symmetrizer (σ i) = A.symmetrizer i)
  (hQ : ∀ i j, P'.Q (σ i) (σ j) = P.Q i j)

include hA hd

/-- Relabelling preserves the coloured word spans of each degree, even for parameters that
are not homogeneous. -/
theorem relabelEquiv_mem_gradedPiece {d : ℤ} {x : QuiverHeckeAlgebra P n}
    (hx : x ∈ gradedPiece P n d) : relabelEquiv σ hQ x ∈ gradedPiece P' n d := by
  rw [gradedPiece_def] at hx
  apply TauCeti.GradedAlgebra.map_mem_of_mem_wordSpan (relabelEquiv σ hQ)
    (AddMonoidHom.id ℤ) (fun s => ?_) hx
  obtain ⟨g, i⟩ := s
  cases g with
  | idempotent j =>
    simpa only [coloredGenerator_idempotent, map_mul, relabelEquiv_e,
      generatorDegree_idempotent, AddMonoidHom.id_apply, zero_add]
      using SetLike.mul_mem_graded (e_mem_gradedPiece P' (σ ∘ j))
      (e_mem_gradedPiece P' (σ ∘ i))
  | dot r => simpa [hd] using y_mul_e_mem_gradedPiece P' r (σ ∘ i)
  | crossing r =>
    simpa [SymmetrizableDatum.crossingDegree_eq_neg_symmetrizer_mul_cartan, hd, hA]
      using psi_mul_e_mem_gradedPiece P' r (σ ∘ i)

/-- A colour relabelling preserves and reflects membership in each homogeneous piece. -/
@[simp]
theorem relabelEquiv_mem_gradedPiece_iff {d : ℤ} {x : QuiverHeckeAlgebra P n} :
    relabelEquiv σ hQ x ∈ gradedPiece P' n d ↔ x ∈ gradedPiece P n d := by
  refine ⟨fun hx => ?_, relabelEquiv_mem_gradedPiece hA hd hQ⟩
  have h := relabelEquiv_mem_gradedPiece
    (fun i j => by simpa using (hA (σ.symm i) (σ.symm j)).symm)
    (fun i => by simpa using (hd (σ.symm i)).symm)
    (Parameters.Q_symm_apply hQ) hx
  simpa only [← relabelEquiv_symm hQ, AlgEquiv.symm_apply_apply] using h

/-- Relabelling carries each degree piece onto the corresponding piece. -/
@[simp]
theorem map_gradedPiece_relabelEquiv (d : ℤ) :
    (gradedPiece P n d).map (relabelEquiv σ hQ).toLinearMap = gradedPiece P' n d := by
  ext x
  rw [Submodule.mem_map_equiv]
  simpa only [← AlgEquiv.toLinearEquiv_symm, AlgEquiv.toLinearEquiv_apply,
    AlgEquiv.apply_symm_apply] using
    (relabelEquiv_mem_gradedPiece_iff hA hd hQ (x := (relabelEquiv σ hQ).symm x)).symm

/-- The linear equivalence on each degree induced by a colour relabelling. -/
def relabelPieceEquiv (d : ℤ) : gradedPiece P n d ≃ₗ[k] gradedPiece P' n d :=
  (relabelEquiv σ hQ).toLinearEquiv.ofSubmodules _ _ (map_gradedPiece_relabelEquiv hA hd hQ d)

/-- On a degree piece, relabelling is the original algebra equivalence. -/
@[simp]
theorem coe_relabelPieceEquiv_apply (d : ℤ) (x : gradedPiece P n d) :
    (relabelPieceEquiv hA hd hQ d x : QuiverHeckeAlgebra P' n) = relabelEquiv σ hQ x :=
  LinearEquiv.ofSubmodules_apply ..

/-- The inverse degreewise equivalence is inverse colour relabelling. -/
@[simp]
theorem coe_relabelPieceEquiv_symm_apply (d : ℤ) (x : gradedPiece P' n d) :
    ((relabelPieceEquiv hA hd hQ d).symm x : QuiverHeckeAlgebra P n) =
      (relabelEquiv σ hQ).symm x :=
  LinearEquiv.ofSubmodules_symm_apply ..

variable [Fact P.IsHomogeneous] [Fact P'.IsHomogeneous]

/-- The colour relabelling as a graded algebra map. Its inverse is the graded relabelling
along the inverse bijection. -/
def relabelGradedAlgHom : gradedPiece P n →ₐᵍ[k] gradedPiece P' n where
  toAlgHom := (relabelEquiv σ hQ).toAlgHom
  map_mem := fun hx => relabelEquiv_mem_gradedPiece hA hd hQ hx

/-- Forgetting the grading recovers the colour relabelling equivalence. -/
@[simp]
theorem relabelGradedAlgHom_toAlgHom :
    (relabelGradedAlgHom hA hd hQ (n := n)).toAlgHom = (relabelEquiv σ hQ).toAlgHom := (rfl)

/-- The graded relabelling acts by the original algebra equivalence. -/
@[simp]
theorem coe_relabelGradedAlgHom :
    ⇑(relabelGradedAlgHom hA hd hQ (n := n)) = relabelEquiv σ hQ := (rfl)

/-- Inverse colour relabelling is inverse as a graded map. The reverse composition is the
same identity applied to the inverse bijection. -/
@[simp]
theorem relabelGradedAlgHom_symm_comp :
    (relabelGradedAlgHom
      (fun i j => by simpa using (hA (σ.symm i) (σ.symm j)).symm)
      (fun i => by simpa using (hd (σ.symm i)).symm)
      (Parameters.Q_symm_apply hQ)).comp (relabelGradedAlgHom hA hd hQ (n := n)) =
        GradedAlgHom.id k (gradedPiece P n) := by
  apply GradedAlgHom.coe_toAlgHom_injective
  rw [GradedAlgHom.comp_toAlgHom]
  apply AlgHom.ext
  intro x
  simp only [AlgHom.comp_apply, relabelGradedAlgHom_toAlgHom, AlgEquiv.toAlgHom_apply,
    ← relabelEquiv_symm hQ, AlgEquiv.symm_apply_apply, GradedAlgHom.id_toAlgHom, AlgHom.id_apply]

/-- Colour relabelling commutes with homogeneous projections. -/
theorem relabelEquiv_decompose (d : ℤ) (x : QuiverHeckeAlgebra P n) :
    relabelEquiv σ hQ (DirectSum.decompose (gradedPiece P n) x d : QuiverHeckeAlgebra P n) =
      (DirectSum.decompose (gradedPiece P' n) (relabelEquiv σ hQ x) d :
        QuiverHeckeAlgebra P' n) :=
  DirectSum.map_decompose_shift (gradedPiece P n) (gradedPiece P' n)
    (relabelEquiv σ hQ).toAlgHom.toAddMonoidHom id Function.injective_id
    (fun _ _ hx => relabelEquiv_mem_gradedPiece hA hd hQ hx) d x

end TauCeti.KLR.QuiverHeckeAlgebra
