/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Corner.BaseChange
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Grading
public import TauCeti.Algebra.Module.GradedModule.Internal
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.RingTheory.Idempotents.Corner.Grading
import TauCeti.RepresentationTheory.KLR.Cyclotomic.BaseChange.Grading
import TauCeti.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Word degrees in cyclotomic sequence corners

Compression by the two sequence idempotents preserves word-degree spans for arbitrary
parameters. When the ambient spans form a direct sum, they induce a corner grading,
adapting the affine construction in `KLR.Corner.Dimension`. The comparison under scalar
extension adapts the compression argument of `KLR.Cyclotomic.Content.BaseChange.Grading`
to two possibly distinct idempotents.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra (e)

variable {I k k' : Type*} [Fintype I] [DecidableEq I] [CommRing k] [CommRing k']
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) {n : ℕ} (i j : Fin n → I)

/-- The span of degree-`d` words restricted to the corner from `i` to `j`. -/
def sequenceCornerGradedPiece (d : ℤ) :
    Submodule k (cornerSubmodule k (mkAlgHom (Λ := Λ) (e (P := P) j)) (mkAlgHom (e i))) :=
  (gradedPiece P n Λ d).comap (cornerSubmodule k _ _).subtype

/-- A corner degree is the pullback of the ambient degree along the corner inclusion. -/
theorem sequenceCornerGradedPiece_def (d : ℤ) :
    sequenceCornerGradedPiece P Λ i j d =
      (gradedPiece P n Λ d).comap (cornerSubmodule k _ _).subtype :=
  (rfl)

/-- Membership in a corner word-degree span is measured in the ambient quotient. -/
@[simp]
theorem mem_sequenceCornerGradedPiece_iff {d : ℤ}
    {x : cornerSubmodule k (mkAlgHom (Λ := Λ) (e (P := P) j)) (mkAlgHom (e i))} :
    x ∈ sequenceCornerGradedPiece P Λ i j d ↔
      (x : CyclotomicQuiverHeckeAlgebra P n Λ) ∈ gradedPiece P n Λ d :=
  Iff.rfl

section Grading

variable [DirectSum.Decomposition (gradedPiece P n Λ)]

/-- The grading inherited by the cyclotomic corner from source sequence `i` to target `j`. -/
def sequenceCornerGrading :
    InternalGrading k (cornerSubmodule k (mkAlgHom (Λ := Λ) (e (P := P) j)) (mkAlgHom (e i))) ℤ :=
  (InternalGrading.ofDecomposition (gradedPiece P n Λ)).submodule _
    ((InternalGrading.isHomogeneous_ofDecomposition_piece_iff _ _).2
      (isHomogeneous_cornerSubmodule (mkAlgHom_e_mem_gradedPiece j)
        (mkAlgHom_e_mem_gradedPiece i)))

/-- The pieces of the induced grading are the restricted word-degree spans. -/
@[simp]
theorem sequenceCornerGrading_piece (d : ℤ) :
    (sequenceCornerGrading P Λ i j).piece d = sequenceCornerGradedPiece P Λ i j d := by
  ext x
  rw [sequenceCornerGrading, InternalGrading.mem_submodule_piece,
    InternalGrading.ofDecomposition_piece, mem_sequenceCornerGradedPiece_iff]

/-- The restricted word-degree spans form an internal direct sum of the corner. -/
theorem isInternal_sequenceCornerGradedPiece :
    DirectSum.IsInternal (sequenceCornerGradedPiece P Λ i j) := by
  rw [← funext (sequenceCornerGrading_piece P Λ i j)]
  exact (sequenceCornerGrading P Λ i j).isInternal

end Grading

private abbrev cornerProj :=
  isProj_mulLeftRight_cornerSubmodule k (isIdempotentElem_mkAlgHom_e P n Λ j)
    (isIdempotentElem_mkAlgHom_e P n Λ i)

section BaseChange

variable [Algebra k k'] {P} {P' : Parameters A k'}
  {Λ} (hP : P.map (algebraMap k k') = P')

/-- Scalar extension carries each corner word-degree span onto its counterpart. -/
theorem map_baseChange_sequenceCornerGradedPiece (d : ℤ) :
    ((sequenceCornerGradedPiece P Λ i j d).baseChange k').map
      (baseChangeSequenceCornerEquiv hP j i).toLinearMap =
        sequenceCornerGradedPiece P' Λ i j d := by
  have hcomp : (baseChangeSequenceCornerEquiv (Λ := Λ) hP j i).toLinearMap.comp
      ((cornerProj P Λ i j).codRestrict.baseChange k') =
      (cornerProj P' Λ i j).codRestrict.comp (baseChangeAlgEquiv hP).toLinearMap := by
    apply LinearMap.ext_one_tmul
    intro x
    apply Subtype.ext
    simp [LinearMap.mulLeftRight_apply]
  rw [sequenceCornerGradedPiece_def, sequenceCornerGradedPiece_def,
    ← map_codRestrict_mulLeftRight_piece (isIdempotentElem_mkAlgHom_e P n Λ j)
    (isIdempotentElem_mkAlgHom_e P n Λ i) (mkAlgHom_e_mem_gradedPiece j)
    (mkAlgHom_e_mem_gradedPiece i), Submodule.baseChange_map, ← Submodule.map_comp, hcomp,
    Submodule.map_comp, map_baseChange_gradedPiece]
  exact map_codRestrict_mulLeftRight_piece (isIdempotentElem_mkAlgHom_e P' n Λ j)
    (isIdempotentElem_mkAlgHom_e P' n Λ i) (mkAlgHom_e_mem_gradedPiece j)
    (mkAlgHom_e_mem_gradedPiece i) d

variable [DirectSum.Decomposition (gradedPiece P n Λ)]

/-- Extension of scalars commutes with taking a degree of a cyclotomic sequence corner. -/
def sequenceCornerGradedPieceBaseChangeEquiv (d : ℤ) :
    k' ⊗[k] sequenceCornerGradedPiece P Λ i j d ≃ₗ[k']
      sequenceCornerGradedPiece P' Λ i j d :=
  (isInternal_sequenceCornerGradedPiece P Λ i j).summandBaseChangeEquiv
    (baseChangeSequenceCornerEquiv hP j i) (map_baseChange_sequenceCornerGradedPiece i j hP d)

/-- On pure tensors the degreewise comparison agrees with the full corner comparison. -/
@[simp]
theorem coe_sequenceCornerGradedPieceBaseChangeEquiv_tmul (d : ℤ) (a : k')
    (x : sequenceCornerGradedPiece P Λ i j d) :
    (sequenceCornerGradedPieceBaseChangeEquiv i j hP d (a ⊗ₜ[k] x) :
      cornerSubmodule k' (mkAlgHom (Λ := Λ) (e (P := P') j)) (mkAlgHom (e i))) =
        baseChangeSequenceCornerEquiv hP j i (a ⊗ₜ[k] (x : _)) := by
  rw [sequenceCornerGradedPieceBaseChangeEquiv,
    DirectSum.IsInternal.coe_summandBaseChangeEquiv_tmul]

end BaseChange

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
