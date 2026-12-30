/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.Centralizer
public import TauCeti.RepresentationTheory.Quiver.GradedPair.Standard
public import TauCeti.Analysis.Normed.Operator.PiTranspose
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# Transposition of graded pairs

Transposition keeps the dual of each grade in that same grade and reverses the direction of
the operator. In coordinate spaces the standard bilinear pairing identifies this graded dual
with the original coordinate presentation. This uses ordinary complex transposition, with no
complex conjugation.

`GradedPair.transpose` and `GradedPairEquiv.transpose` transport operators and their graded
intertwiners. Transposing a standard interval pair reverses its direction without changing its
multisegment. Consequently a standard decomposition of a pair gives a standard decomposition
of its transpose with exactly the same interval occurrences. Transposition also identifies the
centralizer of a pair with the centralizer of its transpose
(`GradedPair.centralizerTransposeEquiv`), sending each opposite pair to the transpose of the
corresponding opposite pair. This transport allows generic commuting-type statements for raising
operators to be used for lowering operators.

The underlying transpose is the existing `ContinuousLinearMap.piTranspose`, read through
Mathlib's identification of linear and continuous linear maps in finite dimension.

## References

* A. Zelevinsky, *Multisegment duality, canonical bases and total positivity*, Doc. Math. Extra
  Vol. ICM 1998, III, 409–417, §2.
* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum Math. Pi 10 (2022), e24, §3.1.
-/

public section

open Matrix Module

namespace TauCeti

namespace GradedCoordSpace

/-- Transposition between the coordinate presentations, identifying each coordinate space with
its bilinear dual. It is complex linear, including on the space of operators. -/
noncomputable def transposeEquiv (S T : GradedCoordSpace) :
    (S.Carrier →ₗ[ℂ] T.Carrier) ≃ₗ[ℂ] (T.Carrier →ₗ[ℂ] S.Carrier) where
  toFun (f : S.Carrier →ₗ[ℂ] T.Carrier) :=
    (ContinuousLinearMap.piTranspose (𝕜 := ℂ) (ι := Fin S.n) (κ := Fin T.n)
      (LinearMap.toContinuousLinearMap f)).toLinearMap
  invFun (f : T.Carrier →ₗ[ℂ] S.Carrier) :=
    (ContinuousLinearMap.piTranspose (𝕜 := ℂ) (ι := Fin T.n) (κ := Fin S.n)
      (LinearMap.toContinuousLinearMap f)).toLinearMap
  left_inv f := by simp
  right_inv f := by simp
  map_add' f g := by simp
  map_smul' c f := by simp

@[simp]
theorem transposeEquiv_symm (S T : GradedCoordSpace) :
    (transposeEquiv S T).symm = transposeEquiv T S := (rfl)

/-- The matrix of the transposed map is its ordinary transpose. -/
@[simp]
theorem toMatrix'_transposeEquiv (S T : GradedCoordSpace) (f : S.Carrier →ₗ[ℂ] T.Carrier) :
    LinearMap.toMatrix' (transposeEquiv S T f) = (LinearMap.toMatrix' f)ᵀ := by
  exact ContinuousLinearMap.toMatrix'_piTranspose (𝕜 := ℂ)
    (ι := Fin S.n) (κ := Fin T.n) (LinearMap.toContinuousLinearMap f)

/-- Each coordinate of the transpose pairs the vector with the corresponding column of the
original map. -/
@[simp]
theorem transposeEquiv_apply_apply (S T : GradedCoordSpace)
    (f : S.Carrier →ₗ[ℂ] T.Carrier) (w : T.Carrier) (j : Fin S.n) :
    transposeEquiv S T f w j = ∑ i, f (Pi.single j 1) i * w i := by
  exact ContinuousLinearMap.piTranspose_apply (LinearMap.toContinuousLinearMap f) w j

/-- Transposition reverses composition. -/
@[simp]
theorem transposeEquiv_comp (S T U : GradedCoordSpace) (g : T.Carrier →ₗ[ℂ] U.Carrier)
    (f : S.Carrier →ₗ[ℂ] T.Carrier) :
    transposeEquiv S U (g.comp f) = (transposeEquiv S T f).comp (transposeEquiv T U g) := by
  apply LinearMap.toMatrix'.injective
  simp only [toMatrix'_transposeEquiv, LinearMap.toMatrix'_comp, Matrix.transpose_mul]

@[simp]
theorem transposeEquiv_id (S : GradedCoordSpace) :
    transposeEquiv S S LinearMap.id = LinearMap.id := by
  apply LinearMap.toMatrix'.injective
  simp

/-- Transposing twice returns the original coordinate map. -/
@[simp]
theorem transposeEquiv_transposeEquiv (S T : GradedCoordSpace)
    (f : S.Carrier →ₗ[ℂ] T.Carrier) : transposeEquiv T S (transposeEquiv S T f) = f := by
  simpa only [transposeEquiv_symm] using (transposeEquiv S T).symm_apply_apply f

/-- Ordinary transposition sends a coordinate equivalence to an equivalence in the opposite
direction, with inverse given by transposing its inverse. -/
noncomputable def transposeLinearEquiv (S T : GradedCoordSpace)
    (e : S.Carrier ≃ₗ[ℂ] T.Carrier) : T.Carrier ≃ₗ[ℂ] S.Carrier :=
  LinearEquiv.ofLinearMap (transposeEquiv S T e.toLinearMap)
    (transposeEquiv T S e.symm.toLinearMap)
    (by rw [← transposeEquiv_comp, e.symm_comp, transposeEquiv_id])
    (by rw [← transposeEquiv_comp, e.comp_symm, transposeEquiv_id])

@[simp]
theorem transposeLinearEquiv_toLinearMap (S T : GradedCoordSpace)
    (e : S.Carrier ≃ₗ[ℂ] T.Carrier) :
    (transposeLinearEquiv S T e).toLinearMap = transposeEquiv S T e.toLinearMap := (rfl)

/-- The transposed equivalence acts by the transposed linear map. -/
@[simp]
theorem transposeLinearEquiv_apply (S T : GradedCoordSpace)
    (e : S.Carrier ≃ₗ[ℂ] T.Carrier) (v : T.Carrier) :
    transposeLinearEquiv S T e v = transposeEquiv S T e.toLinearMap v := (rfl)

/-- The inverse of the transposed equivalence acts by the transpose of the inverse. -/
@[simp]
theorem transposeLinearEquiv_symm_apply (S T : GradedCoordSpace)
    (e : S.Carrier ≃ₗ[ℂ] T.Carrier) (v : S.Carrier) :
    (transposeLinearEquiv S T e).symm v = transposeEquiv T S e.symm.toLinearMap v := (rfl)

/-- Transposition preserves and reflects commutation of coordinate endomorphisms. -/
@[simp]
theorem commute_transposeEquiv_iff (S : GradedCoordSpace) (f g : Module.End ℂ S.Carrier) :
    Commute (transposeEquiv S S f) (transposeEquiv S S g) ↔ Commute f g := by
  simp only [Commute, SemiconjBy, Module.End.mul_eq_comp, ← transposeEquiv_comp,
    (transposeEquiv S S).injective.eq_iff, eq_comm]

/-- Homogeneity in coordinate grades is the corresponding zero pattern of the matrix. -/
theorem isHomogeneous_iff_toMatrix' (S T : GradedCoordSpace)
    (f : S.Carrier →ₗ[ℂ] T.Carrier) (q : ℤ) :
    LinearMap.IsHomogeneous f S.grade T.grade q ↔
      ∀ i j, T.degree i ≠ S.degree j + q → LinearMap.toMatrix' f i j = 0 := by
  constructor
  · intro hf i j hij
    exact GradedCoordSpace.mem_grade_iff.mp (hf.map_mem (S.single_mem_grade j 1)) i hij
  · intro hf
    rw [LinearMap.isHomogeneous_def]
    intro a v hv
    apply GradedCoordSpace.mem_grade_iff.mpr
    intro i hi
    rw [← LinearMap.toMatrix'_mulVec f v]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : S.degree j = a
    · rw [hf i j (by omega), zero_mul]
    · rw [GradedCoordSpace.mem_grade_iff.mp hv j hj, mul_zero]

/-- Transposition negates the homogeneous degree, keeping the grade labels fixed. -/
@[simp]
theorem isHomogeneous_transposeEquiv_iff (S T : GradedCoordSpace)
    (f : S.Carrier →ₗ[ℂ] T.Carrier) (q : ℤ) :
    LinearMap.IsHomogeneous (transposeEquiv S T f) T.grade S.grade q ↔
      LinearMap.IsHomogeneous f S.grade T.grade (-q) := by
  simp only [isHomogeneous_iff_toMatrix', toMatrix'_transposeEquiv, Matrix.transpose_apply]
  constructor <;> intro h i j hij <;> exact h j i (by omega)

end GradedCoordSpace

namespace GradedPair

variable {S T : GradedCoordSpace} {d : StepDirection}

/-- The transposed pair has the dual operator, with each dual grade in its original degree. -/
noncomputable def transpose (P : GradedPair S d) : GradedPair S d.reverse where
  operator := GradedCoordSpace.transposeEquiv S S P.operator
  isHomogeneous := by
    simpa using P.isHomogeneous

@[simp]
theorem operator_transpose (P : GradedPair S d) :
    P.transpose.operator = GradedCoordSpace.transposeEquiv S S P.operator := (rfl)

/-- Double transposition recovers the original operator. -/
theorem operator_transpose_transpose (P : GradedPair S d) :
    P.transpose.transpose.operator = P.operator := by
  simp only [operator_transpose, GradedCoordSpace.transposeEquiv_transposeEquiv]

@[simp]
theorem transpose_zero : (0 : GradedPair S d).transpose = 0 := by
  apply GradedPair.ext
  exact map_zero (GradedCoordSpace.transposeEquiv S S)

end GradedPair

namespace GradedPairEquiv

open GradedCoordSpace

variable {S T : GradedCoordSpace} {d : StepDirection}
  {P : GradedPair S d} {Q : GradedPair T d}

/-- The transpose of a graded intertwiner is a graded intertwiner in the opposite direction. -/
noncomputable def transpose (e : GradedPairEquiv P Q) :
    GradedPairEquiv Q.transpose P.transpose where
  toLinearEquiv := transposeLinearEquiv S T e.toLinearEquiv
  mem_grade_iff' a v := by
    let := S.isInternal_grade.chooseDecomposition
    let := T.isInternal_grade.chooseDecomposition
    have hf : LinearMap.IsHomogeneous
        (transposeLinearEquiv S T e.toLinearEquiv).toLinearMap T.grade S.grade 0 := by
      simpa using e.isHomogeneous_toLinearMap
    exact (hf.linearEquiv_mem_piece_iff a v).symm
  map_operator' v := by
    have h : e.toLinearEquiv.toLinearMap.comp P.operator =
        Q.operator.comp e.toLinearEquiv.toLinearMap := LinearMap.ext e.map_operator
    have ht := congrArg (transposeEquiv S T) h
    simp only [transposeEquiv_comp] at ht
    exact (LinearMap.congr_fun ht v).symm

@[simp]
theorem transpose_apply (e : GradedPairEquiv P Q) (v : T.Carrier) :
    e.transpose v = transposeEquiv S T e.toLinearEquiv.toLinearMap v := (rfl)

/-- Recover an equivalence from the double transposes. The carriers and grades do not depend
on the direction, and double transposition recovers the original operators. -/
private noncomputable def ofTransposeTranspose
    (e : GradedPairEquiv P.transpose.transpose Q.transpose.transpose) : GradedPairEquiv P Q where
  toLinearEquiv := e.toLinearEquiv
  mem_grade_iff' := e.mem_grade_iff'
  map_operator' v := by
    simpa only [GradedPair.operator_transpose_transpose] using e.map_operator' v

end GradedPairEquiv

namespace GradedPair

variable {S T : GradedCoordSpace} {d : StepDirection}
  {P : GradedPair S d} {Q : GradedPair T d}

/-- Graded isomorphisms transpose contravariantly. -/
theorem Isomorphic.transpose (h : P.Isomorphic Q) : P.transpose.Isomorphic Q.transpose := by
  obtain ⟨e⟩ := h.nonempty
  exact e.transpose.symm.isomorphic

/-- Transposition preserves and reflects graded isomorphism. -/
@[simp]
theorem isomorphic_transpose_iff : P.transpose.Isomorphic Q.transpose ↔ P.Isomorphic Q := by
  constructor
  · intro h
    obtain ⟨e⟩ := h.transpose.nonempty
    exact e.ofTransposeTranspose.isomorphic
  · exact Isomorphic.transpose

end GradedPair

/-! ### Transposition of centralizers -/

namespace GradedPair

open GradedCoordSpace

variable {S : GradedCoordSpace} {d : StepDirection}

/-- An endomorphism commutes with a pair in its opposite degree exactly when its transpose
commutes with the transposed pair in the opposite degree. -/
theorem transposeEquiv_mem_centralizer_transpose_iff {P : GradedPair S d}
    {L : Module.End ℂ S.Carrier} :
    transposeEquiv S S L ∈ P.transpose.centralizer ↔ L ∈ P.centralizer := by
  simp only [mem_centralizer_iff, operator_transpose, isHomogeneous_transposeEquiv_iff,
    commute_transposeEquiv_iff, StepDirection.step_reverse, neg_neg]

/-- Transposition, as a linear equivalence from the centralizer of a pair to the centralizer of
the transposed pair. -/
noncomputable def centralizerTransposeEquiv (P : GradedPair S d) :
    P.centralizer ≃ₗ[ℂ] P.transpose.centralizer :=
  (transposeEquiv S S).ofSubmodules P.centralizer P.transpose.centralizer <|
    Submodule.ext fun L ↦ by
      rw [Submodule.mem_map_equiv, transposeEquiv_symm,
        ← transposeEquiv_mem_centralizer_transpose_iff, transposeEquiv_transposeEquiv]

@[simp]
theorem coe_centralizerTransposeEquiv_apply (P : GradedPair S d) (L : P.centralizer) :
    (P.centralizerTransposeEquiv L : Module.End ℂ S.Carrier) = transposeEquiv S S L :=
  LinearEquiv.ofSubmodules_apply _ _ L

@[simp]
theorem coe_centralizerTransposeEquiv_symm_apply (P : GradedPair S d)
    (L : P.transpose.centralizer) :
    (P.centralizerTransposeEquiv.symm L : Module.End ℂ S.Carrier) = transposeEquiv S S L :=
  LinearEquiv.ofSubmodules_symm_apply _ _ L

/-- The opposite pair of a transposed operator is the transpose of the opposite pair. -/
@[simp]
theorem oppositePair_centralizerTransposeEquiv (P : GradedPair S d) (L : P.centralizer) :
    P.transpose.oppositePair (P.centralizerTransposeEquiv L) = (P.oppositePair L).transpose :=
  GradedPair.ext (by simp)

end GradedPair

namespace Multisegment

/-- Transposing a standard interval operator reverses its direction and retains all interval
occurrences, including repeated intervals. -/
@[simp]
theorem transpose_standardPair (m : Multisegment) (d : StepDirection) :
    (standardPair m d).transpose = standardPair m d.reverse := by
  classical
  apply GradedPair.ext
  apply LinearMap.toMatrix'.injective
  ext i j
  obtain ⟨x, rfl⟩ := (standardIndexEquiv m).surjective i
  obtain ⟨y, rfl⟩ := (standardIndexEquiv m).surjective j
  simp only [GradedPair.operator_transpose, GradedCoordSpace.toMatrix'_transposeEquiv,
    Matrix.transpose_apply, toMatrix'_standardPair_operator, StepDirection.step_reverse]
  refine if_congr ?_ rfl rfl
  constructor <;> rintro ⟨h, ha⟩ <;> exact ⟨h.symm, by omega⟩

end Multisegment

end TauCeti
