/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.Standard
public import TauCeti.Analysis.Normed.Operator.PiTranspose
public import Mathlib.Analysis.Complex.Basic

/-!
# Transposition of graded pairs

Transposition keeps the dual of each grade in that same grade and reverses the direction of
the operator. In coordinate spaces the standard bilinear pairing identifies this graded dual
with the original coordinate presentation. This uses ordinary complex transposition, with no
complex conjugation.

`GradedPair.transpose` and `GradedPairEquiv.transpose` transport operators and their graded
intertwiners. Transposing a standard interval pair reverses its direction without changing its
multisegment. Consequently a standard decomposition of a pair gives a standard decomposition
of its transpose with exactly the same interval occurrences. This transport allows generic
commuting-type statements for raising operators to be used for lowering operators.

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
    LinearMap.IsHomogeneous (transposeEquiv S T f) T.grade S.grade (-q) ↔
      LinearMap.IsHomogeneous f S.grade T.grade q := by
  simp only [isHomogeneous_iff_toMatrix', toMatrix'_transposeEquiv, Matrix.transpose_apply]
  constructor <;> intro h i j hij <;> exact h j i (by omega)

end GradedCoordSpace

namespace GradedPair

variable {S T : GradedCoordSpace} {d : StepDirection}

/-- The transposed pair has the dual operator, with each dual grade in its original degree. -/
noncomputable def transpose (P : GradedPair S d) : GradedPair S d.reverse where
  operator := GradedCoordSpace.transposeEquiv S S P.operator
  isHomogeneous := by
    rw [StepDirection.step_reverse, GradedCoordSpace.isHomogeneous_transposeEquiv_iff]
    exact P.isHomogeneous

@[simp]
theorem operator_transpose (P : GradedPair S d) :
    P.transpose.operator = GradedCoordSpace.transposeEquiv S S P.operator := (rfl)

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
  toLinearEquiv := LinearEquiv.ofLinearMap
    (transposeEquiv S T e.toLinearEquiv.toLinearMap)
    (transposeEquiv T S e.symm.toLinearEquiv.toLinearMap)
    (by
      rw [← transposeEquiv_comp]
      have h : e.symm.toLinearEquiv.toLinearMap.comp e.toLinearEquiv.toLinearMap =
          LinearMap.id := by ext v; simp
      rw [h, transposeEquiv_id])
    (by
      rw [← transposeEquiv_comp]
      have h : e.toLinearEquiv.toLinearMap.comp e.symm.toLinearEquiv.toLinearMap =
          LinearMap.id := by ext v; simp
      rw [h, transposeEquiv_id])
  mem_grade_iff' a v := by
    have hf : LinearMap.IsHomogeneous e.toLinearEquiv.toLinearMap S.grade T.grade 0 := by
      rw [LinearMap.isHomogeneous_def]
      intro a v hv
      simpa only [add_zero, LinearEquiv.coe_coe] using (e.mem_grade_iff' a v).mp hv
    have hg : LinearMap.IsHomogeneous e.symm.toLinearEquiv.toLinearMap T.grade S.grade 0 := by
      rw [LinearMap.isHomogeneous_def]
      intro a v hv
      simpa only [add_zero, LinearEquiv.coe_coe] using (e.symm.mem_grade_iff' a v).mp hv
    have hf' := (isHomogeneous_transposeEquiv_iff S T _ 0).mpr hf
    have hg' := (isHomogeneous_transposeEquiv_iff T S _ 0).mpr hg
    constructor
    · intro hv
      simpa using hf'.map_mem hv
    · intro hv
      have h := hg'.map_mem hv
      simpa only [LinearEquiv.coe_ofLinearMap, neg_zero, add_zero, ← LinearMap.comp_apply,
        ← transposeEquiv_comp, GradedPairEquiv.toLinearEquiv_symm,
        LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, transposeEquiv_id, LinearMap.id_apply] using h
  map_operator' v := by
    have h : e.toLinearEquiv.toLinearMap.comp P.operator =
        Q.operator.comp e.toLinearEquiv.toLinearMap := LinearMap.ext e.map_operator
    have ht := congrArg (transposeEquiv S T) h
    simp only [transposeEquiv_comp] at ht
    exact (LinearMap.congr_fun ht v).symm

@[simp]
theorem transpose_apply (e : GradedPairEquiv P Q) (v : T.Carrier) :
    e.transpose v = transposeEquiv S T e.toLinearEquiv.toLinearMap v := (rfl)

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
    exact (⟨e.toLinearEquiv, e.mem_grade_iff', fun v ↦ by
      simpa only [operator_transpose, GradedCoordSpace.transposeEquiv_transposeEquiv] using
        e.map_operator' v⟩ :
        GradedPairEquiv P Q).isomorphic
  · exact Isomorphic.transpose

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
  rw [GradedPair.operator_transpose, GradedCoordSpace.toMatrix'_transposeEquiv,
    Matrix.transpose_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply,
    ← standardBasis_apply, ← standardBasis_apply, standardPair_operator_standardBasis,
    standardPair_operator_standardBasis]
  have coeff (i : Fin m.card) (a : ℤ) (z : StandardIndex m) :
      standardVector m i a (standardIndexEquiv m z) =
        if i = z.1 ∧ a = (z.2 : ℤ) then 1 else 0 := by
    rw [← standardBasis_repr_apply m (standardVector m i a) z]
    by_cases ha : a ∈ occurrenceInterval m i
    · rw [standardVector_of_mem ha, Basis.repr_self, Finsupp.single_apply]
      simp only [Sigma.subtype_ext_iff, StandardIndex.fst_mk, StandardIndex.coe_snd_mk]
    · rw [standardVector_of_notMem ha]
      have hn : ¬(i = z.1 ∧ a = (z.2 : ℤ)) := by
        rintro ⟨rfl, rfl⟩
        exact ha z.mem_occurrenceInterval
      simp [hn]
  rw [coeff, coeff, StepDirection.step_reverse]
  congr 1
  apply propext
  constructor <;> rintro ⟨h, ha⟩ <;> exact ⟨h.symm, by omega⟩

end Multisegment

end TauCeti
