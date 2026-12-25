/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.SingleColour.Matrix
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Grading
public import TauCeti.Algebra.Homology.EulerCharacteristic.GradedDimension
import TauCeti.RepresentationTheory.KLR.SingleColour.Grading
import TauCeti.Algebra.Module.GradedModule.Basis
import TauCeti.Algebra.NilHecke.Matrix.Grading
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Grassmannian.Grading

/-!
# Graded ranks of single-colour cyclotomic quiver Hecke algebras

For the content `nα_c`, a Grassmannian matrix unit decorated by a Schur class has degree
`2 d_c (|μ| + |a| - |b|)`, where `a` and `b` are its row and column Artin exponents,
`μ` is its Young diagram, and `d_c` is the colour's symmetrizer. The vectors of each degree
form a basis of that piece when the parameters are homogeneous. This gives the rank of
every degree piece over any nonzero commutative coefficient ring, including the vanishing
case above the cyclotomic level.

## References

* A. D. Lauda, *An introduction to diagrammatic algebra and categorified quantum sl₂*,
  §5.4, for the cyclotomic nilHecke Grassmannian model.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for the cyclotomic quotient.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra _root_.MvPolynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ) (Λ : I → ℕ) (c : I)

/-- The degree of a Schur-decorated matrix unit in the single-colour cyclotomic block. -/
def contentGrassmannianBasisDegree
    (x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (Λ c - n))) : ℤ :=
  A.symmetrizer c * (x.2.2.val.card • (2 : ℤ) +
    (∑ r : Fin n, (x.1 r : ℕ) • (2 : ℤ)) - ∑ r : Fin n, (x.2.1 r : ℕ) • (2 : ℤ))

omit [Fintype I] [DecidableEq I] in
/-- The degree adds the Schur degree to the row degree and subtracts the column degree,
all multiplied by the colour's symmetrizer. -/
theorem contentGrassmannianBasisDegree_def
    (x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (Λ c - n))) :
    contentGrassmannianBasisDegree (A := A) n Λ c x =
      A.symmetrizer c * (x.2.2.val.card • (2 : ℤ) +
        (∑ r : Fin n, (x.1 r : ℕ) • (2 : ℤ)) -
          ∑ r : Fin n, (x.2.1 r : ℕ) • (2 : ℤ)) := (rfl)

private theorem contentGrassmannianBasis_eq_mk_matrixSingle (h : n ≤ Λ c)
    (a b : ArtinExponent n) (μ : Set.Iic (YoungDiagram.rect n (Λ c - n))) :
    contentGrassmannianBasis P n Λ c h (a, b, μ) =
      (contentNilHeckeEquiv P n Λ c).symm (CyclotomicNilHeckeAlgebra.mkAlgHom
        ((NilHeckeAlgebra.matrixAlgEquiv k n).symm
          (Matrix.single a b (symmetricDiagramSchurPoly n k μ)))) := by
  apply (contentGrassmannianMatrixEquiv P n Λ c h).injective
  rw [contentGrassmannianMatrixEquiv_contentGrassmannianBasis]
  rw [contentGrassmannianMatrixEquiv_apply, ← contentNilHeckeEquiv_apply,
    AlgEquiv.apply_symm_apply]
  ext i j
  rw [CyclotomicNilHeckeAlgebra.grassmannianMatrixAlgEquiv_mkAlgHom_apply,
    AlgEquiv.apply_symm_apply]
  by_cases hi : a = i <;> by_cases hj : b = j <;> simp [Matrix.single, hi, hj]

/-- Every Schur-decorated matrix unit lies in its expected homogeneous piece. -/
theorem contentGrassmannianBasis_mem_contentGradedPiece (h : n ≤ Λ c)
    (x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (Λ c - n))) :
    contentGrassmannianBasis P n Λ c h x ∈
      contentGradedPiece P Λ (n := n) (Finsupp.single c n)
      (contentGrassmannianBasisDegree (A := A) n Λ c x) := by
  rcases x with ⟨a, b, μ⟩
  rw [contentGrassmannianBasis_eq_mk_matrixSingle, mem_contentGradedPiece_iff,
    val_contentNilHeckeEquiv_symm_mkAlgHom, contentGrassmannianBasisDegree_def]
  apply mkAlgHom_mem_gradedPiece
  apply QuiverHeckeAlgebra.val_cornerNilHeckeEquiv_symm_mem_gradedPiece
  apply NilHeckeAlgebra.matrixAlgEquiv_symm_single_mem_gradedPiece
  rw [coe_symmetricDiagramSchurPoly]
  exact isHomogeneous_diagramSchurPoly.isWeightedHomogeneous_const 2

/-- In each degree, the Schur-decorated matrix units of that degree form a basis. -/
def contentGrassmannianDegreeBasis [Fact P.IsHomogeneous] (h : n ≤ Λ c) (d : ℤ) :
    Module.Basis
      {x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (Λ c - n)) //
        contentGrassmannianBasisDegree (A := A) n Λ c x = d} k
      (contentGradedPiece P Λ (n := n) (Finsupp.single c n) d) :=
  Module.Basis.decompositionPiece (contentGrassmannianBasis P n Λ c h) _ _
    (contentGrassmannianBasis_mem_contentGradedPiece P n Λ c h) d

/-- A vector of the degree basis is the corresponding vector of the Grassmannian matrix basis. -/
@[simp]
theorem coe_contentGrassmannianDegreeBasis_apply [Fact P.IsHomogeneous] (h : n ≤ Λ c) (d : ℤ)
    (x : {x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (Λ c - n)) //
      contentGrassmannianBasisDegree (A := A) n Λ c x = d}) :
    (contentGrassmannianDegreeBasis P n Λ c h d x :
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ)
        (Finsupp.single c n)).Corner) = contentGrassmannianBasis P n Λ c h x.val :=
  Module.Basis.coe_decompositionPiece_apply _ _ _ _ _ _

/-- The rank in degree `d` counts the Schur-decorated matrix units of that degree. -/
theorem finrank_contentGradedPiece_single [Nontrivial k] [Fact P.IsHomogeneous]
    (h : n ≤ Λ c) (d : ℤ) :
    Module.finrank k (contentGradedPiece P Λ (n := n) (Finsupp.single c n) d) =
      Nat.card
        {x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (Λ c - n)) //
          contentGrassmannianBasisDegree (A := A) n Λ c x = d} :=
  Module.finrank_eq_nat_card_basis (contentGrassmannianDegreeBasis P n Λ c h d)

/-- Above the cyclotomic level, all degree pieces of the single-colour block vanish. -/
theorem contentGradedPiece_single_eq_bot_of_lt (h : Λ c < n) (d : ℤ) :
    contentGradedPiece P Λ (n := n) (Finsupp.single c n) d = ⊥ := by
  have := (contentNilHeckeEquiv P n Λ c).toEquiv.subsingleton_congr.mpr
    (CyclotomicNilHeckeAlgebra.subsingleton_of_lt (R := k) h)
  exact Subsingleton.elim _ _

/-- Each homogeneous piece of a single-colour cyclotomic block is free over the coefficient ring.
-/
instance [Fact P.IsHomogeneous] (d : ℤ) :
    Module.Free k (contentGradedPiece P Λ (n := n) (Finsupp.single c n) d) := by
  by_cases h : n ≤ Λ c
  · exact Module.Free.of_basis (contentGrassmannianDegreeBasis P n Λ c h d)
  · rw [contentGradedPiece_single_eq_bot_of_lt P n Λ c (Nat.lt_of_not_ge h) d]
    infer_instance

section Field

variable {K : Type*} [Field K] (Q : Parameters A K) [Fact Q.IsHomogeneous]

/-- The graded dimension of a single-colour block over a field is the sum of the powers
indexed by its Grassmannian matrix basis. -/
theorem gradedDimension_contentGradedPiece_single (h : n ≤ Λ c)
    (hV : HasFiniteLaurentSupport K
      (fun d => contentGradedPiece Q Λ (n := n) (Finsupp.single c n) d)) :
    gradedDimension K (fun d => contentGradedPiece Q Λ (n := n) (Finsupp.single c n) d) hV =
      ∑ x, LaurentPolynomial.T (contentGrassmannianBasisDegree (A := A) n Λ c x) := by
  classical
  ext d
  rw [coeff_gradedDimension, finrank_contentGradedPiece_single Q n Λ c h]
  simp [LaurentPolynomial.T_apply, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm]

end Field

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
