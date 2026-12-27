/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.SingleColour.Matrix
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.GradedFinite
public import TauCeti.Algebra.NilHecke.Cyclotomic.Grassmannian.Grading
import TauCeti.RepresentationTheory.KLR.SingleColour.Grading
import TauCeti.Algebra.Module.GradedModule.Basis

/-!
# Graded ranks of single-colour cyclotomic quiver Hecke algebras

For the content `nα_c`, a Grassmannian matrix unit decorated by a Schur class has degree
`2 d_c (|μ| + |a| - |b|)`, where `a` and `b` are its row and column Artin exponents,
`μ` is its Young diagram, and `d_c` is the colour's symmetrizer. This is the degree in the
cyclotomic nilHecke algebra multiplied by `d_c`, for every parameter family. The vectors of
each degree form a basis of that piece whenever the pieces decompose the block, in particular
for homogeneous parameters. This gives the rank of every degree piece over any nonzero
commutative coefficient ring, including the vanishing case above the cyclotomic level.

## References

* A. D. Lauda, *An introduction to diagrammatic algebra and categorified quantum sl₂*,
  §5.4, for the cyclotomic nilHecke Grassmannian model.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for the cyclotomic quotient.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ) (Λ : I → ℕ) (c : I)

/-- The degree of a Schur-decorated matrix unit in the single-colour cyclotomic block: its
degree in the cyclotomic nilHecke algebra multiplied by the colour's symmetrizer. -/
def contentGrassmannianBasisDegree (A : SymmetrizableDatum I) (n : ℕ) (Λ : I → ℕ) (c : I)
    (x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (Λ c - n))) : ℤ :=
  A.symmetrizer c * CyclotomicNilHeckeAlgebra.grassmannianBasisDegree n (Λ c) x

omit [Fintype I] [DecidableEq I] in
/-- The degree is the nilHecke degree multiplied by the colour's symmetrizer. -/
theorem contentGrassmannianBasisDegree_def (A : SymmetrizableDatum I) (n : ℕ) (Λ : I → ℕ) (c : I)
    (x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (Λ c - n))) :
    contentGrassmannianBasisDegree A n Λ c x =
      A.symmetrizer c * CyclotomicNilHeckeAlgebra.grassmannianBasisDegree n (Λ c) x := (rfl)

/-- The comparison from the cyclotomic nilHecke algebra to the single-colour block multiplies
degrees by the symmetrizer of the colour, for every parameter family. -/
theorem contentNilHeckeEquiv_symm_mem_contentGradedPiece {t : ℤ}
    {x : CyclotomicNilHeckeAlgebra k n (Λ c)}
    (hx : x ∈ CyclotomicNilHeckeAlgebra.gradedPiece k n (Λ c) t) :
    (contentNilHeckeEquiv P n Λ c).symm x ∈
      contentGradedPiece P Λ (n := n) (Finsupp.single c n) (A.symmetrizer c * t) := by
  obtain ⟨a, ha, rfl⟩ := CyclotomicNilHeckeAlgebra.mem_gradedPiece_iff.mp hx
  rw [mem_contentGradedPiece_iff, val_contentNilHeckeEquiv_symm_mkAlgHom]
  exact mkAlgHom_mem_gradedPiece
    (QuiverHeckeAlgebra.val_cornerNilHeckeEquiv_symm_mem_gradedPiece P n c ha)

/-- Every Schur-decorated matrix unit lies in its expected homogeneous piece. -/
theorem contentGrassmannianBasis_mem_contentGradedPiece (h : n ≤ Λ c)
    (x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (Λ c - n))) :
    contentGrassmannianBasis P n Λ c h x ∈
      contentGradedPiece P Λ (n := n) (Finsupp.single c n)
      (contentGrassmannianBasisDegree A n Λ c x) := by
  rw [← contentNilHeckeEquiv_symm_grassmannianBasis, contentGrassmannianBasisDegree_def]
  exact contentNilHeckeEquiv_symm_mem_contentGradedPiece P n Λ c
    (CyclotomicNilHeckeAlgebra.grassmannianBasis_mem_gradedPiece k n (Λ c) h x)

/-- If the degree pieces decompose the block, as they do for homogeneous parameters, then in
each degree the Schur-decorated matrix units of that degree form a basis. -/
def contentGrassmannianDegreeBasis
    [DirectSum.Decomposition (contentGradedPiece P Λ (n := n) (Finsupp.single c n))]
    (h : n ≤ Λ c) (d : ℤ) :
    Module.Basis
      {x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (Λ c - n)) //
        contentGrassmannianBasisDegree A n Λ c x = d} k
      (contentGradedPiece P Λ (n := n) (Finsupp.single c n) d) :=
  Module.Basis.decompositionPiece (contentGrassmannianBasis P n Λ c h) _ _
    (contentGrassmannianBasis_mem_contentGradedPiece P n Λ c h) d

/-- A vector of the degree basis is the corresponding vector of the Grassmannian matrix basis. -/
@[simp]
theorem coe_contentGrassmannianDegreeBasis_apply
    [DirectSum.Decomposition (contentGradedPiece P Λ (n := n) (Finsupp.single c n))]
    (h : n ≤ Λ c) (d : ℤ)
    (x : {x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (Λ c - n)) //
      contentGrassmannianBasisDegree A n Λ c x = d}) :
    (contentGrassmannianDegreeBasis P n Λ c h d x :
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ)
        (Finsupp.single c n)).Corner) = contentGrassmannianBasis P n Λ c h x.val :=
  Module.Basis.coe_decompositionPiece_apply _ _ _ _ _ _

/-- The rank in degree `d` counts the Schur-decorated matrix units of that degree. -/
theorem finrank_contentGradedPiece_single [Nontrivial k]
    [DirectSum.Decomposition (contentGradedPiece P Λ (n := n) (Finsupp.single c n))]
    (h : n ≤ Λ c) (d : ℤ) :
    Module.finrank k (contentGradedPiece P Λ (n := n) (Finsupp.single c n) d) =
      Nat.card
        {x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (Λ c - n)) //
          contentGrassmannianBasisDegree A n Λ c x = d} :=
  Module.finrank_eq_nat_card_basis (contentGrassmannianDegreeBasis P n Λ c h d)

/-- Above the cyclotomic level, all degree pieces of the single-colour block vanish. -/
theorem contentGradedPiece_single_eq_bot_of_lt (h : Λ c < n) (d : ℤ) :
    contentGradedPiece P Λ (n := n) (Finsupp.single c n) d = ⊥ := by
  have := (contentNilHeckeEquiv P n Λ c).toEquiv.subsingleton_congr.mpr
    (CyclotomicNilHeckeAlgebra.subsingleton_of_lt (R := k) h)
  exact Subsingleton.elim _ _

/-- If the degree pieces decompose a single-colour cyclotomic block, each of them is free over
the coefficient ring. -/
instance [DirectSum.Decomposition (contentGradedPiece P Λ (n := n) (Finsupp.single c n))]
    (d : ℤ) :
    Module.Free k (contentGradedPiece P Λ (n := n) (Finsupp.single c n) d) := by
  by_cases h : n ≤ Λ c
  · exact Module.Free.of_basis (contentGrassmannianDegreeBasis P n Λ c h d)
  · rw [contentGradedPiece_single_eq_bot_of_lt P n Λ c (Nat.lt_of_not_ge h) d]
    infer_instance

section Field

variable {K : Type*} [Field K] (Q : Parameters A K)
  [DirectSum.Decomposition (contentGradedPiece Q Λ (n := n) (Finsupp.single c n))]

/-- The graded dimension of a single-colour block over a field is the sum of the powers
indexed by its Grassmannian matrix basis. -/
theorem gradedDimension_contentGradedPiece_single (h : n ≤ Λ c) :
    gradedDimension K (fun d => contentGradedPiece Q Λ (n := n) (Finsupp.single c n) d)
        (hasFiniteLaurentSupport_contentGradedPiece Q Λ (Finsupp.single c n)) =
      ∑ x, LaurentPolynomial.T (contentGrassmannianBasisDegree A n Λ c x) := by
  let G := InternalGrading.ofDecomposition (contentGradedPiece Q Λ (n := n) (Finsupp.single c n))
  have hG : G.piece = _ := InternalGrading.ofDecomposition_piece _
  have hd := G.gradedDimension_eq_sum_basis (contentGrassmannianBasis Q n Λ c h)
    (contentGrassmannianBasisDegree A n Λ c)
  rw [hG] at hd
  exact hd (contentGrassmannianBasis_mem_contentGradedPiece Q n Λ c h) _

end Field

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
