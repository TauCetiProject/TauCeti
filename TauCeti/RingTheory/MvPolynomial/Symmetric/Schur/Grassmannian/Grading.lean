/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Grassmannian.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.GradedAlgebra
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import TauCeti.Combinatorics.Young.Rect.Partitions

/-!
# The grading of the Grassmannian Schur quotient

The ideal `(h_{m+1}, …, h_{m+n})` in the symmetric polynomials is homogeneous for
any common weight `c` of the variables. Its quotient inherits this grading, and the
rectangular Schur basis vector indexed by `μ` has degree `μ.card • c`.

Each homogeneous piece is free over the coefficient ring, with basis the diagrams
of that degree. Taking `c = 2 : ℤ` gives the coefficient grading in the Grassmannian
matrix model of cyclotomic nilHecke algebras. The rank formula holds over every nonzero
commutative coefficient ring, without a field hypothesis. The construction uses
`GradedAlgebra.gradedAlgebraQuotientPiece` for the quotient grading and
`Module.Basis.spanImageFiber` for the homogeneous bases.

## References

* W. Fulton, *Young Tableaux*, §9.4, for the Grassmannian Schur presentation.
* A. D. Lauda, *An introduction to diagrammatic algebra and categorified quantum sl₂*,
  §5.4, for its role in cyclotomic nilHecke algebras.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial

variable (n m : ℕ) (R : Type*) [CommRing R]
variable {M : Type*} [AddCommMonoid M] [DecidableEq M] (c : M)

/-- The complete-symmetric-function relations defining the Grassmannian quotient
are homogeneous for any common variable weight. -/
theorem grassmannianIdeal_isHomogeneous :
    (grassmannianIdeal n m R).IsHomogeneous
      ((symmetricSubalgebra (Fin n) R).grading
        (weightedHomogeneousSubmodule R (fun _ : Fin n => c))) := by
  rw [grassmannianIdeal_eq_span]
  apply Ideal.homogeneous_span
  rintro _ ⟨j, rfl⟩
  refine ⟨(m + j + 1) • c, ?_⟩
  rw [Subalgebra.mem_grading_iff, mem_weightedHomogeneousSubmodule, coe_symmetricHsymm]
  simpa only [Function.comp_def, Pi.one_apply, multiplesHom_apply, one_nsmul] using
    (isHomogeneous_hsymm (σ := Fin n) (R := R) (m + j + 1)).comp_weight
      (multiplesHom M c)

/-- The grading of the Grassmannian quotient with common variable weight `c`, obtained
by taking the images of the homogeneous symmetric polynomials. -/
def grassmannianGrading : M → Submodule R
    (symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R) :=
  GradedAlgebra.quotientPiece ((symmetricSubalgebra (Fin n) R).grading
    (weightedHomogeneousSubmodule R (fun _ : Fin n => c))) (grassmannianIdeal n m R)

omit [DecidableEq M] in
/-- The Grassmannian degree pieces are the images of the symmetric degree pieces. -/
theorem grassmannianGrading_def :
    grassmannianGrading n m R c =
      GradedAlgebra.quotientPiece ((symmetricSubalgebra (Fin n) R).grading
        (weightedHomogeneousSubmodule R (fun _ : Fin n => c))) (grassmannianIdeal n m R) :=
  (rfl)

omit [DecidableEq M] in
/-- A class has degree `d` exactly when it has a symmetric representative of weighted
degree `d`. -/
theorem mem_grassmannianGrading_iff (d : M)
    (x : symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R) :
    x ∈ grassmannianGrading n m R c d ↔
      ∃ p : symmetricSubalgebra (Fin n) R,
        (p : MvPolynomial (Fin n) R).IsWeightedHomogeneous (fun _ => c) d ∧
          Ideal.Quotient.mk (grassmannianIdeal n m R) p = x := by
  simp only [grassmannianGrading_def, GradedAlgebra.mem_quotientPiece_iff,
    Subalgebra.mem_grading_iff, mem_weightedHomogeneousSubmodule]

/-- The Grassmannian quotient is a graded algebra, including over the zero ring. -/
instance : GradedAlgebra (grassmannianGrading n m R c) := by
  rw [grassmannianGrading_def]
  exact GradedAlgebra.gradedAlgebraQuotientPiece _ _ (grassmannianIdeal_isHomogeneous n m R c)

omit [DecidableEq M] in
/-- A rectangular Schur class has degree the number of cells times the variable weight. -/
theorem grassmannianSchurBasis_mem (μ : Set.Iic (YoungDiagram.rect n m)) :
    grassmannianSchurBasis n m R μ ∈ grassmannianGrading n m R c (μ.val.card • c) := by
  rw [grassmannianSchurBasis_apply, mem_grassmannianGrading_iff]
  refine ⟨symmetricDiagramSchurPoly n R μ, ?_, rfl⟩
  rw [coe_symmetricDiagramSchurPoly]
  simpa only [Function.comp_def, Pi.one_apply, multiplesHom_apply, one_nsmul] using
    (isHomogeneous_diagramSchurPoly (N := n) (R := R) (μ := μ)).comp_weight
      (multiplesHom M c)

/-- Projecting a Schur class keeps it precisely in its assigned degree. -/
theorem decompose_grassmannianSchurBasis (d : M) (μ : Set.Iic (YoungDiagram.rect n m)) :
    (DirectSum.decompose (grassmannianGrading n m R c) (grassmannianSchurBasis n m R μ) d :
      symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R) =
        if μ.val.card • c = d then grassmannianSchurBasis n m R μ else 0 := by
  by_cases h : μ.val.card • c = d
  · simpa only [h, ↓reduceIte] using
      DirectSum.decompose_of_mem_same (grassmannianGrading n m R c)
        (h ▸ grassmannianSchurBasis_mem n m R c μ)
  · simpa only [h, ↓reduceIte] using
      DirectSum.decompose_of_mem_ne (grassmannianGrading n m R c)
        (grassmannianSchurBasis_mem n m R c μ) h

omit [DecidableEq M]

/-- Each degree piece is spanned by exactly the rectangular Schur classes of that degree. -/
theorem grassmannianGrading_eq_span (d : M) :
    grassmannianGrading n m R c d = Submodule.span R
      (grassmannianSchurBasis n m R '' {μ | μ.val.card • c = d}) := by
  classical
  let : Fintype {μ : YoungDiagram // μ ≤ YoungDiagram.rect n m} :=
    inferInstanceAs (Fintype (Set.Iic (YoungDiagram.rect n m)))
  apply le_antisymm
  · intro x hx
    have hproj : _root_.GradedAlgebra.proj (grassmannianGrading n m R c) d x ∈
        Submodule.span R (grassmannianSchurBasis n m R '' {μ | μ.val.card • c = d}) := by
      rw [← (grassmannianSchurBasis n m R).sum_repr x]
      rw [map_sum]
      refine Submodule.sum_mem _ fun μ _ => ?_
      rw [map_smul, _root_.GradedAlgebra.proj_apply, decompose_grassmannianSchurBasis]
      split_ifs with h
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, h, rfl⟩)
      · simp
    simpa only [_root_.GradedAlgebra.proj_apply,
      DirectSum.decompose_of_mem_same _ hx] using hproj
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact hμ ▸ grassmannianSchurBasis_mem n m R c μ

/-- A homogeneous class has no Schur coordinates in other degrees, and this condition
also suffices for homogeneity. -/
@[simp]
theorem mem_grassmannianGrading_iff_repr (d : M)
    (x : symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R) :
    x ∈ grassmannianGrading n m R c d ↔
      ∀ μ, (grassmannianSchurBasis n m R).repr x μ ≠ 0 → μ.val.card • c = d := by
  rw [grassmannianGrading_eq_span, Module.Basis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_ofPred_eq]

/-- The homogeneous rectangular Schur basis in a single degree. -/
def grassmannianDegreeBasis (d : M) :
    Module.Basis {μ : Set.Iic (YoungDiagram.rect n m) // μ.val.card • c = d} R
      (grassmannianGrading n m R c d) :=
  ((grassmannianSchurBasis n m R).spanImageFiber (fun μ => μ.val.card • c) d).map
    (LinearEquiv.ofEq _ _ (grassmannianGrading_eq_span n m R c d).symm)

/-- The basis vector in a degree piece is the corresponding rectangular Schur class. -/
@[simp]
theorem grassmannianDegreeBasis_apply (d : M)
    (μ : {μ : Set.Iic (YoungDiagram.rect n m) // μ.val.card • c = d}) :
    (grassmannianDegreeBasis n m R c d μ :
      symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R) =
        grassmannianSchurBasis n m R μ.val := by
  simp [grassmannianDegreeBasis]

/-- Every degree piece of the Grassmannian quotient is free over the coefficients. -/
instance (d : M) : Module.Free R (grassmannianGrading n m R c d) :=
  Module.Free.of_basis (grassmannianDegreeBasis n m R c d)

/-- Every degree piece of the Grassmannian quotient is finite over the coefficients. -/
instance (d : M) : Module.Finite R (grassmannianGrading n m R c d) :=
  Module.Finite.of_basis (grassmannianDegreeBasis n m R c d)

/-- The rank of a degree piece counts rectangular diagrams of the specified degree,
independently of the nonzero coefficient ring. -/
theorem finrank_grassmannianGrading [Nontrivial R] (d : M) :
    Module.finrank R (grassmannianGrading n m R c d) =
      Nat.card {μ : Set.Iic (YoungDiagram.rect n m) // μ.val.card • c = d} :=
  Module.finrank_eq_nat_card_basis (grassmannianDegreeBasis n m R c d)

end TauCeti
