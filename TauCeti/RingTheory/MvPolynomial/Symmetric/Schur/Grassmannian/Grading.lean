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
theorem isHomogeneous_grassmannianIdeal :
    (grassmannianIdeal n m R).IsHomogeneous
      ((symmetricSubalgebra (Fin n) R).grading
        (weightedHomogeneousSubmodule R (fun _ : Fin n => c))) := by
  rw [grassmannianIdeal_eq_span]
  apply Ideal.homogeneous_span
  rintro _ ⟨j, rfl⟩
  refine ⟨(m + j + 1) • c, ?_⟩
  rw [Subalgebra.mem_grading_iff, mem_weightedHomogeneousSubmodule, coe_symmetricHsymm]
  exact (isHomogeneous_hsymm (m + j + 1)).isWeightedHomogeneous_const c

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
  exact GradedAlgebra.gradedAlgebraQuotientPiece _ _ (isHomogeneous_grassmannianIdeal n m R c)

omit [DecidableEq M] in
/-- A rectangular Schur class has degree the number of cells times the variable weight. -/
theorem grassmannianSchurBasis_mem (μ : Set.Iic (YoungDiagram.rect n m)) :
    grassmannianSchurBasis n m R μ ∈ grassmannianGrading n m R c (μ.val.card • c) := by
  rw [grassmannianSchurBasis_apply, mem_grassmannianGrading_iff]
  refine ⟨symmetricDiagramSchurPoly n R μ, ?_, rfl⟩
  rw [coe_symmetricDiagramSchurPoly]
  exact isHomogeneous_diagramSchurPoly.isWeightedHomogeneous_const c

/-- A rectangular Schur class decomposes as itself, placed in its own degree. -/
theorem decompose_grassmannianSchurBasis (μ : Set.Iic (YoungDiagram.rect n m)) :
    DirectSum.decompose (grassmannianGrading n m R c) (grassmannianSchurBasis n m R μ) =
      DirectSum.of (fun d => grassmannianGrading n m R c d) (μ.val.card • c)
        ⟨_, grassmannianSchurBasis_mem n m R c μ⟩ :=
  DirectSum.decompose_of_mem _ _

omit [DecidableEq M]

/-- Each degree piece is spanned by exactly the rectangular Schur classes of that degree. -/
theorem grassmannianGrading_eq_span (d : M) :
    grassmannianGrading n m R c d = Submodule.span R
      (grassmannianSchurBasis n m R '' {μ | μ.val.card • c = d}) := by
  classical
  let := ((grassmannianSchurBasis n m R).isInternal_span_image_fiber
    fun μ => μ.val.card • c).chooseDecomposition
  refine (congrFun (DirectSum.Decomposition.eq_of_subset
    (fun d => Submodule.span R (grassmannianSchurBasis n m R '' {μ | μ.val.card • c = d}))
    (grassmannianGrading n m R c) fun d => Submodule.span_le.2 ?_) d).symm
  rintro _ ⟨μ, rfl, rfl⟩
  exact grassmannianSchurBasis_mem n m R c μ

/-- A homogeneous class has no Schur coordinates in other degrees, and this condition
also suffices for homogeneity. -/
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

/-- The degree-`d` projection of a class keeps exactly its Schur coordinates of degree `d`. -/
@[simp]
theorem grassmannianDegreeBasis_repr_decompose [DecidableEq M] (d : M)
    (x : symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R)
    (μ : {μ : Set.Iic (YoungDiagram.rect n m) // μ.val.card • c = d}) :
    (grassmannianDegreeBasis n m R c d).repr
        (DirectSum.decompose (grassmannianGrading n m R c) x d) μ =
      (grassmannianSchurBasis n m R).repr x μ.val := by
  classical
  let π := Finsupp.lapply μ ∘ₗ (grassmannianDegreeBasis n m R c d).repr.toLinearMap ∘ₗ
    DirectSum.component R M (fun d => grassmannianGrading n m R c d) d ∘ₗ
      (DirectSum.decomposeLinearEquiv (grassmannianGrading n m R c)).toLinearMap
  refine LinearMap.congr_fun ((grassmannianSchurBasis n m R).ext
    (f₁ := π) (f₂ := Finsupp.lapply μ.val ∘ₗ (grassmannianSchurBasis n m R).repr.toLinearMap)
    fun ν => ?_) x
  simp only [π, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, decompose_grassmannianSchurBasis,
    ← DirectSum.apply_eq_component, Finsupp.lapply_apply, Module.Basis.repr_self]
  by_cases h : ν.val.card • c = d
  · subst h
    have : (⟨grassmannianSchurBasis n m R ν, grassmannianSchurBasis_mem n m R c ν⟩ :
        grassmannianGrading n m R c (ν.val.card • c)) =
          grassmannianDegreeBasis n m R c _ ⟨ν, rfl⟩ :=
      Subtype.ext (grassmannianDegreeBasis_apply n m R c _ ⟨ν, rfl⟩).symm
    rw [DirectSum.of_eq_same, this, Module.Basis.repr_self]
    by_cases hν : ν = μ.val
    · rw [show (⟨ν, rfl⟩ : {μ' : Set.Iic (YoungDiagram.rect n m) //
        μ'.val.card • c = ν.val.card • c}) = μ from Subtype.ext hν,
        Finsupp.single_eq_same, ← hν, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne' fun e => hν (congrArg Subtype.val e),
        Finsupp.single_eq_of_ne' hν]
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), LinearEquiv.map_zero, Finsupp.coe_zero,
      Pi.zero_apply, Finsupp.single_eq_of_ne']
    rintro rfl
    exact h μ.property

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
