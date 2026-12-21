/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Grassmannian.Chart.Isotropic.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.Category.CommAlgCat.Basic
import TauCeti.CategoryTheory.Yoneda
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis.Swap
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Coordinate algebras of isotropic charts

Imposing the isotropy equations at the universal point of a Grassmannian chart gives a
quotient of its coordinate algebra. In a symplectic basis the standard isotropic chart is
already known to be corepresented by a polynomial algebra. Uniqueness of corepresenting
objects identifies the quotient with that polynomial algebra.

## Main results

* `Module.Grassmannian.isotropicChartQuotientCorepresentableBy` identifies the quotient with
  a coordinate algebra of the isotropic chart.
* `Module.Grassmannian.isotropicChartQuotientEquivMvPolynomial` presents a standard chart as
  a polynomial algebra over the base.
* `Module.Grassmannian.isotropicChartQuotientEquivMvPolynomial_homEquiv` identifies the
  isotropic points classified by the polynomial and quotient presentations.
* `Module.Grassmannian.piecewiseLagrangianChartQuotientEquivMvPolynomial` specializes to
  arbitrary choices of one vector in each symplectic pair.
* `Module.Grassmannian.piecewiseLagrangianChartQuotientEquivMvPolynomial_symm_X` sends the
  variable for an unordered pair to the corresponding signed entry of the universal matrix.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, Invent. Math.
  (2020), §6, proofs of Lemmas 6.2 and 6.4 (dimension and explicit Lagrangian subspaces).
* B. van Geemen and A. Marrani, *Lagrangian Grassmannians and Spinor Varieties in Characteristic
  Two*, SIGMA 15 (2019), 064, §4.2 (symmetric-matrix coordinates over a field).
* J. S. Milne, *Algebraic Groups* (2017), 2.10(c) (symplectic forms and their standard bases).
-/

public section

universe u v

open CategoryTheory TensorProduct

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}
  (ω : LinearMap.BilinForm R M) (x : Fin k → M)

/-- The ideal cutting out the isotropic locus inside the chart at `x`, obtained by evaluating
the form at the universal point of the chart. -/
noncomputable def isotropicChartIdeal : Ideal (ChartAlgebra R x) :=
  (chartHomEquiv R x _ (AlgHom.id R _)).val.isotropicLocus ω

/-- The chart ideal is the isotropy ideal at its universal quotient. -/
theorem isotropicChartIdeal_def :
    isotropicChartIdeal ω x =
      (chartHomEquiv R x _ (AlgHom.id R _)).val.isotropicLocus ω := (rfl)

/-- The isotropy equations at a chart point are obtained by evaluating the universal
equations of the chart. -/
@[simp]
theorem map_isotropicChartIdeal {A : Type max u v} [CommRing A] [Algebra R A]
    (f : ChartAlgebra R x →ₐ[R] A) :
    Ideal.map (f : ChartAlgebra R x →+* A) (isotropicChartIdeal ω x) =
      (chartHomEquiv R x A f).val.isotropicLocus ω := by
  have h := chartHomEquiv_comp x f (AlgHom.id R _)
  rw [AlgHom.comp_id] at h
  rw [h, isotropicLocus_map, isotropicChartIdeal_def]

/-- The isotropic points of the chart at `x` over `A` correspond to algebra homomorphisms
out of the chart algebra modulo the isotropy equations. -/
noncomputable def isotropicChartQuotientHomEquiv (A : Type max u v) [CommRing A] [Algebra R A] :
    (ChartAlgebra R x ⧸ isotropicChartIdeal ω x →ₐ[R] A) ≃
      {N : chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i) // N.val.isotropicLocus ω = ⊥} where
  toFun g := ⟨chartHomEquiv R x A (g.comp (Ideal.Quotient.mkₐ R _)), by
    rw [← map_isotropicChartIdeal, Ideal.map_eq_bot_iff_le_ker]
    intro a ha
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]⟩
  invFun N := Ideal.Quotient.liftₐ _ ((chartHomEquiv R x A).symm N.val) (by
    suffices h : isotropicChartIdeal ω x ≤
        RingHom.ker (((chartHomEquiv R x A).symm N.val) : ChartAlgebra R x →+* A) from
      fun _ ha ↦ RingHom.mem_ker.mp (h ha)
    rw [← Ideal.map_eq_bot_iff_le_ker, map_isotropicChartIdeal, Equiv.apply_symm_apply]
    exact N.property)
  left_inv g := by
    apply Ideal.Quotient.algHom_ext R
    rw [Ideal.Quotient.liftₐ_comp, Equiv.symm_apply_apply]
  right_inv N := by
    apply Subtype.ext
    simp only [Ideal.Quotient.liftₐ_comp, Equiv.apply_symm_apply]

/-- Forgetting isotropy sends a quotient point to the chart point obtained by
precomposing with the quotient map. -/
@[simp]
theorem isotropicChartQuotientHomEquiv_apply_coe {A : Type max u v} [CommRing A] [Algebra R A]
    (g : ChartAlgebra R x ⧸ isotropicChartIdeal ω x →ₐ[R] A) :
    (isotropicChartQuotientHomEquiv ω x A g).val =
      chartHomEquiv R x A (g.comp (Ideal.Quotient.mkₐ R _)) :=
  (rfl)

/-- Evaluating the inverse at the class of a chart function gives its value at the
underlying chart point. -/
@[simp]
theorem isotropicChartQuotientHomEquiv_symm_apply_mk {A : Type max u v} [CommRing A] [Algebra R A]
    (N : {N : chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i) // N.val.isotropicLocus ω = ⊥})
    (a : ChartAlgebra R x) :
    (isotropicChartQuotientHomEquiv ω x A).symm N (Ideal.Quotient.mk _ a) =
      (chartHomEquiv R x A).symm N.val a := by
  -- The inverse is the quotient lift of the underlying chart homomorphism.
  rfl

/-- The quotient by the isotropy equations corepresents the isotropic chart subfunctor
for any family of vectors `x`. -/
noncomputable def isotropicChartQuotientCorepresentableBy :
    (isotropicChartFunctor.{u, v, max u v} R ω x).toFunctor.CorepresentableBy
      (CommAlgCat.of R (ChartAlgebra R x ⧸ isotropicChartIdeal ω x)) where
  homEquiv {A} := ConcreteCategory.homEquiv.trans <|
    (isotropicChartQuotientHomEquiv ω x A).trans <|
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i))
        (fun N ↦ N.isotropicLocus ω = ⊥)).trans <|
        Equiv.subtypeEquivRight fun N ↦ (mem_isotropicChartFunctor_obj_iff ω x A N).symm
  -- On underlying points the subtype equivalences only reorganize proofs. The composite
  -- is definitionally `chartHomEquiv` after precomposition with the quotient map.
  homEquiv_comp f g := Subtype.ext <| by
    exact chartHomEquiv_comp x f.hom (g.hom.comp (Ideal.Quotient.mkₐ R _))

/-- The corepresenting equivalence evaluates a quotient point on the underlying chart. -/
-- Use this lemma as a named rewrite: `Subfunctor.toFunctor_obj` rewrites the dependent
-- type of `homEquiv` during simplification, so the left-hand side fails simpNF.
theorem isotropicChartQuotientCorepresentableBy_homEquiv_apply {A : CommAlgCat.{max u v} R}
    (g : CommAlgCat.of R (ChartAlgebra R x ⧸ isotropicChartIdeal ω x) ⟶ A) :
    ((isotropicChartQuotientCorepresentableBy ω x).homEquiv g).val =
      (chartHomEquiv R x A (g.hom.comp (Ideal.Quotient.mkₐ R _))).val :=
  -- Forgetting the two predicates leaves the underlying quotient point.
  congrArg Subtype.val (isotropicChartQuotientHomEquiv_apply_coe ω x g.hom)

variable {x} in
/-- Equal chart families determine canonically isomorphic isotropic chart quotients. -/
noncomputable def isotropicChartQuotientCongr {y : Fin k → M} (h : x = y) :
    (ChartAlgebra R x ⧸ isotropicChartIdeal ω x) ≃ₐ[R]
      (ChartAlgebra R y ⧸ isotropicChartIdeal ω y) :=
  h ▸ AlgEquiv.refl

/-- Transport along reflexivity is the identity on the chart quotient. -/
@[simp]
theorem isotropicChartQuotientCongr_rfl :
    isotropicChartQuotientCongr ω (rfl : x = x) = AlgEquiv.refl := by
  simp [isotropicChartQuotientCongr]

variable {x} in
/-- Transporting a chart family preserves each entry of the universal quotient map. -/
@[simp]
theorem isotropicChartQuotientCongr_apply_mk_universalLinearMap {y : Fin k → M}
    (h : x = y) (m : M) (j : Fin k) :
    isotropicChartQuotientCongr ω h
      (Ideal.Quotient.mk _ (ChartAlgebra.universalLinearMap R x m j)) =
        Ideal.Quotient.mk _ (ChartAlgebra.universalLinearMap R y m j) := by
  subst y
  simp

section Symplectic

variable {r : ℕ} {κ : Type v} [Fintype κ] [DecidableEq κ]
  (b : Basis ((Fin r ⊕ κ) ⊕ (Fin r ⊕ κ)) R M) (e : Fin k ≃ κ ⊕ (Fin r ⊕ κ))

variable {ω} in
/-- In a symplectic basis the standard chart algebra modulo isotropy is a polynomial algebra.
It has coordinates for the free block and one coordinate per unordered pair in the dual block. -/
noncomputable def isotropicChartQuotientEquivMvPolynomial
    (hb : ω.toMatrix b = Matrix.J (Fin r ⊕ κ) R) :
    let x := fun j ↦ symplecticChartBasis b e (.inr j)
    (ChartAlgebra R x ⧸ isotropicChartIdeal ω x) ≃ₐ[R]
      MvPolynomial (Fin r × (κ ⊕ κ) ⊕ Sym2 (Fin r)) R :=
  CommAlgCat.isoEquivAlgEquiv
    ((isotropicChartQuotientCorepresentableBy ω _).uniqueUpToIso
      (isotropicChartCorepresentableBy b e hb))

variable {ω} (hb : ω.toMatrix b = Matrix.J (Fin r ⊕ κ) R)

/-- Evaluating the polynomial coordinates and pulling them back to the quotient presents
the same isotropic point as the polynomial corepresentation. -/
theorem isotropicChartQuotientEquivMvPolynomial_homEquiv {A : CommAlgCat.{max u v} R}
    (g : CommAlgCat.of R (MvPolynomial (Fin r × (κ ⊕ κ) ⊕ Sym2 (Fin r)) R) ⟶ A) :
    (isotropicChartQuotientCorepresentableBy ω (fun j ↦ symplecticChartBasis b e (.inr j))).homEquiv
        (CommAlgCat.ofHom (isotropicChartQuotientEquivMvPolynomial b e hb).toAlgHom ≫ g) =
      (isotropicChartCorepresentableBy b e hb).homEquiv g := by
  let Q := isotropicChartQuotientCorepresentableBy ω (fun j ↦ symplecticChartBasis b e (.inr j))
  let P := isotropicChartCorepresentableBy b e hb
  rw [isotropicChartQuotientEquivMvPolynomial, CommAlgCat.ofHom_isoEquivAlgEquiv,
    Q.homEquiv_comp, Functor.CorepresentableBy.homEquiv_uniqueUpToIso_hom, ← P.homEquiv_eq]

/-- With no free block the correction below the diagonal is zero, so both triangular
halves of the dual block give the same symmetric variables. -/
private theorem isotropicChartQuotientEquivMvPolynomial_of_isEmpty [IsEmpty κ]
    (i j : Fin r) :
    isotropicChartQuotientEquivMvPolynomial b e hb
      (Ideal.Quotient.mk _ (ChartAlgebra.universalLinearMap R
        (fun t ↦ symplecticChartBasis b e (.inr t))
        (b (.inl (.inl i))) (e.symm (.inr (.inl j))))) =
      MvPolynomial.X (.inr s(i, j)) := by
  let A := MvPolynomial (Fin r × (κ ⊕ κ) ⊕ Sym2 (Fin r)) R
  have h := congrArg Subtype.val
    (isotropicChartQuotientEquivMvPolynomial_homEquiv b e hb (𝟙 _))
  simp only [isotropicChartQuotientCorepresentableBy_homEquiv_apply,
    isotropicChartCorepresentableBy_homEquiv_apply, CommAlgCat.hom_comp, CommAlgCat.hom_id,
    CommAlgCat.hom_ofHom, AlgHom.id_comp, AlgHom.id_apply] at h
  have hS := congrArg (fun N ↦ symplecticChartDualBlock e
    (chartBasisEquiv (symplecticChartBasis b e) A N) i j) (Subtype.ext h)
  dsimp only [A] at hS
  rw [symplecticChartDualBlock_isotropicChartEquiv_symm_apply,
    symplecticChartDualBlock_apply, chartBasisEquiv_apply,
    chartEquiv_chartHomEquiv_apply_tmul] at hS
  simpa [Matrix.mul_apply, Ideal.Quotient.mkₐ_eq_mk] using hS

end Symplectic

-- The Lagrangian case has no free indices. Insert the empty summands once, so both
-- the presentation and its entry formula use the same basis and coordinate numbering.
private def lagrangianIndex (k : ℕ) : Fin k ≃ Fin k ⊕ PEmpty.{v + 1} :=
  (Equiv.sumEmpty _ _).symm

private def lagrangianChartIndex (k : ℕ) : Fin k ≃ PEmpty.{v + 1} ⊕ Fin k ⊕ PEmpty.{v + 1} :=
  (lagrangianIndex k).trans (Equiv.emptySum _ _).symm

@[simp]
private theorem lagrangianChartIndex_symm_inr_inl (j : Fin k) :
    (lagrangianChartIndex.{v} k).symm (.inr (.inl j)) = j := by
  simp [lagrangianChartIndex, lagrangianIndex]

private noncomputable def lagrangianChartBasis (b : Basis (Fin k ⊕ Fin k) R M) :=
  b.reindex ((lagrangianIndex.{v} k).sumCongr (lagrangianIndex.{v} k))

@[simp]
private theorem lagrangianChartBasis_inl_inl (b : Basis (Fin k ⊕ Fin k) R M) (i : Fin k) :
    lagrangianChartBasis b (.inl (.inl i)) = b (.inl i) := by
  simp [lagrangianChartBasis, lagrangianIndex]

private theorem lagrangianChartBasis_gram {ω : LinearMap.BilinForm R M}
    (b : Basis (Fin k ⊕ Fin k) R M) (hb : ω.toMatrix b = Matrix.J (Fin k) R) :
    ω.toMatrix (lagrangianChartBasis b) = Matrix.J _ R := by
  rw [← Matrix.reindex_sumCongr_J R (lagrangianIndex.{v} k), ← hb]
  ext i j
  simp [lagrangianChartBasis, LinearMap.BilinForm.toMatrix_apply]

private theorem lagrangianChartBasis_vectors (b : Basis (Fin k ⊕ Fin k) R M) :
    (fun i ↦ symplecticChartBasis (lagrangianChartBasis b) (lagrangianChartIndex k) (.inr i)) =
      b ∘ Sum.inr := by
  funext i
  have h := symplecticChartBasis_inr_symm_inr (lagrangianChartBasis b)
    (lagrangianChartIndex k) (.inl i)
  rw [lagrangianChartIndex_symm_inr_inl] at h
  rw [h]
  simp [lagrangianChartBasis, lagrangianIndex]

variable {ω} in
/-- **Lagrangian chart algebra.** In quotient rank half the symplectic rank, the free
block disappears. There is one coordinate per unordered pair, including the diagonal.
No assumption on `2` is needed. -/
noncomputable def lagrangianChartQuotientEquivMvPolynomial
    (b : Basis (Fin k ⊕ Fin k) R M) (hb : ω.toMatrix b = Matrix.J (Fin k) R) :
    (ChartAlgebra R (b ∘ Sum.inr) ⧸ isotropicChartIdeal ω (b ∘ Sum.inr)) ≃ₐ[R]
      MvPolynomial (Sym2 (Fin k)) R :=
  (isotropicChartQuotientCongr ω (lagrangianChartBasis_vectors b).symm).trans <|
    (isotropicChartQuotientEquivMvPolynomial (lagrangianChartBasis b) (lagrangianChartIndex k)
      (lagrangianChartBasis_gram b hb)).trans <|
      MvPolynomial.renameEquiv R (Equiv.emptySum _ _)

variable {ω} (b : Basis (Fin k ⊕ Fin k) R M) (hb : ω.toMatrix b = Matrix.J (Fin k) R)

/-- The `(i, j)` entry of the normalized universal quotient map is `MvPolynomial.X s(i, j)`.
The corresponding coefficient in the graph vectors of `chartGraphVector` is
`-MvPolynomial.X s(i, j)`. -/
@[simp]
theorem lagrangianChartQuotientEquivMvPolynomial_apply_mk_universalLinearMap (i j : Fin k) :
    lagrangianChartQuotientEquivMvPolynomial b hb
      (Ideal.Quotient.mk _ (ChartAlgebra.universalLinearMap R (b ∘ Sum.inr) (b (.inl i)) j)) =
      MvPolynomial.X s(i, j) := by
  have h := isotropicChartQuotientEquivMvPolynomial_of_isEmpty (lagrangianChartBasis b)
    (lagrangianChartIndex k) (lagrangianChartBasis_gram b hb) i j
  rw [lagrangianChartBasis_inl_inl, lagrangianChartIndex_symm_inr_inl] at h
  simp only [lagrangianChartQuotientEquivMvPolynomial, AlgEquiv.trans_apply,
    isotropicChartQuotientCongr_apply_mk_universalLinearMap, h]
  simp

/-- Each symmetric coordinate pulls back to the corresponding entry of the normalized
universal quotient map. -/
@[simp]
theorem lagrangianChartQuotientEquivMvPolynomial_symm_X (i j : Fin k) :
    (lagrangianChartQuotientEquivMvPolynomial b hb).symm (MvPolynomial.X s(i, j)) =
      Ideal.Quotient.mk _ (ChartAlgebra.universalLinearMap R (b ∘ Sum.inr) (b (.inl i)) j) := by
  rw [AlgEquiv.symm_apply_eq, lagrangianChartQuotientEquivMvPolynomial_apply_mk_universalLinearMap]

/-- The quotient algebra for a chart defined by choosing one vector per symplectic pair
is the polynomial algebra with one variable for each unordered pair of indices. -/
noncomputable def piecewiseLagrangianChartQuotientEquivMvPolynomial
    (b : Basis (Fin k ⊕ Fin k) R M) (hb : ω.toMatrix b = Matrix.J (Fin k) R)
    (I : Set (Fin k)) [DecidablePred (· ∈ I)] :
    let y := I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr)
    (ChartAlgebra R y ⧸ isotropicChartIdeal ω y) ≃ₐ[R] MvPolynomial (Sym2 (Fin k)) R :=
  (isotropicChartQuotientCongr ω (funext (b.symplecticSwap_inr I)).symm).trans <|
    lagrangianChartQuotientEquivMvPolynomial _
      (LinearMap.BilinForm.toMatrix_symplecticSwap_eq_J I hb)

variable (I : Set (Fin k)) [DecidablePred (· ∈ I)]

/-- In a selected chart the complementary row of the normalized universal quotient map
is taken with the sign prescribed by the symplectic exchange. Its entries are the symmetric
coordinates. -/
@[simp]
theorem piecewiseLagrangianChartQuotientEquivMvPolynomial_apply_mk_universalLinearMap
    (i j : Fin k) :
    piecewiseLagrangianChartQuotientEquivMvPolynomial b hb I
      (Ideal.Quotient.mk _ (ChartAlgebra.universalLinearMap R
        (I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr))
        (if i ∈ I then -b (.inr i) else b (.inl i)) j)) =
      MvPolynomial.X s(i, j) := by
  rw [← Basis.symplecticSwap_inl, piecewiseLagrangianChartQuotientEquivMvPolynomial,
    AlgEquiv.trans_apply, isotropicChartQuotientCongr_apply_mk_universalLinearMap]
  exact lagrangianChartQuotientEquivMvPolynomial_apply_mk_universalLinearMap
    (b.symplecticSwap I) (LinearMap.BilinForm.toMatrix_symplecticSwap_eq_J I hb) i j

/-- At a swapped index the original second basis vector contributes the negative coordinate. -/
@[simp]
theorem piecewiseLagrangianChartQuotientEquivMvPolynomial_apply_mk_universalLinearMap_of_mem
    (i j : Fin k) (hi : i ∈ I) :
    piecewiseLagrangianChartQuotientEquivMvPolynomial b hb I
      (Ideal.Quotient.mk _ (ChartAlgebra.universalLinearMap R
        (I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr)) (b (.inr i)) j)) =
      -MvPolynomial.X s(i, j) := by
  have h := piecewiseLagrangianChartQuotientEquivMvPolynomial_apply_mk_universalLinearMap b hb I i j
  simpa [hi] using congrArg Neg.neg h

/-- At an unswapped index the first basis vector contributes the coordinate itself. -/
@[simp]
theorem piecewiseLagrangianChartQuotientEquivMvPolynomial_apply_mk_universalLinearMap_of_notMem
    (i j : Fin k) (hi : i ∉ I) :
    piecewiseLagrangianChartQuotientEquivMvPolynomial b hb I
      (Ideal.Quotient.mk _ (ChartAlgebra.universalLinearMap R
        (I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr)) (b (.inl i)) j)) =
      MvPolynomial.X s(i, j) := by
  have h := piecewiseLagrangianChartQuotientEquivMvPolynomial_apply_mk_universalLinearMap b hb I i j
  simpa [hi] using h

/-- A symmetric variable pulls back to the corresponding signed entry of the normalized
quotient map in the selected Lagrangian chart. -/
@[simp]
theorem piecewiseLagrangianChartQuotientEquivMvPolynomial_symm_X (i j : Fin k) :
    (piecewiseLagrangianChartQuotientEquivMvPolynomial b hb I).symm (MvPolynomial.X s(i, j)) =
      Ideal.Quotient.mk _ (ChartAlgebra.universalLinearMap R
        (I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr))
        (if i ∈ I then -b (.inr i) else b (.inl i)) j) := by
  rw [AlgEquiv.symm_apply_eq,
    piecewiseLagrangianChartQuotientEquivMvPolynomial_apply_mk_universalLinearMap]

end Module.Grassmannian
