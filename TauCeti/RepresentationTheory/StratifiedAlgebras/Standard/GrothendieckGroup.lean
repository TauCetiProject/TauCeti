/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Basis
public import TauCeti.RepresentationTheory.GrothendieckGroup.LabelledCovers
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.End
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Standard classes in the Grothendieck group

For a left Artinian ring with partially ordered simple labels, the standard classes form
an integral basis of the Grothendieck group of finitely generated left modules exactly
when the standard endomorphism rings are division rings. In particular this applies to
quasihereditary orders, without a splitting assumption.

In the simple-class basis, column `j` records the composition multiplicities of the
standard at `j`. Its support lies below `j`. The determinant is therefore the product of
the diagonal multiplicities, which are one precisely under the division condition
(`hasDivisionStandardEnds_iff_jordanHolderMultiplicity_eq_one`, following Dlab and Ringel,
*The module theoretical approach to quasi-hereditary algebras*, Lemma 1.6).
The standard coordinates of a standard-filtered module recover its flag multiplicities.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u w

variable {R : Type u} [Ring R] [IsArtinianRing R] {I : Type w}
  (D : LabelledCovers.{u, u} R I)

/-- In the simple basis, column `j` of the standard family lists the composition
multiplicities of the standard at `j`, for any relation on labels. -/
theorem simpleClassBasis_toMatrix_standardQuotient [LE I] :
    D.simpleClassBasis.toMatrix (fun j ↦ ExactK0.of (FGModuleCat.of R (standardQuotient D.P j))) =
      Matrix.of fun i j ↦ (jordanHolderMultiplicity R (standardQuotient D.P j) (D.L i) : ℤ) := by
  ext i j
  rw [Module.Basis.toMatrix_apply, LabelledCovers.simpleClassBasis_repr_apply,
    jordanHolderCoordinate_of, Matrix.of_apply]

variable [PartialOrder I]

/-- The determinant of the standard classes in the simple basis is the product of
the multiplicities of the respective simple heads. -/
theorem det_simpleClassBasis_standardQuotient [Fintype I] [DecidableEq I] :
    D.simpleClassBasis.det (fun i ↦ ExactK0.of (FGModuleCat.of R (standardQuotient D.P i))) =
      ∏ i, (jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) : ℤ) := by
  rw [Module.Basis.det_apply, simpleClassBasis_toMatrix_standardQuotient,
    ← Matrix.det_transpose, Matrix.det_eq_prod_diag_of_apply_eq_zero_of_not_le]
  · simp
  · intro i j hji
    rw [Matrix.transpose_apply, Matrix.of_apply, Nat.cast_eq_zero]
    by_contra hn
    exact hji (le_of_jordanHolderMultiplicity_standardQuotient_ne_zero D i hn)

/-- The standard classes form an integral basis precisely for division standard ends. -/
theorem isBasis_standardQuotient_iff :
    let v := fun i ↦ (ExactK0.of (FGModuleCat.of R (standardQuotient D.P i)) :
      ExactK0 (finiteModulesExactStructure R))
    (LinearIndependent ℤ v ∧ Submodule.span ℤ (Set.range v) = ⊤) ↔ HasDivisionStandardEnds D := by
  dsimp only
  classical
  let := D.finite
  let := Fintype.ofFinite I
  rw [D.simpleClassBasis.is_basis_iff_det, det_simpleClassBasis_standardQuotient,
    ← Nat.cast_prod, hasDivisionStandardEnds_iff_jordanHolderMultiplicity_eq_one]
  simp

variable {D}

/-- The basis of the exact Grothendieck group given by standard modules. -/
noncomputable def HasDivisionStandardEnds.standardClassBasis (h : HasDivisionStandardEnds D) :
    Module.Basis I ℤ (ExactK0 (finiteModulesExactStructure R)) :=
  Module.Basis.mk ((isBasis_standardQuotient_iff D).mpr h).1
    ((isBasis_standardQuotient_iff D).mpr h).2.ge

variable (h : HasDivisionStandardEnds D)

/-- Each standard basis vector is the class of the corresponding trace quotient. -/
@[simp]
theorem HasDivisionStandardEnds.standardClassBasis_apply (i : I) :
    h.standardClassBasis i = ExactK0.of (FGModuleCat.of R (standardQuotient D.P i)) :=
  Module.Basis.mk_apply _ _ i

/-- The standard-to-simple change of basis has rows indexed by simples and columns
indexed by standards. Its entries are the Jordan–Hölder multiplicities. -/
theorem HasDivisionStandardEnds.toMatrix_standardClassBasis :
    D.simpleClassBasis.toMatrix h.standardClassBasis =
      Matrix.of fun i j ↦ (jordanHolderMultiplicity R (standardQuotient D.P j) (D.L i) : ℤ) := by
  rw [funext h.standardClassBasis_apply, simpleClassBasis_toMatrix_standardQuotient]

/-- The standard-to-simple change of basis has determinant one. -/
@[simp]
theorem HasDivisionStandardEnds.det_toMatrix_standardClassBasis
    [Fintype I] [DecidableEq I] :
    (D.simpleClassBasis.toMatrix h.standardClassBasis).det = 1 := by
  rw [← Module.Basis.det_apply, funext h.standardClassBasis_apply,
    det_simpleClassBasis_standardQuotient]
  simp [(hasDivisionStandardEnds_iff_jordanHolderMultiplicity_eq_one D).mp h]

/-- The inverse composition matrix expresses each simple class in the standard basis. -/
theorem HasDivisionStandardEnds.standardClassBasis_toMatrix_simpleClassBasis
    [Fintype I] [DecidableEq I] :
    h.standardClassBasis.toMatrix D.simpleClassBasis =
      (Matrix.of fun i j ↦
        (jordanHolderMultiplicity R (standardQuotient D.P j) (D.L i) : ℤ))⁻¹ := by
  rw [← h.toMatrix_standardClassBasis]
  exact (Matrix.inv_eq_left_inv (Module.Basis.toMatrix_mul_toMatrix_flip _ _)).symm

/-- The coordinate at `i` counts the occurrences of `i` in any labelled standard flag
in the ambient module category. -/
theorem HasDivisionStandardEnds.standardClassBasis_repr_eq_card [DecidableEq I]
    {M : ModuleCat.{u} R} [Module.Finite R M] {P : ObjectProperty (ModuleCat.{u} R)}
    {n : ℕ} {F : ExactStructure.FiniteFlag (ExactStructure.abelian _) P M n} {l : Fin n → I}
    (hl : F.IsLabeling (standardQuotient D.P) l) (i : I) :
    h.standardClassBasis.repr (ExactK0.of (FGModuleCat.of R M)) i =
      ((Finset.univ.filter fun k ↦ l k = i).card : ℤ) :=
  h.standardClassBasis.repr_eq_card_of_isLabeling_ι
    (Θ := fun j ↦ FGModuleCat.of R (standardQuotient D.P j)) (X := FGModuleCat.of R M)
    (finiteModulesExactStructure_eq_abelian R) h.standardClassBasis_apply hl i

/-- For a finitely generated module with a standard flag, the standard coordinate at `i`
is the multiplicity of the label `i` in the flag. -/
theorem HasDivisionStandardEnds.standardClassBasis_repr_of_hasFiniteFlag
    {M : ModuleCat.{u} R} [Module.Finite R M]
    (hM : (ExactStructure.abelian _).hasFiniteFlag
      (ObjectProperty.ofObj (standardQuotient D.P)).isoClosure M) (i : I) :
    h.standardClassBasis.repr (ExactK0.of (FGModuleCat.of R M)) i = (hM.multiplicities i : ℤ) := by
  classical
  obtain ⟨_, _, _, hl, he⟩ := hM.exists_labeling_multiplicities
  rw [h.standardClassBasis_repr_eq_card hl, he, Finsupp.sum_single_one_apply, Nat.cast_id]

end TauCeti.StratifiedAlgebras
