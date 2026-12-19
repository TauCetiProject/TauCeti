/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.KLR.PolynomialNilCoxeter.Basic
public import TauCeti.RepresentationTheory.KLR.Polynomial.Content
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The polynomial–nilCoxeter algebra of fixed content

For a content `ν`, permutations move both the strand variables and the labels in `Seq ν`.
The skew nilCoxeter algebra for this action has terms `f e(i) T_w` with the product
prescribed by matching colour sequences and adding Coxeter lengths. Its monomial–permutation
basis is the model for the basis of the crossing-associated graded of `R(ν)`.

The construction uses the existing regular skew nilCoxeter algebra. Unlike the full product
on all sequences for infinitely many colours, its polynomial coefficient algebra has finitely
many summands for every colour type. Restriction from the all-sequence model is surjective
and preserves its standard terms. Over a commutative ring the fixed-content model is finite free
over invariant polynomial families, with rank `(ν.degree!)²` when the ring is nonzero.
No Cartan datum or crossing parameters are needed.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial Module

variable {I : Type*}

section Semiring

variable (ν : I →₀ ℕ) (k : Type*) [CommSemiring k]

/-- Permutations act simultaneously on strand variables and sequences of content `ν`. -/
def contentSequencePolynomialAction : Equiv.Perm (Fin ν.degree) →*
    ((Seq ν → MvPolynomial (Fin ν.degree) k) ≃ₐ[k]
      (Seq ν → MvPolynomial (Fin ν.degree) k)) where
  toFun w :=
    (AlgEquiv.piCongrRight fun _ : Seq ν => MvPolynomial.renameEquiv k w).trans
      (AlgEquiv.piCongrLeft' k (fun _ : Seq ν => MvPolynomial (Fin ν.degree) k)
        (MulAction.toPerm w))
  map_one' := by ext f i; simp [MulAction.toPerm]
  map_mul' w v := by
    ext f i
    simp [MulAction.toPerm, rename_rename, mul_smul]

/-- The value on a target sequence is the renamed polynomial at its inverse translate. -/
@[simp]
theorem contentSequencePolynomialAction_apply (w : Equiv.Perm (Fin ν.degree))
    (f : Seq ν → MvPolynomial (Fin ν.degree) k) (i : Seq ν) :
    contentSequencePolynomialAction ν k w f i = rename w (f (w⁻¹ • i)) := (rfl)

open Classical in
/-- The action carries a single summand to the permuted sequence. -/
@[simp]
theorem contentSequencePolynomialAction_single (w : Equiv.Perm (Fin ν.degree))
    (i : Seq ν) (p : MvPolynomial (Fin ν.degree) k) :
    contentSequencePolynomialAction ν k w (Pi.single i p) =
      Pi.single (w • i) (rename w p) := by
  classical
  ext j
  simp only [contentSequencePolynomialAction_apply, Pi.single_apply,
    inv_smul_eq_iff]
  split_ifs <;> simp_all

/-- The fixed-content polynomial–nilCoxeter algebra, with its regular-operator realization. -/
abbrev contentPolynomialNilCoxeterAlgebra :=
  (permCoxeterSystem ν.degree).skewNilCoxeterAlgebra (contentSequencePolynomialAction ν k)

/-- A polynomial on one sequence summand followed by the standard nilCoxeter element. -/
def contentPolynomialNilCoxeterTerm (i : Seq ν) (w : Equiv.Perm (Fin ν.degree)) :
    MvPolynomial (Fin ν.degree) k →ₗ[k] contentPolynomialNilCoxeterAlgebra ν k := by
  classical
  exact (LinearMap.single k (fun _ : Seq ν => MvPolynomial (Fin ν.degree) k) i).smulRight
    ((permCoxeterSystem ν.degree).skewNilCoxeterT (contentSequencePolynomialAction ν k) w)

open Classical in
/-- A term is a single polynomial coefficient times a standard nilCoxeter element. -/
theorem contentPolynomialNilCoxeterTerm_apply (i : Seq ν) (w : Equiv.Perm (Fin ν.degree))
    (p : MvPolynomial (Fin ν.degree) k) :
    contentPolynomialNilCoxeterTerm ν k i w p =
      (Pi.single i p : Seq ν → MvPolynomial (Fin ν.degree) k) •
        (permCoxeterSystem ν.degree).skewNilCoxeterT (contentSequencePolynomialAction ν k) w := by
  classical
  rfl

open Classical in
/-- Terms multiply precisely when their intermediate labels match and their lengths add. -/
theorem contentPolynomialNilCoxeterTerm_mul (i j : Seq ν)
    (u v : Equiv.Perm (Fin ν.degree)) (p q : MvPolynomial (Fin ν.degree) k) :
    contentPolynomialNilCoxeterTerm ν k i u p * contentPolynomialNilCoxeterTerm ν k j v q =
      if (permCoxeterSystem ν.degree).length (u * v) =
          (permCoxeterSystem ν.degree).length u + (permCoxeterSystem ν.degree).length v ∧
          i = u • j then
        contentPolynomialNilCoxeterTerm ν k i (u * v) (p * rename u q) else 0 := by
  classical
  rw [contentPolynomialNilCoxeterTerm_apply, contentPolynomialNilCoxeterTerm_apply,
    CoxeterSystem.smul_skewNilCoxeterT_mul_smul_skewNilCoxeterT,
    contentSequencePolynomialAction_single, ← Pi.single_mul_left]
  split_ifs <;> simp_all [contentPolynomialNilCoxeterTerm_apply]

/-- Monomials on single sequence summands followed by permutations form a basis. -/
def contentPolynomialNilCoxeterBasis :
    Basis ((Σ _ : Seq ν, Fin ν.degree →₀ ℕ) × Equiv.Perm (Fin ν.degree)) k
      (contentPolynomialNilCoxeterAlgebra ν k) :=
  (Pi.basis fun _ : Seq ν => MvPolynomial.basisMonomials (Fin ν.degree) k).smulTower
    ((permCoxeterSystem ν.degree).skewNilCoxeterBasis (contentSequencePolynomialAction ν k))

/-- The basis vectors are the monomial–permutation terms. -/
@[simp]
theorem contentPolynomialNilCoxeterBasis_apply (i : Seq ν) (a : Fin ν.degree →₀ ℕ)
    (w : Equiv.Perm (Fin ν.degree)) :
    contentPolynomialNilCoxeterBasis ν k (⟨i, a⟩, w) =
      contentPolynomialNilCoxeterTerm ν k i w (monomial a 1) := by
  classical
  simp [contentPolynomialNilCoxeterBasis, contentPolynomialNilCoxeterTerm_apply]

section Restriction

/-- Restrict the coefficients and embed them in the fixed-content model. -/
private def restrictedNilCoxeterCoeff :
    ((Fin ν.degree → I) → MvPolynomial (Fin ν.degree) k) →ₐ[k]
      contentPolynomialNilCoxeterAlgebra ν k :=
  ((permCoxeterSystem ν.degree).skewNilCoxeterCoeff (contentSequencePolynomialAction ν k)).comp
    (AlgHom.pi fun i : Seq ν =>
      Pi.evalAlgHom k (fun _ : Fin ν.degree → I => MvPolynomial (Fin ν.degree) k) i)

private theorem restrictedNilCoxeterCoeff_action (w : Equiv.Perm (Fin ν.degree))
    (f : (Fin ν.degree → I) → MvPolynomial (Fin ν.degree) k) :
    restrictedNilCoxeterCoeff ν k (sequencePolynomialAction k I ν.degree w f) =
      (permCoxeterSystem ν.degree).skewNilCoxeterCoeff (contentSequencePolynomialAction ν k)
        (contentSequencePolynomialAction ν k w (fun i : Seq ν => f i)) := by
  unfold restrictedNilCoxeterCoeff
  simp only [AlgHom.comp_apply]
  congr 1
  funext i
  simp only [AlgHom.pi_apply, Pi.evalAlgHom_apply, sequencePolynomialAction_apply,
    contentSequencePolynomialAction_apply]
  congr 2

/-- Restriction of the all-sequence polynomial–nilCoxeter model to one content.
It restricts coefficient families and preserves the standard nilCoxeter elements. -/
def restrictPolynomialNilCoxeter : polynomialNilCoxeterAlgebra k I ν.degree →ₐ[k]
    contentPolynomialNilCoxeterAlgebra ν k :=
  (permCoxeterSystem ν.degree).skewNilCoxeterLift (sequencePolynomialAction k I ν.degree)
    (restrictedNilCoxeterCoeff ν k)
    ((permCoxeterSystem ν.degree).skewNilCoxeterT (contentSequencePolynomialAction ν k))
    (CoxeterSystem.skewNilCoxeterT_one ..)
    (fun u v => CoxeterSystem.skewNilCoxeterT_mul _ _ u v)
    (fun w f => by
      rw [restrictedNilCoxeterCoeff_action]
      exact (permCoxeterSystem ν.degree).skewNilCoxeterT_mul_skewNilCoxeterCoeff
        (contentSequencePolynomialAction ν k) w (fun i : Seq ν => f i))

/-- Restriction keeps a polynomial family's values at sequences of the prescribed content. -/
@[simp]
theorem restrictPolynomialNilCoxeter_skewNilCoxeterCoeff
    (f : (Fin ν.degree → I) → MvPolynomial (Fin ν.degree) k) :
    restrictPolynomialNilCoxeter ν k
        ((permCoxeterSystem ν.degree).skewNilCoxeterCoeff
          (sequencePolynomialAction k I ν.degree) f) =
      (permCoxeterSystem ν.degree).skewNilCoxeterCoeff (contentSequencePolynomialAction ν k)
        (fun i : Seq ν => f i) :=
  CoxeterSystem.skewNilCoxeterLift_skewNilCoxeterCoeff ..

/-- Restriction preserves a standard nilCoxeter element. -/
@[simp]
theorem restrictPolynomialNilCoxeter_skewNilCoxeterT (w : Equiv.Perm (Fin ν.degree)) :
    restrictPolynomialNilCoxeter ν k
        ((permCoxeterSystem ν.degree).skewNilCoxeterT (sequencePolynomialAction k I ν.degree) w) =
      (permCoxeterSystem ν.degree).skewNilCoxeterT (contentSequencePolynomialAction ν k) w :=
  CoxeterSystem.skewNilCoxeterLift_skewNilCoxeterT ..

open Classical in
/-- Restriction sends a term with a fixed-content label to the corresponding fixed-content term. -/
@[simp]
theorem restrictPolynomialNilCoxeter_polynomialNilCoxeterTerm (i : Seq ν)
    (w : Equiv.Perm (Fin ν.degree))
    (p : MvPolynomial (Fin ν.degree) k) :
    restrictPolynomialNilCoxeter ν k (polynomialNilCoxeterTerm k I ν.degree i w p) =
      contentPolynomialNilCoxeterTerm ν k i w p := by
  classical
  rw [polynomialNilCoxeterTerm_apply, contentPolynomialNilCoxeterTerm_apply,
    ← CoxeterSystem.skewNilCoxeterCoeff_mul, map_mul,
    restrictPolynomialNilCoxeter_skewNilCoxeterCoeff, restrictPolynomialNilCoxeter_skewNilCoxeterT,
    CoxeterSystem.skewNilCoxeterCoeff_mul]
  congr 1
  ext j
  simp only [Pi.single_apply]
  have h : (j : Fin ν.degree → I) = i ↔ j = i := Subtype.val_injective.eq_iff
  simp only [h]

/-- Every fixed-content term, hence every element of the model, lifts to the all-sequence model. -/
theorem restrictPolynomialNilCoxeter_surjective :
    Function.Surjective (restrictPolynomialNilCoxeter ν k) := by
  suffices h : LinearMap.range (restrictPolynomialNilCoxeter ν k).toLinearMap = ⊤ from
    LinearMap.range_eq_top.mp h
  rw [eq_top_iff, ← (contentPolynomialNilCoxeterBasis ν k).span_eq, Submodule.span_le]
  rintro _ ⟨⟨⟨i, a⟩, w⟩, rfl⟩
  exact ⟨polynomialNilCoxeterTerm k I ν.degree i w (monomial a 1), by simp⟩

end Restriction

end Semiring

section Ring

variable (ν : I →₀ ℕ) (k : Type*) [CommRing k]

/-- The fixed-content polynomial–nilCoxeter model is free over invariant polynomial families. -/
instance instFreeContentPolynomialNilCoxeter :
    Free (contentPolynomialInvariants ν k) (contentPolynomialNilCoxeterAlgebra ν k) :=
  .of_basis ((Free.chooseBasis (contentPolynomialInvariants ν k)
    (Seq ν → MvPolynomial (Fin ν.degree) k)).smulTower
      ((permCoxeterSystem ν.degree).skewNilCoxeterBasis (contentSequencePolynomialAction ν k)))

/-- The fixed-content model is finite over invariant polynomial families. -/
instance instFiniteContentPolynomialNilCoxeter :
    Module.Finite (contentPolynomialInvariants ν k) (contentPolynomialNilCoxeterAlgebra ν k) :=
  Module.Finite.trans (Seq ν → MvPolynomial (Fin ν.degree) k) _

/-- Over a nonzero ring the model has rank `(ν.degree!)²` over invariant polynomial families. -/
@[simp]
theorem finrank_contentPolynomialNilCoxeter [Nontrivial k] :
    finrank (contentPolynomialInvariants ν k) (contentPolynomialNilCoxeterAlgebra ν k) =
      ν.degree.factorial ^ 2 := by
  rw [← Module.finrank_mul_finrank (contentPolynomialInvariants ν k)
    (Seq ν → MvPolynomial (Fin ν.degree) k), finrank_contentPolynomialInvariants,
    finrank_eq_nat_card_basis ((permCoxeterSystem ν.degree).skewNilCoxeterBasis
      (contentSequencePolynomialAction ν k)), Nat.card_perm, Nat.card_fin, pow_two]

end Ring

end TauCeti.KLR
