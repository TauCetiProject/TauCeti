/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.AdjoinVariable
public import TauCeti.RingTheory.MvPolynomial.Symmetric.AdjoinStabilizer
public import TauCeti.LinearAlgebra.Basis.Semilinear
public import Mathlib.RingTheory.AlgebraTower

/-!
# The Artin monomial basis over symmetric polynomials

The monomials with exponent of `X i` strictly less than `n - i` form a basis of
`R[X₀, …, Xₙ₋₁]` over its symmetric subalgebra. This gives a finite free module with `n!`
basis vectors over every commutative coefficient ring, without a characteristic or domain
assumption.

The construction iterates `symmetricVariablePowerBasis`, moving the first variable into the
coefficient ring through the stabilizer-algebra identification for the next step. Bases are
transported with `Module.Basis.mapₛₗ` and combined with `Module.Basis.smulTower`. This is the module
underlying the nilHecke matrix-algebra description.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 (the bounded monomial basis over symmetric polynomials).
-/

public section

noncomputable section

open MvPolynomial Module
open scoped Polynomial

namespace TauCeti

variable (R : Type*) [CommRing R] (n : ℕ)

private def firstVariableEquiv :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] MvPolynomial (Fin n) R[X] :=
  (renameEquiv R (finSuccEquiv n)).trans (optionEquivRight R (Fin n))

private theorem map_firstVariable_adjoin :
    ((Algebra.adjoin (symmetricSubalgebra (Fin (n + 1)) R) {X 0}).restrictScalars R).map
        (renameEquiv R (finSuccEquiv n)).toAlgHom =
      symmetricSubalgebra (Option (Fin n)) R ⊔ Algebra.adjoin R {X none} := by
  simp only [Algebra.restrictScalars_adjoin, Algebra.adjoin_union, Algebra.adjoin_eq,
    Algebra.map_sup, symmetricSubalgebra_map_renameEquiv, AlgHom.map_adjoin_singleton,
    AlgEquiv.coe_toAlgHom, renameEquiv_apply, rename_X, finSuccEquiv_zero]

private def firstVariableAdjoinEquiv :
    Algebra.adjoin (symmetricSubalgebra (Fin (n + 1)) R)
        {(X 0 : MvPolynomial (Fin (n + 1)) R)} ≃ₐ[R]
      (symmetricSubalgebra (Fin n) R[X]).restrictScalars R :=
  (((renameEquiv R (finSuccEquiv n)).subalgebraMap _).trans
    (Subalgebra.equivOfEq _ _ (map_firstVariable_adjoin R n))).trans
      (symmetricAdjoinEquiv R (Fin n))

private def artinBasisStep {ι : Type*}
    (b : Basis ι (symmetricSubalgebra (Fin n) R[X]) (MvPolynomial (Fin n) R[X])) :
    Basis (Fin (n + 1) × ι) (symmetricSubalgebra (Fin (n + 1)) R)
      (MvPolynomial (Fin (n + 1)) R) := by
  let E := Algebra.adjoin (symmetricSubalgebra (Fin (n + 1)) R)
    {(X 0 : MvPolynomial (Fin (n + 1)) R)}
  let e : E ≃+* symmetricSubalgebra (Fin n) R[X] :=
    (firstVariableAdjoinEquiv R n).toRingEquiv
  letI := RingHomInvPair.of_ringEquiv e
  letI := RingHomInvPair.of_ringEquiv_symm e
  let f : MvPolynomial (Fin n) R[X] ≃ₛₗ[(e.symm : symmetricSubalgebra (Fin n) R[X] →+* E)]
      MvPolynomial (Fin (n + 1)) R :=
    { (firstVariableEquiv R n).symm.toAddEquiv with
      map_smul' a p := by
        -- The additive equivalence wraps the ambient inverse; scalar actions are inclusions.
        change (firstVariableEquiv R n).symm ((a : MvPolynomial (Fin n) R[X]) * p) =
          (e.symm a : MvPolynomial (Fin (n + 1)) R) * (firstVariableEquiv R n).symm p
        have ha : (e.symm a : MvPolynomial (Fin (n + 1)) R) =
            (firstVariableEquiv R n).symm (a : MvPolynomial (Fin n) R[X]) := by
          -- Align the restricted-scalar subtype with the domain of the algebra equivalence.
          change ((firstVariableAdjoinEquiv R n).symm a : MvPolynomial (Fin (n + 1)) R) = _
          unfold firstVariableAdjoinEquiv
          erw [AlgEquiv.symm_trans_apply, AlgEquiv.symm_trans_apply,
            AlgEquiv.subalgebraMap_symm_apply_coe]
          simp only [Subalgebra.equivOfEq_symm, Subalgebra.equivOfEq_apply]
          erw [coe_symmetricAdjoinEquiv_symm_apply]
          simp [firstVariableEquiv, AlgEquiv.symm_trans_apply]
        rw [ha, map_mul] }
  exact ((symmetricVariablePowerBasis R (0 : Fin (n + 1))).basis.smulTower
    (b.mapₛₗ f)).reindex
      (Equiv.prodCongr (finCongr (symmetricVariablePowerBasis_dim (0 : Fin (n + 1))))
        (Equiv.refl ι))

private theorem artinBasisStep_apply {ι : Type*}
    (b : Basis ι (symmetricSubalgebra (Fin n) R[X]) (MvPolynomial (Fin n) R[X]))
    (a : Fin (n + 1)) (j : ι) :
    artinBasisStep R n b (a, j) =
      X 0 ^ (a : ℕ) * (firstVariableEquiv R n).symm (b j) := by
  simp [artinBasisStep, PowerBasis.basis_eq_pow, Subalgebra.smul_def]

/-- The exponent tuples of the Artin monomials, with `0 ≤ a i < n - i`. -/
abbrev ArtinExponent (n : ℕ) := (i : Fin n) → Fin (n - i.val)

private def artinExponentSuccEquiv : Fin (n + 1) × ArtinExponent n ≃ ArtinExponent (n + 1) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun i =>
    finCongr (by simp))).trans (Fin.consEquiv fun i : Fin (n + 1) => Fin (n + 1 - i.val))

private theorem artinExponentSuccEquiv_symm_apply (a : ArtinExponent (n + 1)) :
    (artinExponentSuccEquiv n).symm a =
      (a 0, fun i => Fin.cast (by simp) (a i.succ)) := by
  unfold artinExponentSuccEquiv
  erw [Equiv.symm_trans_apply]
  erw [Fin.consEquiv_symm_apply]
  ext
  · rfl
  · simp [Equiv.piCongrRight_symm_apply, Fin.tail]

/-- The number of bounded Artin exponent tuples is `n!`. -/
theorem card_artinExponent : Fintype.card (ArtinExponent n) = n.factorial := by
  induction n with
  | zero => simp [ArtinExponent]
  | succ n ih =>
    rw [← Fintype.card_congr (artinExponentSuccEquiv n), Fintype.card_prod, Fintype.card_fin,
      ih, Nat.factorial_succ]

private def artinBasisZero :
    Basis (ArtinExponent 0) (symmetricSubalgebra (Fin 0) R) (MvPolynomial (Fin 0) R) := by
  let e : symmetricSubalgebra (Fin 0) R ≃ₐ[symmetricSubalgebra (Fin 0) R]
      MvPolynomial (Fin 0) R :=
    AlgEquiv.ofBijective (Algebra.ofId _ _) ⟨Subtype.val_injective, fun p =>
      ⟨⟨p, fun w => by
        have hw : w = Equiv.refl _ := Subsingleton.elim _ _
        simp [hw]⟩, rfl⟩⟩
  exact (Basis.singleton (ArtinExponent 0) _).map e.toLinearEquiv

/-- The Artin monomial basis of the polynomial ring over its symmetric subalgebra.
Its exponent tuples satisfy `a i < n - i`; its vectors are given by
`artinMonomialBasis_apply`. -/
def artinMonomialBasis : (n : ℕ) → (R : Type*) → [CommRing R] →
    Basis (ArtinExponent n) (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R)
  | 0, R, _ => artinBasisZero R
  | n + 1, R, _ => (artinBasisStep R n (artinMonomialBasis n R[X])).reindex
      (artinExponentSuccEquiv n)

/-- The vector indexed by `a` is the monomial with exponents `a i`. -/
@[simp] theorem artinMonomialBasis_apply (a : ArtinExponent n) :
    artinMonomialBasis n R a = ∏ i : Fin n, X i ^ (a i : ℕ) := by
  induction n generalizing R with
  | zero => simp [artinMonomialBasis, artinBasisZero]
  | succ n ih =>
    simp only [artinMonomialBasis, Basis.reindex_apply]
    rw [artinBasisStep_apply, ih, Fin.prod_univ_succ]
    simp [artinExponentSuccEquiv_symm_apply, firstVariableEquiv, map_prod, map_pow]

/-- Transport the Artin monomial basis along a chosen enumeration of the variables. -/
def artinMonomialBasisOfEquiv {σ : Type*} (e : Fin n ≃ σ) :
    Basis (ArtinExponent n) (symmetricSubalgebra σ R) (MvPolynomial σ R) := by
  let eS := (renameSymmetricSubalgebra (R := R) e).toRingEquiv
  letI := RingHomInvPair.of_ringEquiv eS
  letI := RingHomInvPair.of_ringEquiv_symm eS
  let f : MvPolynomial (Fin n) R ≃ₛₗ[
      (eS : symmetricSubalgebra (Fin n) R →+* symmetricSubalgebra σ R)] MvPolynomial σ R :=
    { (renameEquiv R e).toAddEquiv with
      map_smul' a p := by
        -- Scalar multiplication by a subalgebra element is ambient multiplication.
        change rename e ((a : MvPolynomial (Fin n) R) * p) =
          (eS a : MvPolynomial σ R) * rename e p
        simp [eS] }
  exact (artinMonomialBasis n R).mapₛₗ f

/-- The transported basis has the Artin monomials in the enumerated variables. -/
@[simp] theorem artinMonomialBasisOfEquiv_apply {σ : Type*} (e : Fin n ≃ σ)
    (a : ArtinExponent n) :
    artinMonomialBasisOfEquiv R n e a = ∏ i : Fin n, X (e i) ^ (a i : ℕ) := by
  let eS := (renameSymmetricSubalgebra (R := R) e).toRingEquiv
  let := RingHomInvPair.of_ringEquiv eS
  let := RingHomInvPair.of_ringEquiv_symm eS
  unfold artinMonomialBasisOfEquiv
  rw [Basis.mapₛₗ_apply]
  -- The transported linear equivalence has exactly the ambient renaming as its function.
  change rename e (artinMonomialBasis n R a) = _
  simp [map_prod, map_pow]

variable (σ : Type*) [Finite σ]

/-- Polynomials form a free module over symmetric polynomials. -/
instance : Module.Free (symmetricSubalgebra σ R) (MvPolynomial σ R) :=
  .of_basis (artinMonomialBasisOfEquiv R _ (Finite.equivFin σ).symm)

/-- Polynomials are finite over symmetric polynomials. -/
instance : Module.Finite (symmetricSubalgebra σ R) (MvPolynomial σ R) :=
  Module.Finite.of_basis (artinMonomialBasisOfEquiv R _ (Finite.equivFin σ).symm)

/-- Over a nonzero ring, the rank over symmetric polynomials is the factorial of the
number of variables. -/
@[simp] theorem finrank_symmetricSubalgebra_mvPolynomial [Nontrivial R] :
    Module.finrank (symmetricSubalgebra σ R) (MvPolynomial σ R) = (Nat.card σ).factorial := by
  rw [Module.finrank_eq_card_basis
    (artinMonomialBasisOfEquiv R _ (Finite.equivFin σ).symm), card_artinExponent]

end TauCeti
