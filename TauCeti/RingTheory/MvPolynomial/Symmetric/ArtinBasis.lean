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
        (firstVariableEquiv R n).toAlgHom =
      (symmetricSubalgebra (Fin n) R[X]).restrictScalars R := by
  have hr : (symmetricSubalgebra (Fin (n + 1)) R).map
      (renameEquiv R (finSuccEquiv n)).toAlgHom =
      symmetricSubalgebra (Option (Fin n)) R := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq.rename (finSuccEquiv n)
    · intro hp
      refine ⟨rename (finSuccEquiv n).symm p, hp.rename _, ?_⟩
      simp
  rw [Algebra.restrictScalars_adjoin, Algebra.adjoin_union, Algebra.adjoin_eq]
  -- Subalgebra.map composes through the two coordinate equivalences.
  have he : (firstVariableEquiv R n).toAlgHom =
      (optionEquivRight R (Fin n)).toAlgHom.comp
        (renameEquiv R (finSuccEquiv n)).toAlgHom := rfl
  rw [he, ← Subalgebra.map_map,
    Algebra.map_sup, hr, AlgHom.map_adjoin_singleton]
  simp only [AlgEquiv.coe_toAlgHom, renameEquiv_apply, rename_X, finSuccEquiv_zero]
  rw [symmetricSubalgebra_sup_adjoin_X_none_eq_comap,
    Subalgebra.map_comap_eq_self_of_surjective (AlgEquiv.surjective _) _]

private def firstVariableAdjoinEquiv :
    Algebra.adjoin (symmetricSubalgebra (Fin (n + 1)) R)
        {(X 0 : MvPolynomial (Fin (n + 1)) R)} ≃ₐ[R]
      (symmetricSubalgebra (Fin n) R[X]).restrictScalars R :=
  ((firstVariableEquiv R n).subalgebraMap _).trans
    (Subalgebra.equivOfEq _ _ (map_firstVariable_adjoin R n))

private theorem coe_firstVariableAdjoinEquiv (p) :
    (firstVariableAdjoinEquiv R n p : MvPolynomial (Fin n) R[X]) =
      firstVariableEquiv R n p := (rfl)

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
        apply (firstVariableEquiv R n).injective
        simp only [map_mul, AlgEquiv.apply_symm_apply]
        rw [← coe_firstVariableAdjoinEquiv]
        exact congrArg (fun q : (symmetricSubalgebra (Fin n) R[X]).restrictScalars R =>
          (q : MvPolynomial (Fin n) R[X]) * p)
          ((firstVariableAdjoinEquiv R n).apply_symm_apply a).symm }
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
    have h₀ : ((artinExponentSuccEquiv n).symm a).1 = a 0 := rfl
    have hs (i : Fin n) : (((artinExponentSuccEquiv n).symm a).2 i : ℕ) =
        (a i.succ : ℕ) := rfl
    simp [h₀, hs, firstVariableEquiv, map_prod, map_pow]

/-- Polynomials form a free module over symmetric polynomials. -/
instance : Module.Free (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R) :=
  .of_basis (artinMonomialBasis n R)

/-- Polynomials are finite over symmetric polynomials. -/
instance : Module.Finite (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R) :=
  Module.Finite.of_basis (artinMonomialBasis n R)

/-- Over a nonzero ring the polynomial ring has rank `n!` over its symmetric subalgebra. -/
@[simp] theorem finrank_symmetricSubalgebra [Nontrivial R] :
    Module.finrank (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R) = n.factorial := by
  rw [Module.finrank_eq_card_basis (artinMonomialBasis n R), card_artinExponent]

end TauCeti
