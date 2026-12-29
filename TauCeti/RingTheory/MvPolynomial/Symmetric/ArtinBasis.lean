/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.AdjoinVariable
public import TauCeti.RingTheory.MvPolynomial.Symmetric.AdjoinStabilizer
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.LinearAlgebra.Basis.Semilinear
public import Mathlib.RingTheory.AlgebraTower
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
public import TauCeti.Algebra.Ring.QPochhammer.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Basic

/-!
# The Artin monomial basis over symmetric polynomials

The monomials with exponent of `X i` strictly less than `n - i` form a basis of
`R[X₀, …, Xₙ₋₁]` over its symmetric subalgebra. This gives a finite free module with `n!`
basis vectors over every commutative coefficient ring, without a characteristic or domain
assumption. The generating function of the total exponents of the basis monomials is the
q-factorial `TauCeti.qFactorial`.

The construction iterates `symmetricVariablePowerBasis`, moving the first variable into the
coefficient ring through the stabilizer-algebra identification for the next step. Bases are
transported with `Module.Basis.mapₛₗ` and combined with `Module.Basis.smulTower`; variable
enumerations use `Subalgebra.equivMapSemilinear`. This is the module underlying the nilHecke
matrix-algebra description. Homogeneous projection commutes with the Artin coordinate
maps, subtracting the degree of the basis monomial from the coefficient degree. This
identifies the grading on matrices of homogeneous polynomial operators.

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

private theorem coe_firstVariableAdjoinEquiv_symm_apply
    (a : (symmetricSubalgebra (Fin n) R[X]).restrictScalars R) :
    ((firstVariableAdjoinEquiv R n).symm a : MvPolynomial (Fin (n + 1)) R) =
      (renameEquiv R (finSuccEquiv n)).symm ((optionEquivRight R (Fin n)).symm a) :=
  congrArg (renameEquiv R (finSuccEquiv n)).symm
    (coe_symmetricAdjoinEquiv_symm_apply R (Fin n) a)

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
  let f := ((renameEquiv R (finSuccEquiv n)).trans (optionEquivRight R (Fin n))).symm
  let g : MvPolynomial (Fin n) R[X] ≃ₛₗ[(e.symm : symmetricSubalgebra (Fin n) R[X] →+* E)]
      MvPolynomial (Fin (n + 1)) R :=
    { f.toAddEquiv with
      map_smul' a p := by
        -- The additive equivalence wraps the ambient inverse; scalar actions are inclusions.
        change f ((a : MvPolynomial (Fin n) R[X]) * p) =
          (e.symm a : MvPolynomial (Fin (n + 1)) R) * f p
        rw [map_mul]
        exact congrArg (fun q => q * f p)
          (coe_firstVariableAdjoinEquiv_symm_apply R n a).symm }
  exact ((symmetricVariablePowerBasis R (0 : Fin (n + 1))).basis.smulTower
    (b.mapₛₗ g)).reindex
      (Equiv.prodCongr (finCongr (symmetricVariablePowerBasis_dim (0 : Fin (n + 1))))
        (Equiv.refl ι))

private theorem artinBasisStep_apply {ι : Type*}
    (b : Basis ι (symmetricSubalgebra (Fin n) R[X]) (MvPolynomial (Fin n) R[X]))
    (a : Fin (n + 1)) (j : ι) :
    artinBasisStep R n b (a, j) =
      X 0 ^ (a : ℕ) *
        ((renameEquiv R (finSuccEquiv n)).trans (optionEquivRight R (Fin n))).symm (b j) := by
  simp [artinBasisStep, PowerBasis.basis_eq_pow, Subalgebra.smul_def]

/-- The exponent tuples of the Artin monomials, with `0 ≤ a i < n - i`. -/
abbrev ArtinExponent (n : ℕ) := (i : Fin n) → Fin (n - i.val)

/-- The zero exponent tuple is an Artin exponent for every strand count. -/
instance : Nonempty (ArtinExponent n) :=
  ⟨fun i => ⟨0, Nat.sub_pos_of_lt i.isLt⟩⟩

private def artinExponentSuccEquiv : Fin (n + 1) × ArtinExponent n ≃ ArtinExponent (n + 1) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun i =>
    finCongr (by simp))).trans (Fin.consEquiv fun i : Fin (n + 1) => Fin (n + 1 - i.val))

private theorem artinExponentSuccEquiv_symm_apply (a : ArtinExponent (n + 1)) :
    (artinExponentSuccEquiv n).symm a =
      (a 0, fun i => Fin.cast (by simp) (a i.succ)) :=
  congrArg (Equiv.prodCongr (Equiv.refl (Fin (n + 1)))
    (Equiv.piCongrRight fun i : Fin n => finCongr (by simp))).symm
    (Fin.consEquiv_symm_apply (fun i : Fin (n + 1) => Fin (n + 1 - i.val)) a)

/-- The number of bounded Artin exponent tuples is `n!`. -/
theorem card_artinExponent : Fintype.card (ArtinExponent n) = n.factorial := by
  induction n with
  | zero => simp [ArtinExponent]
  | succ n ih =>
    rw [← Fintype.card_congr (artinExponentSuccEquiv n), Fintype.card_prod, Fintype.card_fin,
      ih, Nat.factorial_succ]

/-- The generating function of the total exponents of the Artin exponent tuples is the
q-factorial `[n]_q! = ∏_(i < n) (1 + q + ⋯ + q ^ i)`. -/
theorem sum_pow_sum_artinExponent {S : Type*} [CommSemiring S] (q : S) :
    ∑ a : ArtinExponent n, q ^ ∑ i, (a i : ℕ) = qFactorial q n := by
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun (i : Fin n) (j : Fin (n - i.val)) => q ^ (j : ℕ)), qFactorial_def,
    ← Finset.prod_range_reflect, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun j => q ^ j)]
  congr 2
  omega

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
def artinMonomialBasis (R : Type*) [CommRing R] : (n : ℕ) →
    Basis (ArtinExponent n) (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R)
  | 0 => artinBasisZero R
  | n + 1 => (artinBasisStep R n (artinMonomialBasis R[X] n)).reindex
      (artinExponentSuccEquiv n)

/-- The vector indexed by `a` is the monomial with exponents `a i`. -/
@[simp] theorem artinMonomialBasis_apply (a : ArtinExponent n) :
    artinMonomialBasis R n a = ∏ i : Fin n, X i ^ (a i : ℕ) := by
  induction n generalizing R with
  | zero => simp [artinMonomialBasis, artinBasisZero]
  | succ n ih =>
    simp only [artinMonomialBasis, Basis.reindex_apply]
    rw [artinBasisStep_apply, ih, Fin.prod_univ_succ]
    simp [artinExponentSuccEquiv_symm_apply, AlgEquiv.symm_trans_apply, map_prod, map_pow]

/-- An Artin basis monomial is homogeneous for every constant weight
in an additive commutative monoid. -/
theorem artinMonomialBasis_isWeightedHomogeneous {M : Type*} [AddCommMonoid M]
    (a : ArtinExponent n) (c : M) :
    (artinMonomialBasis R n a).IsWeightedHomogeneous (fun _ ↦ c)
      (∑ i : Fin n, (a i : ℕ) • c) := by
  rw [artinMonomialBasis_apply]
  exact IsWeightedHomogeneous.prod _ _ _ fun i _ ↦
    (isWeightedHomogeneous_X R (fun _ : Fin n ↦ c) i).pow _

/-- Taking an Artin coefficient commutes with homogeneous projection, after subtracting
that Artin monomial's degree from the requested degree. -/
@[simp]
theorem artinMonomialBasis_repr_weightedHomogeneousComponent
    {M : Type*} [AddCommGroup M] (c d : M) (p : MvPolynomial (Fin n) R) (a : ArtinExponent n) :
    ((artinMonomialBasis R n).repr (weightedHomogeneousComponent (fun _ ↦ c) d p) a :
        MvPolynomial (Fin n) R) =
      weightedHomogeneousComponent (fun _ ↦ c) (d - ∑ i : Fin n, (a i : ℕ) • c)
        ((artinMonomialBasis R n).repr p a) := by
  classical
  let b := artinMonomialBasis R n
  let q (i : ArtinExponent n) : symmetricSubalgebra (Fin n) R :=
    ⟨weightedHomogeneousComponent (fun _ ↦ c) (d - ∑ j : Fin n, (i j : ℕ) • c)
      (b.repr p i), (b.repr p i).property.weightedHomogeneousComponent c _⟩
  have hm (f : MvPolynomial (Fin n) R) (i : ArtinExponent n) :
      weightedHomogeneousComponent (fun _ ↦ c) d (f * b i) =
        weightedHomogeneousComponent (fun _ ↦ c) (d - ∑ j : Fin n, (i j : ℕ) • c) f * b i := by
    let := weightedGradedAlgebra R (fun _ : Fin n ↦ c)
    have h := DirectSum.coe_decompose_mul_add_of_right_mem
      (weightedHomogeneousSubmodule R (fun _ : Fin n ↦ c))
      (a := f) (i := d - ∑ j : Fin n, (i j : ℕ) • c)
      (artinMonomialBasis_isWeightedHomogeneous R n i c)
    simpa only [sub_add_cancel, coe_decompose_weightedHomogeneousSubmodule] using h
  have hsum : weightedHomogeneousComponent (fun _ ↦ c) d p = ∑ i, q i • b i := by
    conv_lhs => rw [← b.sum_repr p]
    simp only [map_sum, Subalgebra.smul_def, smul_eq_mul, hm, q]
  rw [hsum, b.repr_sum_self]

/-- The Artin coefficient of a homogeneous polynomial has the complementary degree. -/
theorem artinMonomialBasis_repr_isWeightedHomogeneous
    {M : Type*} [AddCommGroup M]
    {p : MvPolynomial (Fin n) R} {c d : M}
    (hp : p.IsWeightedHomogeneous (fun _ ↦ c) d) (a : ArtinExponent n) :
    ((artinMonomialBasis R n).repr p a : MvPolynomial (Fin n) R).IsWeightedHomogeneous
      (fun _ ↦ c) (d - ∑ i : Fin n, (a i : ℕ) • c) := by
  classical
  have h := artinMonomialBasis_repr_weightedHomogeneousComponent R n c d p a
  rw [hp.weightedHomogeneousComponent_same] at h
  rw [h]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- Transport the Artin monomial basis along a chosen enumeration of the variables. -/
def artinMonomialBasisOfEquiv {σ : Type*} (e : Fin n ≃ σ) :
    Basis (ArtinExponent n) (symmetricSubalgebra σ R) (MvPolynomial σ R) :=
  (symmetricSubalgebra_map_renameEquiv R e) ▸
    (artinMonomialBasis R n).mapₛₗ
      ((symmetricSubalgebra (Fin n) R).equivMapSemilinear (renameEquiv R e))

/-- The transported basis has the Artin monomials in the enumerated variables. -/
@[simp] theorem artinMonomialBasisOfEquiv_apply {σ : Type*} (e : Fin n ≃ σ)
    (a : ArtinExponent n) :
    artinMonomialBasisOfEquiv R n e a = ∏ i : Fin n, X (e i) ^ (a i : ℕ) := by
  -- Eliminate the equality transporting the scalar subalgebra before evaluating the basis.
  suffices ∀ (T : Subalgebra R (MvPolynomial σ R))
      (h : (symmetricSubalgebra (Fin n) R).map (renameEquiv R e).toAlgHom = T),
      (h ▸ (artinMonomialBasis R n).mapₛₗ
        ((symmetricSubalgebra (Fin n) R).equivMapSemilinear (renameEquiv R e))) a =
          ∏ i : Fin n, X (e i) ^ (a i : ℕ) from
    this _ (symmetricSubalgebra_map_renameEquiv R e)
  intro T h
  subst T
  calc
    _ = (symmetricSubalgebra (Fin n) R).equivMapSemilinear (renameEquiv R e)
        (artinMonomialBasis R n a) := Basis.mapₛₗ_apply _ _ _
    _ = rename e (artinMonomialBasis R n a) :=
      Subalgebra.equivMapSemilinear_apply _ _ _
    _ = _ := by rw [artinMonomialBasis_apply]; simp [map_prod, map_pow]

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
