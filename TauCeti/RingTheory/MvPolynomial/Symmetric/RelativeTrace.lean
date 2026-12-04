/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.AdjoinVariable
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Symmetrizer
public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.DualBasis

/-!
# The relative trace for adjoining a variable to symmetric polynomials

Let `Λ` be the symmetric polynomials in `n` variables, and let `B = Λ[X a]`.
The coefficient of `X a ^ (n - 1)` in the power basis defines a `Λ`-linear
functional on `B`. Its multiplication pairing is perfect over every commutative
coefficient ring, including rings with zero divisors.

The dual power basis is explicit: its `i`-th vector is the evaluation at `X a`
of the symmetric root polynomial with its lowest `i + 1` coefficients removed.
Multiplying an element of `Λ[X 0]` by the descending staircase in the remaining
variables and applying the full polynomial symmetrizer gives exactly this relative
trace. These are the individual steps in the trace pairing for the complete flag
extension of the symmetric polynomials. No division by `n!` or by a variable
difference is required.

The construction reuses `AdjoinRoot.lastCoeff` and its perfect pairing through
`symmetricVariableIsAdjoinRoot`, rather than reproving duality for monic quotients.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum
  groups I*, §2.2 (the polynomial module over symmetric polynomials).
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, Chapter I, §2
  (the elementary symmetric relation).
-/

public section

noncomputable section

open MvPolynomial Module

namespace TauCeti

variable {R : Type*} [CommRing R] {n : ℕ}

variable (R) in
/-- The relative trace on the algebra obtained by adjoining `X a` to symmetric
polynomials: the last coordinate in the power basis `1, X a, …, X a ^ (n - 1)`. -/
def symmetricVariableTrace (a : Fin n) :
    Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)} →ₗ[
      symmetricSubalgebra (Fin n) R] symmetricSubalgebra (Fin n) R :=
  ((symmetricVariablePowerBasis R a).basis.reindex
    (finCongr (symmetricVariablePowerBasis_dim (R := R) a))).coord
      ⟨n - 1, by have := a.isLt; omega⟩

/-- The relative trace reads the last coordinate of the symmetric-variable power basis. -/
theorem symmetricVariableTrace_apply (a : Fin n)
    (b : Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)}) :
    symmetricVariableTrace R a b =
      ((symmetricVariablePowerBasis R a).basis.reindex
        (finCongr (symmetricVariablePowerBasis_dim (R := R) a))).repr b
          ⟨n - 1, by have := a.isLt; omega⟩ :=
  (rfl)

/-- On bounded powers the trace is zero except at the highest power, where it is one. -/
@[simp]
theorem symmetricVariableTrace_gen_pow (a : Fin n) (i : Fin n) :
    symmetricVariableTrace R a ((symmetricVariablePowerBasis R a).gen ^ (i : ℕ)) =
      if (i : ℕ) + 1 = n then 1 else 0 := by
  have hp : ((symmetricVariablePowerBasis R a).basis.reindex
      (finCongr (symmetricVariablePowerBasis_dim (R := R) a))) i =
        (symmetricVariablePowerBasis R a).gen ^ (i : ℕ) := by
    rw [Basis.reindex_apply, (symmetricVariablePowerBasis R a).basis_eq_pow]
    rfl
  rw [symmetricVariableTrace_apply, ← hp, Basis.repr_self]
  simp only [Finsupp.single_apply, Fin.ext_iff]
  have := a.isLt
  have := i.isLt
  split_ifs <;> first | rfl | omega

/-- The relative trace is the coefficient-extraction functional on the monic quotient
presentation of the symmetric-variable extension. -/
@[simp]
theorem symmetricVariableTrace_adjoinRootAlgEquiv (a : Fin n)
    (b : AdjoinRoot (symmetricRootPolynomial R n)) :
    symmetricVariableTrace R a
        ((symmetricVariableIsAdjoinRoot R a).toIsAdjoinRoot.adjoinRootAlgEquiv b) =
      AdjoinRoot.lastCoeff (monic_symmetricRootPolynomial (R := R) (n := n)) b := by
  nontriviality R
  let h := symmetricVariableIsAdjoinRoot R a
  let e : AdjoinRoot (symmetricRootPolynomial R n) ≃ₐ[symmetricSubalgebra (Fin n) R]
      (Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)}) :=
    IsAdjoinRoot.adjoinRootAlgEquiv
      (R := symmetricSubalgebra (Fin n) R)
      (S := Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)})
      h.toIsAdjoinRoot
  have he : (symmetricVariableTrace R a).comp e.toLinearMap =
      AdjoinRoot.lastCoeff h.monic := by
    apply (AdjoinRoot.powerBasis' h.monic).basis.ext
    intro i
    rw [(AdjoinRoot.powerBasis' h.monic).basis_eq_pow, AdjoinRoot.powerBasis'_gen]
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_pow,
      e, IsAdjoinRoot.adjoinRootAlgEquiv_apply_root]
    have hgen : h.root = (symmetricVariablePowerBasis R a).gen :=
      Subtype.ext (by simp [h])
    rw [hgen]
    have hi : i.val < (symmetricRootPolynomial R n).natDegree := by
      simpa only [AdjoinRoot.powerBasis'_dim] using i.isLt
    rw [AdjoinRoot.lastCoeff_root_pow h.monic hi, natDegree_symmetricRootPolynomial]
    exact symmetricVariableTrace_gen_pow a
      ⟨i, by simpa only [natDegree_symmetricRootPolynomial] using hi⟩
  exact LinearMap.congr_fun he b

/-- Evaluation followed by the relative trace is the last coefficient of the remainder
modulo the symmetric root polynomial. -/
@[simp]
theorem symmetricVariableTrace_aeval (a : Fin n)
    (p : Polynomial (symmetricSubalgebra (Fin n) R)) :
    symmetricVariableTrace R a
        (Polynomial.aeval (symmetricVariablePowerBasis R a).gen p) =
      (p %ₘ symmetricRootPolynomial R n).coeff (n - 1) := by
  nontriviality R
  have h := symmetricVariableTrace_adjoinRootAlgEquiv (R := R) a
    (AdjoinRoot.mk (symmetricRootPolynomial R n) p)
  have hgen : (symmetricVariableIsAdjoinRoot R a).root =
      (symmetricVariablePowerBasis R a).gen := Subtype.ext (by simp)
  simpa only [IsAdjoinRoot.adjoinRootAlgEquiv_apply_mk, AdjoinRoot.lastCoeff_mk,
    natDegree_symmetricRootPolynomial, ← IsAdjoinRoot.aeval_root_eq_map
      (R := symmetricSubalgebra (Fin n) R)
      (S := Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)})
      (symmetricVariableIsAdjoinRoot R a).toIsAdjoinRoot, hgen] using h

/-- The relative multiplication pairing on `Λ[X a]` is perfect over `Λ`, with no
nonzero-ring, domain or separability hypothesis. -/
instance isPerfPair_symmetricVariableTrace (a : Fin n) :
    ((LinearMap.mul (symmetricSubalgebra (Fin n) R) _).compr₂
      (symmetricVariableTrace R a)).IsPerfPair := by
  let h := symmetricVariableIsAdjoinRoot R a
  let e : AdjoinRoot (symmetricRootPolynomial R n) ≃ₐ[symmetricSubalgebra (Fin n) R]
      (Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)}) :=
    IsAdjoinRoot.adjoinRootAlgEquiv
      (R := symmetricSubalgebra (Fin n) R)
      (S := Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)})
      h.toIsAdjoinRoot
  apply LinearMap.IsPerfPair.congr
    (p := (LinearMap.mul _ _).compr₂ (AdjoinRoot.lastCoeff h.monic))
    e.symm.toLinearEquiv e.symm.toLinearEquiv
  apply LinearMap.ext
  intro b
  apply LinearMap.ext
  intro c
  simp [e, h, ← map_mul, symmetricVariableTrace_adjoinRootAlgEquiv]

variable (R) in
/-- The basis trace-dual to `1, X a, …, X a ^ (n - 1)` in the symmetric-variable
extension. Its vectors are the evaluated Horner tails of the symmetric root polynomial. -/
def symmetricVariableDualBasis (a : Fin n) :
    Basis (Fin n) (symmetricSubalgebra (Fin n) R)
      (Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)}) :=
  (symmetricVariableTrace R a).traceDualBasis
    ((symmetricVariablePowerBasis R a).basis.reindex
      (finCongr (symmetricVariablePowerBasis_dim (R := R) a)))

/-- Pairing with the dual basis extracts the corresponding power-basis coordinate. -/
@[simp]
theorem symmetricVariableTrace_dualBasis_mul (a : Fin n) (i : Fin n)
    (b : Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)}) :
    symmetricVariableTrace R a (symmetricVariableDualBasis R a i * b) =
      ((symmetricVariablePowerBasis R a).basis.reindex
        (finCongr (symmetricVariablePowerBasis_dim (R := R) a))).repr b i :=
  LinearMap.traceDualBasis_mul _ _ _ _

/-- The dual power basis is given by the Horner tails of the monic relation. -/
theorem symmetricVariableDualBasis_apply (a : Fin n) (i : Fin n) :
    symmetricVariableDualBasis R a i =
      Polynomial.aeval (symmetricVariablePowerBasis R a).gen
        (Polynomial.divX^[i.val + 1] (symmetricRootPolynomial R n)) := by
  nontriviality R
  let h := symmetricVariableIsAdjoinRoot R a
  let e : AdjoinRoot (symmetricRootPolynomial R n) ≃ₐ[symmetricSubalgebra (Fin n) R]
      (Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)}) :=
    IsAdjoinRoot.adjoinRootAlgEquiv
      (R := symmetricSubalgebra (Fin n) R)
      (S := Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)})
      h.toIsAdjoinRoot
  apply ((LinearMap.mul _ _).compr₂ (symmetricVariableTrace R a)).toPerfPair.injective
  apply ((symmetricVariablePowerBasis R a).basis.reindex
        (finCongr (symmetricVariablePowerBasis_dim (R := R) a))).ext
  intro j
  simp only [LinearMap.toPerfPair_apply, LinearMap.compr₂_apply, LinearMap.mul_apply_apply,
    symmetricVariableTrace_dualBasis_mul, Basis.repr_self]
  rw [Basis.reindex_apply, (symmetricVariablePowerBasis R a).basis_eq_pow]
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
  have hj : j.val < (symmetricRootPolynomial R n).natDegree := by
    simpa only [natDegree_symmetricRootPolynomial] using j.isLt
  have he : Polynomial.aeval (symmetricVariablePowerBasis R a).gen
        (Polynomial.divX^[i.val + 1] (symmetricRootPolynomial R n)) *
        (symmetricVariablePowerBasis R a).gen ^ j.val =
      e (AdjoinRoot.mk (symmetricRootPolynomial R n)
        (Polynomial.divX^[i.val + 1] (symmetricRootPolynomial R n)) *
          AdjoinRoot.root (symmetricRootPolynomial R n) ^ j.val) := by
    have hgen : h.root = (symmetricVariablePowerBasis R a).gen :=
      Subtype.ext (by simp [h])
    rw [map_mul, map_pow]
    simp only [e, IsAdjoinRoot.adjoinRootAlgEquiv_apply_mk,
      IsAdjoinRoot.adjoinRootAlgEquiv_apply_root,
      ← IsAdjoinRoot.aeval_root_eq_map
        (R := symmetricSubalgebra (Fin n) R)
        (S := Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)})
        h.toIsAdjoinRoot, hgen]
  rw [he, symmetricVariableTrace_adjoinRootAlgEquiv, Function.iterate_succ_apply,
    AdjoinRoot.lastCoeff_mk_iterate_divX_mul_root_pow _ _ hj]
  simp only [Finsupp.single_apply, Fin.ext_iff, eq_comm]

/-- On the intermediate symmetric-variable algebra the full symmetrizer, with the
remaining-variable staircase inserted, is exactly the relative trace. -/
theorem coe_symmetricVariableTrace_zero_eq_symmetrizer
    (b : Algebra.adjoin (symmetricSubalgebra (Fin (n + 1)) R)
      {(X 0 : MvPolynomial (Fin (n + 1)) R)}) :
    (symmetricVariableTrace R 0 b : MvPolynomial (Fin (n + 1)) R) =
      symmetrizer (n + 1) R
        ((b : MvPolynomial (Fin (n + 1)) R) *
          ∏ j : Fin n, X j.succ ^ (n - (j.val + 1))) := by
  let L := (symmetrizerLinear (n + 1) R).comp
    ((LinearMap.mulRight (symmetricSubalgebra (Fin (n + 1)) R)
      (∏ j : Fin n, (X j.succ : MvPolynomial (Fin (n + 1)) R) ^ (n - (j.val + 1)))).comp
        (Algebra.adjoin (symmetricSubalgebra (Fin (n + 1)) R)
          {(X 0 : MvPolynomial (Fin (n + 1)) R)}).val.toLinearMap)
  have he : symmetricVariableTrace R (0 : Fin (n + 1)) = L := by
    apply (symmetricVariablePowerBasis R (0 : Fin (n + 1))).basis.ext
    intro i
    rw [(symmetricVariablePowerBasis R (0 : Fin (n + 1))).basis_eq_pow]
    have hi : i.val < n + 1 := by
      simpa only [symmetricVariablePowerBasis_dim] using i.isLt
    have ht := symmetricVariableTrace_gen_pow (R := R) (0 : Fin (n + 1)) ⟨i, hi⟩
    apply Subtype.ext
    simp only [L, LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply,
      Subalgebra.val_apply, coe_symmetrizerLinear, Subalgebra.coe_pow,
      coe_symmetricVariablePowerBasis_gen]
    rw [ht, symmetrizer_X_zero_pow_mul_staircase (R := R) ⟨i, hi⟩]
    split_ifs <;> simp_all
  simpa only [L, LinearMap.comp_apply, LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply, Subalgebra.val_apply, coe_symmetrizerLinear] using
      congrArg Subtype.val (LinearMap.congr_fun he b)

end TauCeti
