/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Discriminant
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.RingTheory.IsAdjoinRoot
public import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Adjoining a variable to the symmetric polynomials

For `P = R[x₀, …, xₙ₋₁]` and its symmetric subalgebra `Λ`, adjoining any one variable
to `Λ` gives a free extension with basis `1, x, …, xⁿ⁻¹`. Its defining equation is
the monic polynomial `∏ j, (T - xⱼ)`, whose coefficients lie in `Λ`.

This is the first step of the tower used to construct the Artin monomial basis of `P`
over `Λ`. The independence argument uses the regular Vandermonde determinant, so the
coefficient ring may have zero divisors and arbitrary characteristic.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, Chapter I, §2.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum
  groups I*, §2.2.
-/

public section

open Module Finset MvPolynomial

namespace TauCeti

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The first `n` powers of any variable are linearly independent over the symmetric
polynomials in `n` variables, over every commutative coefficient ring. -/
theorem linearIndependent_X_pow_symmetricSubalgebra (a : Fin n) :
    LinearIndependent (symmetricSubalgebra (Fin n) R)
      (fun i : Fin n ↦ (X a : MvPolynomial (Fin n) R) ^ (i : ℕ)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hall (j : Fin n) :
      ∑ i : Fin n, (c i : MvPolynomial (Fin n) R) * X j ^ (i : ℕ) = 0 := by
    have h := congrArg (rename (Equiv.swap a j)) hc
    simpa [Algebra.smul_def, (c _).property (Equiv.swap a j)] using h
  have hdet : (Matrix.vandermonde (fun j : Fin n ↦ (X j : MvPolynomial (Fin n) R))).det ∈
      nonZeroDivisors (MvPolynomial (Fin n) R) := by
    rw [Matrix.det_vandermonde]
    exact isRegular_iff_mem_nonZeroDivisors.mp isRegular_vandermonde
  have hz := Matrix.eq_zero_of_det_mem_nonZeroDivisors_of_mulVec_eq_zero hdet
    (v := fun i ↦ (c i : MvPolynomial (Fin n) R)) (by
      funext j
      simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm] using hall j)
  intro i
  exact Subtype.ext (congrFun hz i)

variable (R n) in
/-- The monic equation of the variables over the symmetric subalgebra:
`Tⁿ - e₁ Tⁿ⁻¹ + ⋯ + (-1)ⁿ eₙ`. -/
noncomputable def symmetricRootPolynomial :
    Polynomial (symmetricSubalgebra (Fin n) R) :=
  ∑ j ∈ range (n + 1),
    (-1) ^ j * (Polynomial.C ⟨esymm (Fin n) R j, esymm_isSymmetric _ _ _⟩ *
      Polynomial.X ^ (n - j))

/-- The symmetric root polynomial is the signed sum of elementary symmetric polynomials. -/
theorem symmetricRootPolynomial_def :
    symmetricRootPolynomial R n = ∑ j ∈ range (n + 1),
      (-1) ^ j * (Polynomial.C ⟨esymm (Fin n) R j, esymm_isSymmetric _ _ _⟩ *
        Polynomial.X ^ (n - j)) :=
  (rfl)

/-- Including the coefficients into the polynomial ring splits the equation into its
linear factors. -/
@[simp]
theorem map_symmetricRootPolynomial :
    (symmetricRootPolynomial R n).map
      (algebraMap (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R)) =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (X j : MvPolynomial (Fin n) R)) := by
  classical
  -- Map the defining sum coefficientwise; the remaining rewrites identify the included
  -- elementary symmetric polynomials and the finite product with Vieta's multiset formula.
  rw [symmetricRootPolynomial_def]
  simpa [Polynomial.map_sum, esymm_eq_multiset_esymm,
    Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def,
    Subalgebra.algebraMap_eq, AlgHom.coe_toRingHom, Subalgebra.val_apply] using
    (Multiset.prod_X_sub_X_eq_sum_esymm
      ((Finset.univ : Finset (Fin n)).val.map (fun j ↦ (X j : MvPolynomial (Fin n) R)))).symm

/-- Every variable satisfies the symmetric root polynomial. -/
@[simp]
theorem aeval_X_symmetricRootPolynomial (a : Fin n) :
    Polynomial.aeval (X a : MvPolynomial (Fin n) R) (symmetricRootPolynomial R n) = 0 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, map_symmetricRootPolynomial,
    Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)

/-- The equation of the variables over the symmetric polynomials is monic. -/
theorem monic_symmetricRootPolynomial : (symmetricRootPolynomial R n).Monic := by
  apply Polynomial.monic_of_injective
    (f := algebraMap (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R))
    (FaithfulSMul.algebraMap_injective _ _)
  rw [map_symmetricRootPolynomial]
  exact Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- Over a nonzero coefficient ring the equation has degree exactly the number of variables. -/
@[simp]
theorem natDegree_symmetricRootPolynomial [Nontrivial R] :
    (symmetricRootPolynomial R n).natDegree = n := by
  rw [← Polynomial.natDegree_map_eq_of_injective
    (FaithfulSMul.algebraMap_injective (symmetricSubalgebra (Fin n) R)
      (MvPolynomial (Fin n) R)), map_symmetricRootPolynomial,
    Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
  simp

/-- Reduction by the symmetric root polynomial leaves a remainder of degree below `n`. -/
theorem degree_modByMonic_symmetricRootPolynomial_lt
    (p : Polynomial (symmetricSubalgebra (Fin n) R)) :
    (p %ₘ symmetricRootPolynomial R n).degree < n := by
  nontriviality R
  simpa [Polynomial.degree_eq_natDegree monic_symmetricRootPolynomial.ne_zero] using
    Polynomial.degree_modByMonic_lt p (monic_symmetricRootPolynomial (R := R) (n := n))

/-- A polynomial with symmetric coefficients vanishes at a variable precisely when
it is divisible by the symmetric root polynomial. -/
theorem aeval_X_eq_zero_iff_symmetricRootPolynomial_dvd (a : Fin n)
    (p : Polynomial (symmetricSubalgebra (Fin n) R)) :
    Polynomial.aeval (X a : MvPolynomial (Fin n) R) p = 0 ↔
      symmetricRootPolynomial R n ∣ p := by
  classical
  nontriviality R
  refine ⟨fun hp ↦ ?_, fun ⟨q, hq⟩ ↦ by simp [hq]⟩
  apply (Polynomial.modByMonic_eq_zero_iff_dvd monic_symmetricRootPolynomial).mp
  let r := p %ₘ symmetricRootPolynomial R n
  have hdeg : r.degree < n := degree_modByMonic_symmetricRootPolynomial_lt p
  have heval : Polynomial.aeval (X a : MvPolynomial (Fin n) R) r = 0 :=
    (Polynomial.aeval_modByMonic_eq_self_of_root (aeval_X_symmetricRootPolynomial a)).trans hp
  have hsum : ∑ i : Fin n, r.coeff i • (X a : MvPolynomial (Fin n) R) ^ (i : ℕ) = 0 := by
    rw [← heval, Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
    simpa only [Algebra.smul_def] using
      Polynomial.sum_fin (fun i c ↦
        algebraMap (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R) c * X a ^ i)
        (by simp) hdeg
  have hc := Fintype.linearIndependent_iff.mp (linearIndependent_X_pow_symmetricSubalgebra a)
    (fun i ↦ r.coeff i) hsum
  apply AddMonoidAlgebra.coeff_eq_zero.mp
  apply Finsupp.ext
  intro i
  simp only [Finsupp.zero_apply]
  by_cases hi : i < n
  · exact hc ⟨i, hi⟩
  · exact Polynomial.coeff_eq_zero_of_degree_lt
      (hdeg.trans_le (WithBot.coe_le_coe.mpr (Nat.le_of_not_gt hi)))

/-- The bounded powers of a variable span precisely the algebra obtained by adjoining
that variable to the symmetric polynomials. -/
theorem span_X_pow_eq_adjoin (a : Fin n) :
    Submodule.span (symmetricSubalgebra (Fin n) R)
        (Set.range fun i : Fin n ↦ (X a : MvPolynomial (Fin n) R) ^ (i : ℕ)) =
      (Algebra.adjoin (symmetricSubalgebra (Fin n) R)
        {(X a : MvPolynomial (Fin n) R)}).toSubmodule := by
  classical
  nontriviality R
  apply le_antisymm
  · exact Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) _)
  · intro y hy
    rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨p, rfl⟩ := hy
    apply PowerBasis.mem_span_pow'.mpr
    refine ⟨p %ₘ symmetricRootPolynomial R n, ?_, ?_⟩
    · exact degree_modByMonic_symmetricRootPolynomial_lt p
    · exact (Polynomial.aeval_modByMonic_eq_self_of_root
        (aeval_X_symmetricRootPolynomial a)).symm

variable (R) in
/-- The algebra generated by a variable over symmetric polynomials has exactly the
monic relation given by the symmetric root polynomial. -/
noncomputable def symmetricVariableIsAdjoinRoot (a : Fin n) :
    IsAdjoinRootMonic
      (Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)})
      (symmetricRootPolynomial R n) where
  map := Polynomial.aeval ⟨X a, Algebra.self_mem_adjoin_singleton _ _⟩
  map_surjective := by
    intro y
    have hy : (y : MvPolynomial (Fin n) R) ∈
        (Polynomial.aeval (R := symmetricSubalgebra (Fin n) R) (X a)).range := by
      simpa only [Algebra.adjoin_singleton_eq_range_aeval] using y.property
    obtain ⟨p, hp⟩ := hy
    refine ⟨p, Subtype.ext ?_⟩
    simpa only [Polynomial.aeval_subalgebra_coe, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] using hp
  ker_map := by
    ext p
    rw [RingHom.mem_ker, ← Subalgebra.coe_eq_zero, Polynomial.aeval_subalgebra_coe,
      aeval_X_eq_zero_iff_symmetricRootPolynomial_dvd, Ideal.mem_span_singleton]
  monic := monic_symmetricRootPolynomial

/-- The specified root in the quotient presentation is the chosen variable. -/
@[simp]
theorem symmetricVariableIsAdjoinRoot_root (a : Fin n) :
    (symmetricVariableIsAdjoinRoot R a).root =
      (⟨X a, Algebra.self_mem_adjoin_singleton _ _⟩ :
        Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)}) := by
  simp [symmetricVariableIsAdjoinRoot, IsAdjoinRoot.root]

variable (R) in
/-- Adjoining any one variable to the symmetric polynomials gives a power basis of
dimension the number of variables. This includes coefficient rings with zero divisors. -/
noncomputable def symmetricVariablePowerBasis (a : Fin n) :
    PowerBasis (symmetricSubalgebra (Fin n) R)
      (Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)}) where
  gen := ⟨X a, Algebra.self_mem_adjoin_singleton _ _⟩
  dim := n
  basis := (Basis.span (linearIndependent_X_pow_symmetricSubalgebra a)).map
    (LinearEquiv.ofEq _ _ (span_X_pow_eq_adjoin a)) |>.map (Subalgebra.toSubmoduleEquiv _)
  basis_eq_pow i := by
    apply Subtype.ext
    simp [Basis.map_apply, Basis.span_apply, Subalgebra.toSubmoduleEquiv,
      LinearEquiv.coe_ofEq_apply]

/-- The distinguished generator of the power basis is the chosen variable. -/
@[simp]
theorem coe_symmetricVariablePowerBasis_gen (a : Fin n) :
    ((symmetricVariablePowerBasis R a).gen : MvPolynomial (Fin n) R) = X a :=
  (rfl)

/-- The power basis has one vector for each variable. -/
@[simp]
theorem symmetricVariablePowerBasis_dim (a : Fin n) :
    (symmetricVariablePowerBasis R a).dim = n :=
  (rfl)

variable (R) in
/-- The variable power basis indexed by `Fin n`, with no dimension casts at use sites. -/
noncomputable def symmetricVariableBasis (a : Fin n) :
    Basis (Fin n) (symmetricSubalgebra (Fin n) R)
      (Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)}) :=
  (symmetricVariablePowerBasis R a).basis.reindex
    (finCongr (symmetricVariablePowerBasis_dim (R := R) a))

/-- The vectors of the variable basis are the bounded powers of its generator. -/
@[simp]
theorem symmetricVariableBasis_apply (a : Fin n) (i : Fin n) :
    symmetricVariableBasis R a i = (symmetricVariablePowerBasis R a).gen ^ (i : ℕ) := by
  simp [symmetricVariableBasis, Basis.reindex_apply,
    (symmetricVariablePowerBasis R a).basis_eq_pow]

/-- The specified quotient root is the power-basis generator. -/
theorem symmetricVariableIsAdjoinRoot_root_eq_gen (a : Fin n) :
    (symmetricVariableIsAdjoinRoot R a).root = (symmetricVariablePowerBasis R a).gen := by
  apply Subtype.ext
  simp

/-- The variable basis agrees with the root-presentation basis after identifying the degrees. -/
theorem symmetricVariableBasis_eq_reindex [Nontrivial R] (a : Fin n) :
    symmetricVariableBasis R a = (IsAdjoinRootMonic.basis
      (R := symmetricSubalgebra (Fin n) R)
      (S := Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)})
      (symmetricVariableIsAdjoinRoot R a)).reindex
      (finCongr (natDegree_symmetricRootPolynomial (R := R) (n := n))) := by
  ext i
  simp only [Basis.reindex_apply, symmetricVariableBasis_apply, IsAdjoinRootMonic.basis_apply,
    symmetricVariableIsAdjoinRoot_root_eq_gen, finCongr_symm, finCongr_apply, Fin.val_cast]

/-- The algebra obtained by adjoining a variable is finite free over the symmetric polynomials. -/
instance (a : Fin n) : Module.Free (symmetricSubalgebra (Fin n) R)
    (Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)}) :=
  .of_basis (symmetricVariablePowerBasis R a).basis

instance (a : Fin n) : Module.Finite (symmetricSubalgebra (Fin n) R)
    (Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)}) :=
  (symmetricVariablePowerBasis R a).finite

/-- Adjoining one variable has rank equal to the number of variables. -/
@[simp]
theorem finrank_symmetricSubalgebra_adjoin_X [Nontrivial R] (a : Fin n) :
    Module.finrank (symmetricSubalgebra (Fin n) R)
      (Algebra.adjoin (symmetricSubalgebra (Fin n) R) {(X a : MvPolynomial (Fin n) R)}) = n := by
  rw [(symmetricVariablePowerBasis R a).finrank, symmetricVariablePowerBasis_dim]

end TauCeti
