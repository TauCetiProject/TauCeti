/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.SchurAlgebra
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Sym.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# The Schur algebra acting on tensor space

The coefficient-dual Schur algebra acts on tensor space by evaluating functionals on
products of matrix entries. Its matrix entries are constant on simultaneous place-permutation
orbits of pairs of words. These orbits are classified by their letter-pair multiplicities,
so this action identifies the Schur algebra with the full centralizer of place permutations
over an arbitrary commutative ring.

The order of the two words matters: the first word indexes the output, and the second
indexes the input. This convention makes convolution correspond to composition, rather
than its opposite. Empty alphabets and tensor degree zero are allowed.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §2, Theorem 2.6c.
-/

public section

open scoped TensorProduct
open MvPolynomial

namespace TauCeti

namespace MatrixMonoid

variable (R : Type*) [CommRing R] {d n : ℕ}

/-- The matrix coefficient `∏ t, x_(I t, J t)` of tensor space, in its homogeneous coalgebra. -/
noncomputable def wordMonomial (I J : Fin n → Fin d) :
    (homogeneousSubcoalgebra R (Fin d) n).toSubmodule :=
  homogeneousSubcoalgebraBasis R (Fin d) n
    ⟨∑ t, Finsupp.single (I t, J t) 1, by simp⟩

/-- The word coefficient is the product of the indicated generic matrix entries. -/
@[simp]
theorem coe_wordMonomial (I J : Fin n → Fin d) :
    (wordMonomial R I J : coordinateBialgebra R (Fin d)) =
      ∏ t, coordinateBialgebraAlgEquiv R (Fin d) (X (I t, J t)) := by
  simp [wordMonomial, monomial_sum_one, ← X_pow_eq_monomial]

/-- Simultaneously permuting both words leaves their matrix coefficient unchanged. -/
@[simp]
theorem wordMonomial_comp_perm (I J : Fin n → Fin d) (σ : Equiv.Perm (Fin n)) :
    wordMonomial R (I ∘ σ) (J ∘ σ) = wordMonomial R I J := by
  apply Subtype.ext
  simp only [coe_wordMonomial, Function.comp_apply]
  exact Equiv.prod_comp σ (fun t => coordinateBialgebraAlgEquiv R (Fin d) (X (I t, J t)))

/-- Word coefficients have matrix-coalgebra comultiplication, with intermediate words summed. -/
theorem comul_wordMonomial (I J : Fin n → Fin d) :
    Coalgebra.comul (R := R) (wordMonomial R I J) =
      ∑ K : Fin n → Fin d, wordMonomial R I K ⊗ₜ[R] wordMonomial R K J := by
  let : Module.Free R (coordinateBialgebra R (Fin d)) :=
    Module.Free.of_equiv (coordinateBialgebraAlgEquiv R (Fin d)).toLinearEquiv
  apply TensorProduct.map_injective_of_flat_flat
    (homogeneousSubcoalgebra R (Fin d) n).toSubmodule.subtype
    (homogeneousSubcoalgebra R (Fin d) n).toSubmodule.subtype
    Subtype.val_injective Subtype.val_injective
  simp only [Subcoalgebra.comul_apply, Subcoalgebra.map_subtype_comulLinearMap,
    map_sum, TensorProduct.map_tmul, Submodule.subtype_apply, coe_wordMonomial]
  simp only [← Bialgebra.toLinearMap_comulAlgHom, AlgHom.toLinearMap_apply, map_prod]
  simp only [← AlgHom.toLinearMap_apply, Bialgebra.toLinearMap_comulAlgHom,
    coordinateBialgebra_comul_X]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro K _
  induction Finset.univ (α := Fin n) using Finset.induction_on with
  | empty => simp [Algebra.TensorProduct.one_def]
  | @insert t s ht ih => simp [Finset.prod_insert ht, ih, Algebra.TensorProduct.tmul_mul_tmul]

-- Use this as an explicit rewrite: simp first applies the generic subcoalgebra counit rule.
/-- The counit of a word coefficient is the Kronecker delta of the two words. -/
theorem counit_wordMonomial (I J : Fin n → Fin d) :
    Coalgebra.counit (R := R) (wordMonomial R I J) = if I = J then 1 else 0 := by
  let : Module.Free R (coordinateBialgebra R (Fin d)) :=
    Module.Free.of_equiv (coordinateBialgebraAlgEquiv R (Fin d)).toLinearEquiv
  simp only [Subcoalgebra.counit_apply, coe_wordMonomial,
    ← Bialgebra.toLinearMap_counitAlgHom, AlgHom.toLinearMap_apply, map_prod]
  simp only [← AlgHom.toLinearMap_apply, Bialgebra.toLinearMap_counitAlgHom,
    coordinateBialgebra_counit_X]
  by_cases h : I = J
  · simp [h]
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)

end MatrixMonoid

namespace SchurAlgebra

open MatrixMonoid

variable (R : Type*) [CommRing R] (d n : ℕ)

private theorem mul_wordMonomial (f g : SchurAlgebra R (Fin d) n)
    (I J : Fin n → Fin d) :
    (f * g) (wordMonomial R I J) =
      ∑ K, f (wordMonomial R I K) * g (wordMonomial R K J) := by
  rw [LinearMap.convMul_apply, comul_wordMonomial]
  simp

/-- The matrix of the Schur action in the word basis: output indices precede input indices. -/
private noncomputable def wordMatrix :
    SchurAlgebra R (Fin d) n →ₐ[R] Matrix (Fin n → Fin d) (Fin n → Fin d) R where
  toFun f I J := f (wordMonomial R I J)
  map_one' := by
    ext I J
    simp only [LinearMap.convOne_apply, Algebra.algebraMap_self, RingHom.id_apply,
      counit_wordMonomial, Matrix.one_apply]
  map_mul' f g := by ext I J; exact mul_wordMonomial R d n f g I J
  map_zero' := by ext I J; rfl
  map_add' f g := by ext I J; rfl
  commutes' r := by
    ext I J
    simp only [LinearMap.convAlgebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      counit_wordMonomial]
    simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]

@[simp]
private theorem wordMatrix_apply (f : SchurAlgebra R (Fin d) n) (I J : Fin n → Fin d) :
    wordMatrix R d n f I J = f (wordMonomial R I J) := (rfl)

/-- The Schur algebra action on tensor space, defined by its matrix coefficients. -/
noncomputable def tensorAction :
    SchurAlgebra R (Fin d) n →ₐ[R] Module.End R (⨂[R] _ : Fin n, Fin d → R) :=
  (Matrix.toLinAlgEquiv (tensorPowerBasis R d n)).toAlgHom.comp (wordMatrix R d n)

-- These coordinate formulas remain explicit rewrites: simp first expands tensorPowerBasis.
/-- The coefficient of a Schur operator is evaluation on the corresponding word monomial. -/
theorem tensorAction_repr (f : SchurAlgebra R (Fin d) n) (I J : Fin n → Fin d) :
    (tensorPowerBasis R d n).repr (tensorAction R d n f (tensorPowerBasis R d n J)) I =
      f (wordMonomial R I J) := by
  rw [← LinearMap.toMatrixAlgEquiv_apply]
  simp only [tensorAction, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    ← LinearMap.toMatrixAlgEquiv_symm, AlgEquiv.apply_symm_apply, wordMatrix_apply]

/-- A dual monomial acts by the indicator matrix of its letter-pair multiplicities. -/
theorem tensorAction_basis_repr (m : {s : (Fin d × Fin d) →₀ ℕ // s.degree = n})
    (I J : Fin n → Fin d) :
    (tensorPowerBasis R d n).repr
        (tensorAction R d n (basis R (Fin d) n m) (tensorPowerBasis R d n J)) I =
      if m.val = ∑ t, Finsupp.single (I t, J t) 1 then 1 else 0 := by
  rw [tensorAction_repr, wordMonomial, basis_apply]
  simp [Subtype.ext_iff, eq_comm]

/-- Schur operators commute with every place permutation, with no factorial hypothesis. -/
theorem commute_tensorAction_permTensorAction (f : SchurAlgebra R (Fin d) n)
    (σ : Equiv.Perm (Fin n)) :
    Commute (tensorAction R d n f) (permTensorAction R d n σ) := by
  apply (tensorPowerBasis R d n).ext
  intro J
  apply (tensorPowerBasis R d n).repr.injective
  ext I
  simp only [mul_apply_eq_comp, permTensorAction_tensorPowerBasis, tensorAction_repr,
    permTensorAction_repr]
  exact congrArg f.ofConv (by
    simpa [Function.comp_def] using
      (wordMonomial_comp_perm R I (J ∘ σ.symm) σ).symm)

private theorem exists_word_pair
    (m : {s : (Fin d × Fin d) →₀ ℕ // s.degree = n}) :
    ∃ I J : Fin n → Fin d, ∑ t, Finsupp.single (I t, J t) 1 = m.val := by
  obtain ⟨f, hf⟩ := (Finsupp.exists_sum_single_eq_iff (ι := Fin n) m.val).2
    (by simpa using m.property)
  exact ⟨fun t => (f t).1, fun t => (f t).2, hf⟩

/-- The action on tensor space is faithful in every dimension and tensor degree. -/
theorem tensorAction_injective : Function.Injective (tensorAction R d n) := by
  intro f g h
  apply WithConv.ext
  apply (homogeneousSubcoalgebraBasis R (Fin d) n).ext
  intro m
  obtain ⟨I, J, hm⟩ := exists_word_pair d n m
  have hw : wordMonomial R I J = homogeneousSubcoalgebraBasis R (Fin d) n m := by
    unfold wordMonomial
    congr 1
    exact Subtype.ext hm
  rw [← hw]
  simpa only [tensorAction_repr] using
    congrArg (fun T => (tensorPowerBasis R d n).repr (T (tensorPowerBasis R d n J)) I) h

/-- The Schur action, with codomain restricted to the centralizer of place permutations. -/
private noncomputable def toCentralizer :
    SchurAlgebra R (Fin d) n →ₐ[R]
      Subalgebra.centralizer R
        ((permTensorActionAlgHom R d n).range :
          Set (Module.End R (⨂[R] _ : Fin n, Fin d → R))) :=
  (tensorAction R d n).codRestrict _ fun f => by
    rw [AlgHom.coe_range, permTensorActionAlgHom_def,
      Representation.mem_centralizer_range_asAlgebraHom_iff]
    exact commute_tensorAction_permTensorAction R d n f

/-- The restricted action has the same underlying tensor-space operator. -/
@[simp]
private theorem coe_toCentralizer (f : SchurAlgebra R (Fin d) n) :
    (toCentralizer R d n f).val = tensorAction R d n f := (rfl)

private theorem centralizer_entry_comp_perm
    (T : Subalgebra.centralizer R
      ((permTensorActionAlgHom R d n).range :
        Set (Module.End R (⨂[R] _ : Fin n, Fin d → R))))
    (I J : Fin n → Fin d) (σ : Equiv.Perm (Fin n)) :
    (tensorPowerBasis R d n).repr (T.val (tensorPowerBasis R d n (J ∘ σ))) (I ∘ σ) =
      (tensorPowerBasis R d n).repr (T.val (tensorPowerBasis R d n J)) I := by
  have hT := T.property
  simp only [AlgHom.coe_range, permTensorActionAlgHom_def,
    Representation.mem_centralizer_range_asAlgebraHom_iff] at hT
  have h := congrArg (fun A => (tensorPowerBasis R d n).repr
    (A (tensorPowerBasis R d n J)) (I ∘ σ)) (hT σ.symm)
  simpa only [mul_apply_eq_comp, permTensorAction_tensorPowerBasis, permTensorAction_repr,
    Function.comp_def, Equiv.symm_symm, Equiv.apply_symm_apply] using h

private theorem centralizer_entry_eq_of_counts_eq
    (T : Subalgebra.centralizer R
      ((permTensorActionAlgHom R d n).range :
        Set (Module.End R (⨂[R] _ : Fin n, Fin d → R))))
    (I J I' J' : Fin n → Fin d)
    (h : (∑ t, Finsupp.single (I t, J t) 1 : (Fin d × Fin d) →₀ ℕ) =
      ∑ t, Finsupp.single (I' t, J' t) 1) :
    (tensorPowerBasis R d n).repr (T.val (tensorPowerBasis R d n J)) I =
      (tensorPowerBasis R d n).repr (T.val (tensorPowerBasis R d n J')) I' := by
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp (Sym.sum_single_eq_sum_single_iff.mp h)
  have hI : I ∘ σ = I' := congrArg (fun f t => (f t).1) hσ
  have hJ : J ∘ σ = J' := congrArg (fun f t => (f t).2) hσ
  rw [← hI, ← hJ]
  exact (centralizer_entry_comp_perm R d n T I J σ).symm

private theorem toCentralizer_surjective : Function.Surjective (toCentralizer R d n) := by
  classical
  intro T
  choose I J hIJ using exists_word_pair d n
  let f : SchurAlgebra R (Fin d) n := WithConv.toConv
    ((homogeneousSubcoalgebraBasis R (Fin d) n).constr R fun m =>
      (tensorPowerBasis R d n).repr (T.val (tensorPowerBasis R d n (J m))) (I m))
  refine ⟨f, Subtype.ext ?_⟩
  rw [coe_toCentralizer]
  apply (tensorPowerBasis R d n).ext
  intro J'
  apply (tensorPowerBasis R d n).repr.injective
  ext I'
  rw [tensorAction_repr]
  simp only [wordMonomial, f, Module.Basis.constr_basis]
  exact centralizer_entry_eq_of_counts_eq R d n T _ _ I' J' (hIJ _)

/-- The coefficient-dual Schur algebra is the full centralizer of the place action on tensor
space over every commutative ring. The comparison uses output-input ordered matrix entries. -/
noncomputable def equivCentralizer :
    SchurAlgebra R (Fin d) n ≃ₐ[R]
      Subalgebra.centralizer R
        ((permTensorActionAlgHom R d n).range :
          Set (Module.End R (⨂[R] _ : Fin n, Fin d → R))) :=
  AlgEquiv.ofBijective (toCentralizer R d n)
    ⟨fun _ _ h => tensorAction_injective R d n (congrArg Subtype.val h),
      toCentralizer_surjective R d n⟩

/-- The centralizer comparison has the prescribed Schur action as underlying operator. -/
@[simp]
theorem coe_equivCentralizer (f : SchurAlgebra R (Fin d) n) :
    (equivCentralizer R d n f).val = tensorAction R d n f := (rfl)

/-- The inverse centralizer comparison recovers a functional from the operator's word entries. -/
@[simp]
theorem equivCentralizer_symm_wordMonomial
    (T : Subalgebra.centralizer R
      ((permTensorActionAlgHom R d n).range :
        Set (Module.End R (⨂[R] _ : Fin n, Fin d → R))))
    (I J : Fin n → Fin d) :
    (equivCentralizer R d n).symm T (wordMonomial R I J) =
      (tensorPowerBasis R d n).repr (T.val (tensorPowerBasis R d n J)) I := by
  have h := congrArg (fun A => (tensorPowerBasis R d n).repr
    (A.val (tensorPowerBasis R d n J)) I) ((equivCentralizer R d n).apply_symm_apply T)
  simpa only [coe_equivCentralizer, tensorAction_repr] using h

/-- Schur operators exhaust the centralizer of the place action. -/
@[simp]
theorem range_tensorAction :
    (tensorAction R d n).range = Subalgebra.centralizer R
      ((permTensorActionAlgHom R d n).range :
        Set (Module.End R (⨂[R] _ : Fin n, Fin d → R))) := by
  ext T
  constructor
  · rintro ⟨f, rfl⟩
    exact (toCentralizer R d n f).property
  · intro hT
    obtain ⟨f, hf⟩ := (equivCentralizer R d n).surjective ⟨T, hT⟩
    exact ⟨f, congrArg Subtype.val hf⟩

end SchurAlgebra
end TauCeti
