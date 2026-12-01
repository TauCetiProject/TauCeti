/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.LinearAlgebra.LinearIndependent.PointwiseProducts

/-!
# Independence of products of polynomials in disjoint variables

The coefficients of a product in disjoint variable blocks are products of the coefficients
in the individual blocks. Thus independent polynomial families give independent products,
and over an infinite integral domain their evaluations stay independent.
-/

public section

namespace MvPolynomial

/-- The coefficient of a product in disjoint blocks of variables is the product of the
coefficients at the restrictions of the monomial to the separate blocks. -/
theorem coeff_prod_rename {R I : Type*} [CommSemiring R] [Fintype I] {σ : I → Type*}
    (p : ∀ i, MvPolynomial (σ i) R) (d : (Σ i, σ i) →₀ ℕ) :
    (∏ i, rename (Sigma.mk i) (p i)).coeff d = ∏ i, (p i).coeff (d.split i) := by
  classical
  let e (i : I) := Function.Embedding.sigmaMk (β := σ) i
  have hsum (a : ∀ i, σ i →₀ ℕ) : (∑ i, (a i).embDomain (e i)) = d ↔ a = d.split := by
    have happly (i : I) (x : σ i) : (∑ j, (a j).embDomain (e j)) ⟨i, x⟩ = a i x := by
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · exact Finsupp.embDomain_apply_self (e i) (a i) x
      · intro j _ hj
        apply Finsupp.embDomain_of_notMem_range
        rintro ⟨y, hy⟩
        exact hj (congrArg Sigma.fst hy)
      · simp
    constructor
    · intro h
      funext i
      ext x
      rw [← happly i x, h]
      rfl
    · intro h
      ext x
      rw [happly, h]
      rfl
  have hp (i : I) : rename (Sigma.mk i) (p i) =
      ∑ a ∈ (p i).support, monomial (a.embDomain (e i)) ((p i).coeff a) := by
    have he : (e i : σ i → Σ i, σ i) = Sigma.mk i := rfl
    simpa only [map_sum, rename_monomial, Finsupp.embDomain_eq_mapDomain, he] using
      congrArg (rename (Sigma.mk i)) (p i).as_sum
  simp_rw [hp, Finset.prod_univ_sum, coeff_sum, ← monomial_sum_prod, coeff_monomial, hsum]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Fintype.mem_piFinset, not_forall] at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (notMem_support_iff.mp hi)).symm

/-- Products of independent polynomial families in disjoint variable blocks are independent. -/
theorem linearIndependent_prod_rename {R I : Type*} [CommSemiring R] [Fintype I]
    {σ J : I → Type*} (p : ∀ i, J i → MvPolynomial (σ i) R)
    (hp : ∀ i, LinearIndependent R (p i)) :
    LinearIndependent R (fun j : ∀ i, J i ↦ ∏ i, rename (Sigma.mk i) (p i (j i))) := by
  let ev (i : I) : MvPolynomial (σ i) R →ₗ[R] ((σ i →₀ ℕ) → R) := LinearMap.pi (lcoeff R)
  have he (i : I) : Function.Injective (ev i) := fun _ _ h ↦
    MvPolynomial.ext _ _ fun a ↦ congrFun h a
  let E : MvPolynomial (Σ i, σ i) R →ₗ[R] ((∀ i, σ i →₀ ℕ) → R) :=
    LinearMap.pi fun a ↦ lcoeff R (Finsupp.sigmaFinsuppEquivPiFinsupp.symm a)
  apply LinearIndependent.of_comp E
  have h := TauCeti.linearIndependent_prod_comp_eval (fun i ↦ (hp i).map_injOn (ev i) (he i).injOn)
  convert h using 1
  funext j a
  let e := Finsupp.sigmaFinsuppEquivPiFinsupp (η := I) (ιs := σ) (α := ℕ)
  change (∏ i, rename (Sigma.mk i) (p i (j i))).coeff (e.symm a) = ∏ i, (p i (j i)).coeff (a i)
  rw [coeff_prod_rename]
  exact Finset.prod_congr rfl fun i _ ↦
    congrArg (fun m ↦ (p i (j i)).coeff (m i)) (e.apply_symm_apply a)

/-- Products of independent polynomial families in disjoint blocks of variables are independent
when evaluated over an infinite integral domain. -/
theorem linearIndependent_eval_prod_rename {R I : Type*} [CommRing R] [IsDomain R]
    [Infinite R] [Fintype I] {σ J : I → Type*} (p : ∀ i, J i → MvPolynomial (σ i) R)
    (hp : ∀ i, LinearIndependent R (p i)) :
    LinearIndependent R (fun (j : ∀ i, J i) (x : (Σ i, σ i) → R) ↦
      eval x (∏ i, rename (Sigma.mk i) (p i (j i)))) := by
  have h : Function.Injective (evalₗ R (Σ i, σ i)) := fun _ _ he ↦
    MvPolynomial.funext fun x ↦ congrFun he x
  exact (linearIndependent_prod_rename p hp).map_injOn (evalₗ R (Σ i, σ i)) h.injOn

end MvPolynomial
