/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant
public import TauCeti.RingTheory.Pseudocharacter.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Data.Finsupp.Sum
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The trace of a determinant is a pseudocharacter

For a `d`-dimensional determinant `D` on an `A`-algebra `R` and `r₀, …, rₙ₋₁ ∈ R`, the
polynomial `D(1 + ∑ᵢ Xᵢ rᵢ) ∈ A[X₀, …, Xₙ₋₁]` has total degree at most `d`, and its coefficient
of `X₀ ⋯ Xₙ₋₁` is the alternating cycle sum `TauCeti.cycleSum` of the trace of `D`. Taking
`n = d + 1` gives the pseudocharacter identity for the trace, with no hypothesis on `A`.

## Main declarations

* `TauCeti.Determinant.coeff_rid_toFun_one_add_sum_X_tmul`: the multilinear Amitsur formula,
  the coefficient of `X₀ ⋯ Xₙ₋₁` in `D(1 + ∑ᵢ Xᵢ rᵢ)` is `cycleSum D.trace r`.
* `TauCeti.Determinant.factorial_mul_charCoeff`: `k! Λₖ(x)` is the alternating cycle sum of the
  trace at `(x, …, x)`.
* `TauCeti.Determinant.isPseudocharacter_trace`: the trace of a `d`-dimensional determinant is
  a `d`-dimensional pseudocharacter.
* `TauCeti.isPseudocharacter_traceLinearMap`: the matrix trace is a pseudocharacter.

## Implementation notes

The coefficients of `X₀ ⋯ Xₙ₋₁` satisfy the recursion of `TauCeti.cycleSum_snoc`. It comes from
`D((1 + X y)(1 + ∑ᵢ Xᵢ rᵢ)) = D(1 + X y) D(1 + ∑ᵢ Xᵢ rᵢ)`: the left side is `D` at
`1 + ∑ᵢ Xᵢ rᵢ + X y + ∑ᵢ X Xᵢ (y rᵢ)`, a specialisation of the generic polynomial of the
`2n + 1` elements `rᵢ`, `y` and `y rᵢ`, and the coefficient of `X X₀ ⋯ Xₙ₋₁` on the right is
`Tr(y)` times that of `X₀ ⋯ Xₙ₋₁`. So only the multilinear part of Amitsur's formula is used,
and it is proved directly rather than derived from the full formula.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, §1.10, equations (1.4)–(1.5) and
  Lemma 1.12(iii)](https://arxiv.org/abs/0809.0415)
-/

public section

noncomputable section

open TensorProduct MvPolynomial

namespace TauCeti.Determinant

variable {A : Type*} [CommRing A] {R : Type*} [Semiring R] [Algebra A R] {d : ℕ}
  (D : Determinant A R d)

/-- The polynomial `D(1 + ∑ᵢ Xᵢ ⊗ rᵢ)` over the polynomial ring `A[Xᵢ]`. -/
private def genericPoly {ι : Type*} [Fintype ι] (r : ι → R) : MvPolynomial ι A :=
  Algebra.TensorProduct.rid A A _ (D.toLaw.toFun (MvPolynomial ι A) (1 + ∑ i, X i ⊗ₜ[A] r i))

/-- Specialising the variables of `D(1 + ∑ᵢ Xᵢ ⊗ rᵢ)` along an algebra map `φ` computes
`D(1 + ∑ᵢ φ(Xᵢ) ⊗ rᵢ)`. -/
private theorem rid_toFun_one_add_sum_tmul {ι B : Type*} [Fintype ι] [CommRing B] [Algebra A B]
    (φ : MvPolynomial ι A →ₐ[A] B) (r : ι → R) :
    Algebra.TensorProduct.rid A A B (D.toLaw.toFun B (1 + ∑ i, φ (X i) ⊗ₜ[A] r i)) =
      φ (D.genericPoly r) := by
  have h : 1 + ∑ i, φ (X i) ⊗ₜ[A] r i =
      φ.toLinearMap.rTensor R (1 + ∑ i, X i ⊗ₜ[A] r i) := by
    simp [Algebra.TensorProduct.one_def]
  rw [h, ← PolynomialLaw.isCompat_apply, genericPoly, AlgHom.apply_tensorProduct_rid]

/-- `D(1 + ∑ᵢ Xᵢ ⊗ rᵢ)` has no monomial `∏ᵢ Xᵢ` once there are more than `d` variables, since its
total degree is at most `d`. -/
private theorem coeff_genericPoly_eq_zero {ι : Type*} [Fintype ι] (r : ι → R)
    (h : d < Fintype.card ι) :
    (D.genericPoly r).coeff (Finsupp.equivFunOnFinite.symm 1) = 0 := by
  classical
  have hsum : (1 : MvPolynomial ι A ⊗[A] R) + ∑ i, X i ⊗ₜ[A] r i =
      ∑ o : Option ι, Option.elim' 1 X o ⊗ₜ[A] Option.elim' 1 r o := by
    simp [Fintype.sum_option, Algebra.TensorProduct.one_def]
  rw [genericPoly, hsum, PolynomialLaw.toFun_sum_tmul_eq_coeff_sum, map_finsuppSum, Finsupp.sum,
    coeff_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [Fintype.prod_option, Option.elim'_none, one_pow, one_mul, Option.elim'_some,
    Algebra.TensorProduct.rid_tmul, smul_eq_C_mul, coeff_C_mul, coeff_prod_univ_X_pow]
  split_ifs with hk
  · rw [D.isHomogeneousOfDegree.coeff_eq_zero _ fun hd ↦ ?_, zero_mul]
    have hk' (i : ι) : k (some i) = 1 := by simpa using hk i
    rw [Fintype.sum_option] at hd
    simp only [hk', Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hd
    omega
  · rw [mul_zero]

/-- Restricting the tuple along an injective map `e` discards the variables outside the range
of `e`. -/
private theorem coeff_genericPoly_comp {ι κ : Type*} [Fintype ι] [Fintype κ] (r : ι → R)
    {e : κ → ι} (he : Function.Injective e) (k : κ →₀ ℕ) :
    (D.genericPoly (r ∘ e)).coeff k = (D.genericPoly r).coeff (k.mapDomain e) := by
  classical
  have h : ∑ j, X j ⊗ₜ[A] (r ∘ e) j = ∑ i, killCompl (R := A) he (X i) ⊗ₜ[A] r i :=
    Fintype.sum_of_injective e he _ _ (fun i hi ↦ by rw [killCompl_X_of_notMem_range he hi,
      zero_tmul]) fun j ↦ by rw [Function.comp_apply, ← rename_X (R := A) e, killCompl_rename_app]
  rw [← coeff_killCompl he, ← rid_toFun_one_add_sum_tmul, genericPoly, h]

/-- In `D(1 + X ⊗ y) * P`, for `P` not involving the last variable `X`, the coefficient of the
product of all variables is the trace of `y` times the coefficient of the product of the
variables of `P`. -/
private theorem coeff_sum_charCoeff_mul_rename {n : ℕ} (y : R) (P : MvPolynomial (Fin n) A) :
    ((∑ i ∈ Finset.range (d + 1), algebraMap A _ (D.charCoeff i y) * X (Fin.last n) ^ i) *
        rename Fin.castSucc P).coeff (Finsupp.equivFunOnFinite.symm 1) =
      D.trace y * P.coeff (Finsupp.equivFunOnFinite.symm 1) := by
  classical
  have hones : Finsupp.equivFunOnFinite.symm (1 : Fin (n + 1) → ℕ) -
      Finsupp.single (Fin.last n) 1 =
        (Finsupp.equivFunOnFinite.symm (1 : Fin n → ℕ)).mapDomain Fin.castSucc := by
    ext u
    induction u using Fin.lastCases with
    | last =>
      rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
      simp
    | cast i =>
      rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)]
      simp
  have hterm (i : ℕ) : (algebraMap A _ (D.charCoeff i y) * X (Fin.last n) ^ i *
      rename Fin.castSucc P).coeff (Finsupp.equivFunOnFinite.symm 1) =
        if i = 1 then D.charCoeff i y * P.coeff (Finsupp.equivFunOnFinite.symm 1) else 0 := by
    have hzero : (rename Fin.castSucc P).coeff (Finsupp.equivFunOnFinite.symm 1) = 0 :=
      coeff_rename_eq_zero _ _ _ fun u hu ↦ by
        simpa [Finsupp.mapDomain_of_notMem_range] using DFunLike.congr_fun hu (Fin.last n)
    rw [MvPolynomial.algebraMap_eq, mul_assoc, coeff_C_mul, X_pow_eq_monomial,
      coeff_monomial_mul']
    rcases i with _ | _ | i
    · simp [hzero]
    · simp [hones, coeff_rename_mapDomain _ (Fin.castSucc_injective n)]
    · simp [Finsupp.single_le_iff, -Finsupp.single_add]
  rw [Finset.sum_mul, coeff_sum, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite_eq',
    D.trace_apply]
  split_ifs with hd
  · rfl
  · rw [D.charCoeff_eq_zero (by simpa using hd), zero_mul]

/-- The substitution `Xᵤ ↦ Xᵤ`, `Yᵢ ↦ X_last Xᵢ` in the variables `Xᵤ` (`u ≤ n`) and `Yᵢ`
(`i < n`). -/
private def crossSubst (n : ℕ) : Fin (n + 1) ⊕ Fin n → MvPolynomial (Fin (n + 1)) A :=
  Sum.elim X fun i ↦ X (Fin.last n) * X i.castSucc

/-- The variables `Xᵤ` for `u ≠ j` together with `Yⱼ`. -/
private def crossEmb {n : ℕ} (j : Fin n) (i : Fin n) : Fin (n + 1) ⊕ Fin n :=
  if i = j then Sum.inr j else Sum.inl i.castSucc

@[simp]
private theorem crossEmb_self {n : ℕ} (j : Fin n) : crossEmb j j = Sum.inr j :=
  ite_eq_left rfl

@[simp]
private theorem crossEmb_of_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    crossEmb j i = Sum.inl i.castSucc :=
  ite_eq_right h

private theorem crossEmb_injective {n : ℕ} (j : Fin n) : Function.Injective (crossEmb j) := by
  intro a b h
  by_cases ha : a = j <;> by_cases hb : b = j <;> simp_all

private theorem prod_crossSubst_pow {n : ℕ} (l : Fin (n + 1) ⊕ Fin n →₀ ℕ) :
    ∏ b, crossSubst (A := A) n b ^ l b = ∏ u, X u ^ (l (Sum.inl u) +
      Fin.lastCases (∑ i, l (Sum.inr i)) (fun i ↦ l (Sum.inr i)) u) := by
  simp only [Fintype.prod_sum_type, Fin.prod_univ_castSucc, crossSubst, Sum.elim_inl,
    Sum.elim_inr, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add,
    Fin.lastCases_castSucc, Fin.lastCases_last]
  ring

private theorem mapDomain_crossEmb_apply {n : ℕ} (j : Fin n) (b : Fin (n + 1) ⊕ Fin n) :
    (Finsupp.equivFunOnFinite.symm (1 : Fin n → ℕ)).mapDomain (crossEmb j) b =
      Sum.elim (Fin.lastCases 0 fun i ↦ if i = j then 0 else 1)
        (fun i ↦ if i = j then 1 else 0) b := by
  have happ (i : Fin n) : (Finsupp.equivFunOnFinite.symm (1 : Fin n → ℕ)).mapDomain
      (crossEmb j) (crossEmb j i) = 1 := by
    simp [Finsupp.mapDomain_apply_of_injective (crossEmb_injective j)]
  have hnot (b : Fin (n + 1) ⊕ Fin n) (hb : ∀ i, crossEmb j i ≠ b) :
      (Finsupp.equivFunOnFinite.symm (1 : Fin n → ℕ)).mapDomain (crossEmb j) b = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ ↦ hb i hi
  rcases b with u | i
  · induction u using Fin.lastCases with
    | last =>
      exact (hnot _ fun i ↦ by by_cases hij : i = j <;> simp [hij]).trans (by simp)
    | cast i =>
      by_cases hij : i = j
      · subst hij
        exact (hnot _ fun i' ↦ by by_cases h : i' = i <;> simp [h]).trans (by simp)
      · simpa [hij] using happ i
  · by_cases hij : i = j
    · subst hij
      simpa using happ i
    · refine (hnot _ fun i' ↦ ?_).trans (by simp [hij])
      by_cases h : i' = j <;> simp [h, Ne.symm hij]

private theorem eq_mapDomain_crossEmb_iff {n : ℕ} (l : Fin (n + 1) ⊕ Fin n →₀ ℕ) (j : Fin n) :
    l = (Finsupp.equivFunOnFinite.symm 1).mapDomain (crossEmb j) ↔
      l (Sum.inl (Fin.last n)) = 0 ∧ (∀ i, l (Sum.inl i.castSucc) = if i = j then 0 else 1) ∧
        ∀ i, l (Sum.inr i) = if i = j then 1 else 0 := by
  simp only [Finsupp.ext_iff, Sum.forall, Fin.forall_fin_succ', mapDomain_crossEmb_apply,
    Sum.elim_inl, Sum.elim_inr, Fin.lastCases_last, Fin.lastCases_castSucc]
  tauto

/-- The exponents `l` whose image under `Xᵤ ↦ Xᵤ`, `Yᵢ ↦ X_last Xᵢ` is the product of all
variables: the monomial `∏ᵤ Xᵤ`, and the monomials `Yₖ ∏_{i ≠ k} Xᵢ`. -/
private theorem crossExp_eq_one_iff {n : ℕ} (l : Fin (n + 1) ⊕ Fin n →₀ ℕ) :
    (∀ u, l (Sum.inl u) + Fin.lastCases (∑ i, l (Sum.inr i)) (fun i ↦ l (Sum.inr i)) u = 1) ↔
      l = (Finsupp.equivFunOnFinite.symm 1).mapDomain Sum.inl ∨
        ∃ k, l = (Finsupp.equivFunOnFinite.symm 1).mapDomain (crossEmb k) := by
  classical
  constructor
  · intro hL
    have hlast : l (Sum.inl (Fin.last n)) + ∑ i, l (Sum.inr i) = 1 := by
      simpa using hL (Fin.last n)
    have hcs (i : Fin n) : l (Sum.inl i.castSucc) + l (Sum.inr i) = 1 := by
      simpa using hL i.castSucc
    by_cases h1 : l (Sum.inl (Fin.last n)) = 1
    · have hs : ∑ i, l (Sum.inr i) = 0 := by omega
      have hr (i : Fin n) : l (Sum.inr i) = 0 :=
        Finset.sum_eq_zero_iff.mp hs i (Finset.mem_univ i)
      refine Or.inl (Finsupp.eq_mapDomain_inl_iff.mpr ⟨fun u ↦ ?_, hr⟩)
      rw [Finsupp.coe_equivFunOnFinite_symm, Pi.one_apply]
      induction u using Fin.lastCases with
      | last => exact h1
      | cast i => simpa [hr i] using hcs i
    · obtain ⟨k, hk'⟩ := Fintype.exists_eq_ite_of_sum_eq_one (f := fun i ↦ l (Sum.inr i)) (by omega)
      rw [Finset.sum_congr rfl fun i _ ↦ hk' i, Finset.sum_ite_eq'] at hlast
      refine Or.inr ⟨k, (eq_mapDomain_crossEmb_iff l k).mpr
        ⟨by simpa using hlast, fun i ↦ ?_, hk'⟩⟩
      have := hcs i
      rw [hk' i] at this
      split_ifs at this ⊢ <;> omega
  · rintro (h | ⟨k, h⟩) u
    · obtain ⟨h1, h2⟩ := Finsupp.eq_mapDomain_inl_iff.mp h
      induction u using Fin.lastCases with
      | last => simp [h1, h2]
      | cast i => simp [h1, h2]
    · obtain ⟨h1, h2, h3⟩ := (eq_mapDomain_crossEmb_iff l k).mp h
      induction u using Fin.lastCases with
      | last => simp [h1, h3]
      | cast i => by_cases hik : i = k <;> simp [h2, h3, hik]

/-- Under the substitution `Xᵤ ↦ Xᵤ`, `Yᵢ ↦ X_last Xᵢ`, the coefficient of the product of all
`n + 1` variables collects the monomial `∏ᵤ Xᵤ` and, for each `j`, the monomial
`Yⱼ ∏_{i ≠ j} Xᵢ`. -/
private theorem coeff_aeval_crossSubst {n : ℕ} (P : MvPolynomial (Fin (n + 1) ⊕ Fin n) A) :
    (aeval (crossSubst n) P).coeff (Finsupp.equivFunOnFinite.symm 1) =
      P.coeff ((Finsupp.equivFunOnFinite.symm 1).mapDomain Sum.inl) +
        ∑ j, P.coeff ((Finsupp.equivFunOnFinite.symm 1).mapDomain (crossEmb j)) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, _root_.add_apply, hP, hQ,
      Finset.sum_add_distrib]
    abel
  | monomial l c =>
    rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, prod_crossSubst_pow,
      MvPolynomial.algebraMap_eq, coeff_C_mul, coeff_prod_univ_X_pow]
    simp only [coeff_monomial, @eq_comm _ _ l]
    -- The exponents `l₀` of `∏ᵤ Xᵤ` and `lⱼ` of `Yⱼ ∏_{i ≠ j} Xᵢ` are pairwise distinct.
    have h₀ (j : Fin n) : (Finsupp.equivFunOnFinite.symm (1 : Fin (n + 1) → ℕ)).mapDomain
        Sum.inl ≠ (Finsupp.equivFunOnFinite.symm (1 : Fin n → ℕ)).mapDomain (crossEmb j) :=
      fun h ↦ by
      simpa [(Finsupp.eq_mapDomain_inl_iff.mp rfl).1] using ((eq_mapDomain_crossEmb_iff _ j).mp h).1
    have hjk {j k : Fin n}
        (h : (Finsupp.equivFunOnFinite.symm (1 : Fin n → ℕ)).mapDomain (crossEmb k) =
          (Finsupp.equivFunOnFinite.symm 1).mapDomain (crossEmb j)) : j = k := by
      have h3 := ((eq_mapDomain_crossEmb_iff _ j).mp h).2.2 k
      simp only [((eq_mapDomain_crossEmb_iff _ k).mp rfl).2.2 k] at h3
      by_contra hne
      exact one_ne_zero (h3.trans (ite_eq_right (Ne.symm hne)))
    by_cases hL : ∀ u, l (Sum.inl u) +
        Fin.lastCases (∑ i, l (Sum.inr i)) (fun i ↦ l (Sum.inr i)) u =
          Finsupp.equivFunOnFinite.symm 1 u
    · rw [ite_eq_left hL, mul_one]
      rcases (crossExp_eq_one_iff l).mp (by simpa using hL) with rfl | ⟨k, rfl⟩
      · rw [ite_eq_left rfl, Finset.sum_eq_zero fun j _ ↦ ite_eq_right (h₀ j), add_zero]
      · rw [ite_eq_right (h₀ k).symm, zero_add, Finset.sum_eq_single_of_mem k
          (Finset.mem_univ k) fun j _ hne ↦ ite_eq_right fun h ↦ hne (hjk h), ite_eq_left rfl]
    · have hL' (h : _) : False := hL (by simpa using (crossExp_eq_one_iff l).mpr h)
      rw [ite_eq_right hL, mul_zero, ite_eq_right fun h ↦ hL' (Or.inl h),
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hL' (Or.inr ⟨j, h⟩), add_zero]

/-- **The recursion for the multilinear coefficients.** Multiplying `1 + ∑ᵢ Xᵢ ⊗ rᵢ` on the left
by `1 + X ⊗ y` and comparing the coefficients of the product of all variables. -/
private theorem coeff_genericPoly_snoc {n : ℕ} (r : Fin n → R) (y : R) :
    (D.genericPoly (Fin.snoc r y)).coeff (Finsupp.equivFunOnFinite.symm 1) +
        ∑ j, (D.genericPoly (Function.update r j (y * r j))).coeff
          (Finsupp.equivFunOnFinite.symm 1) =
      D.trace y * (D.genericPoly r).coeff (Finsupp.equivFunOnFinite.symm 1) := by
  classical
  let M : Fin (n + 1) ⊕ Fin n → R := Sum.elim (Fin.snoc r y) fun i ↦ y * r i
  have hMj (j : Fin n) : M ∘ crossEmb j = Function.update r j (y * r j) := by
    funext i
    by_cases hij : i = j
    · subst hij
      simp [M]
    · simp [M, hij]
  have hprod : (1 : MvPolynomial (Fin (n + 1)) A ⊗[A] R) + ∑ b, crossSubst n b ⊗ₜ[A] M b =
      (X (Fin.last n) ⊗ₜ[A] y + 1) * (1 + ∑ i, rename Fin.castSucc (X i) ⊗ₜ[A] r i) := by
    simp only [Fintype.sum_sum_type, Fin.sum_univ_castSucc, crossSubst, Sum.elim_inl,
      Sum.elim_inr, M, Fin.snoc_castSucc, Fin.snoc_last, rename_X, add_mul, mul_add, one_mul,
      mul_one, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, Finset.sum_add_distrib]
    abel
  have hM : M ∘ Sum.inl = Fin.snoc r y := Sum.elim_comp_inl _ _
  rw [← hM, D.coeff_genericPoly_comp M Sum.inl_injective,
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← hMj j, D.coeff_genericPoly_comp M (crossEmb_injective j)],
    ← coeff_aeval_crossSubst, ← D.rid_toFun_one_add_sum_tmul]
  simp only [aeval_X]
  rw [hprod, D.isMultiplicative.toFun_mul, _root_.map_mul, D.rid_toFun_tmul_add_one,
    D.rid_toFun_one_add_sum_tmul, D.coeff_sum_charCoeff_mul_rename]

private theorem coeff_genericPoly_eq_cycleSum :
    ∀ {n : ℕ} (r : Fin n → R),
      (D.genericPoly r).coeff (Finsupp.equivFunOnFinite.symm 1) = cycleSum D.trace r
  | 0, r => by
    rw [genericPoly, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      D.isMultiplicative.toFun_one, _root_.map_one,
      Subsingleton.elim (Finsupp.equivFunOnFinite.symm 1) 0, AddMonoidAlgebra.coeff_one_zero]
    simp
  | n + 1, r => by
    rw [← Fin.snoc_init_self r, cycleSum_snoc D.trace_mul_comm]
    simp only [← coeff_genericPoly_eq_cycleSum]
    exact eq_sub_of_add_eq (D.coeff_genericPoly_snoc _ _)

/-- **The multilinear Amitsur formula.** For a determinant `D` and `r₀, …, rₙ₋₁ ∈ R`, the
coefficient of `X₀ ⋯ Xₙ₋₁` in `D(1 + ∑ᵢ Xᵢ rᵢ)` is the alternating cycle sum
`∑_{σ ∈ Sₙ} sgn(σ) ∏ Tr(r_{j₁} ⋯ r_{jₛ})` of the trace of `D`, the product running over the cycles
`(j₁ … jₛ)` of `σ`. This is the multilinear part of Amitsur's expansion of `D(1 + ∑ᵢ tᵢ rᵢ)`
(Chenevier, equations (1.4) and (1.5)). -/
theorem coeff_rid_toFun_one_add_sum_X_tmul {n : ℕ} (r : Fin n → R) :
    (Algebra.TensorProduct.rid A A (MvPolynomial (Fin n) A)
      (D.toLaw.toFun (MvPolynomial (Fin n) A) (1 + ∑ i, X i ⊗ₜ[A] r i))).coeff
        (∑ i, Finsupp.single i 1) = cycleSum D.trace r := by
  rw [← D.coeff_genericPoly_eq_cycleSum, genericPoly]
  congr 1
  ext i
  simp [Finsupp.single_apply]

/-- **The characteristic coefficients in terms of the trace.** For a determinant `D` and every `k`,
`k! Λₖ(x)` is the alternating cycle sum `∑_{σ ∈ Sₖ} sgn(σ) ∏ Tr(x^{ℓ})` of the trace of `D` at
`(x, …, x)`, the product running over the lengths `ℓ` of the cycles of `σ`. For `k = d` this is
`d! D(x)`. -/
theorem factorial_mul_charCoeff (k : ℕ) (x : R) :
    k.factorial * D.charCoeff k x = cycleSum D.trace fun _ : Fin k ↦ x := by
  rw [← D.coeff_genericPoly_eq_cycleSum, genericPoly, ← sum_tmul, add_comm,
    D.rid_toFun_tmul_add_one]
  have hdeg : ∑ i, (Finsupp.equivFunOnFinite.symm 1 : Fin k →₀ ℕ) i = k := by simp
  have hmul : Nat.multinomial Finset.univ (Finsupp.equivFunOnFinite.symm 1 : Fin k →₀ ℕ) =
      k.factorial := by simp [Nat.multinomial]
  simp only [coeff_sum, algebraMap_eq, coeff_C_mul, coeff_sum_X_pow_eq_ite, hdeg, hmul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rw [mul_comm]
  · rw [D.charCoeff_eq_zero (by omega), mul_zero]

/-- **The trace of a determinant is a pseudocharacter** (Chenevier, Lemma 1.12(iii)): the trace
of a `d`-dimensional determinant is a `d`-dimensional pseudocharacter, over any commutative ring.
The cycle-sum identity in `d + 1` variables is the coefficient of `X₀ ⋯ X_d` in `D(1 + ∑ᵢ Xᵢ rᵢ)`,
which vanishes since that polynomial has total degree at most `d`. -/
theorem isPseudocharacter_trace : IsPseudocharacter D.trace d where
  map_mul_comm := D.trace_mul_comm
  map_one := D.trace_one
  cycleSum_eq_zero x := by
    rw [← D.coeff_genericPoly_eq_cycleSum]
    exact D.coeff_genericPoly_eq_zero x (by simp)

/-- The matrix trace is a pseudocharacter whose dimension is the size of the matrices, over any
commutative ring. -/
theorem _root_.TauCeti.isPseudocharacter_traceLinearMap (n A : Type*) [Fintype n]
    [DecidableEq n] [CommRing A] :
    IsPseudocharacter (Matrix.traceLinearMap n A A) (Fintype.card n) := by
  convert (algHomDet (AlgHom.id A (Matrix n n A))).isPseudocharacter_trace using 1
  ext x
  simp

end TauCeti.Determinant
