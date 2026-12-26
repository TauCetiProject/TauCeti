/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import TauCeti.RingTheory.RingHom.Pure
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.List.Map2

/-!
# The Segre homomorphism and generic matrices of rank at most one

Let `R` be a commutative ring and `m`, `n` types, not necessarily finite. The Segre homomorphism
`R[X_ij] → R[s_i, t_j]`, `X_ij ↦ s_i t_j`, substitutes for the generic `m × n` matrix the product of
the generic column and the generic row. This file proves that its kernel is the ideal of the
`2 × 2` minors, and that the induced homomorphism

`R[X_ij] ⧸ (2 × 2 minors) → R[s_i, t_j]`

has a retraction that is linear over its source. In particular it is a pure ring homomorphism, so
flatness over `R` and reducedness descend along it, and along its reduction modulo any ideal of
the source.

The retraction kills the monomials whose degrees in `s` and `t` differ, and it sends
`s_{i_1} ⋯ s_{i_d} t_{j_1} ⋯ t_{j_d}` to the class of `X_{i_1 j_1} ⋯ X_{i_d j_d}`. Modulo the
`2 × 2` minors this class does not depend on how the factors are paired, since
`X_ij X_kl = X_il X_kj`.

## Main definitions

* `MvPolynomial.segreHom R m n`: the Segre homomorphism.
* `MvPolynomial.segreQuotientHom R m n`: the homomorphism that it induces on the quotient by the
  `2 × 2` minors.

## Main results

* `MvPolynomial.mk_determinantalIdeal_X_mul_X`: the relation `X_ij X_kl = X_il X_kj` modulo the
  `2 × 2` minors.
* `MvPolynomial.ker_segreHom`: the kernel of the Segre homomorphism is
  `MvPolynomial.determinantalIdeal R m n (Fin 2)`.
* `MvPolynomial.isPure_segreQuotientHom`: the induced homomorphism is pure.

## References

* W. Bruns, U. Vetter, *Determinantal Rings*, Lecture Notes in Mathematics 1327 (1988), §7, for
  determinantal rings as rings of invariants.
-/

public section

namespace MvPolynomial

variable (R m n : Type*) [CommRing R]

/-- The Segre homomorphism `R[X_ij] → R[s_i, t_j]`, `X_ij ↦ s_i t_j`. The variables `s_i` and `t_j`
are indexed by `Sum.inl i` and `Sum.inr j`. -/
noncomputable def segreHom : MvPolynomial (m × n) R →ₐ[R] MvPolynomial (m ⊕ n) R :=
  aeval fun p ↦ X (.inl p.1) * X (.inr p.2)

variable {R m n}

/-- The Segre homomorphism sends the variable `X_ij` to `s_i t_j`. -/
@[simp]
theorem segreHom_X (p : m × n) :
    segreHom R m n (X p) = X (.inl p.1) * X (.inr p.2) := by
  rw [segreHom, aeval_X]

/-- The Segre homomorphism kills the `2 × 2` minors. -/
@[simp]
theorem segreHom_mvPolynomialMinor (r : Fin 2 → m) (c : Fin 2 → n) :
    segreHom R m n (Matrix.mvPolynomialMinor R r c) = 0 := by
  rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.mvPolynomialX_apply, map_sub, map_mul, segreHom_X]
  ring

local notation "I₂" => determinantalIdeal R m n (Fin 2)

/-- Modulo the `2 × 2` minors, the column indices of two variables can be exchanged. -/
theorem mk_determinantalIdeal_X_mul_X (i i' : m) (j j' : n) :
    Ideal.Quotient.mk I₂ (X (i, j)) * Ideal.Quotient.mk I₂ (X (i', j')) =
      Ideal.Quotient.mk I₂ (X (i, j')) * Ideal.Quotient.mk I₂ (X (i', j)) := by
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
  have := mvPolynomialMinor_mem_determinantalIdeal (R := R) ![i, i'] ![j, j']
  rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_fin_two] at this
  simpa using this

/-- Let `g` take values in a commutative monoid, with `g a b * g a' b' = g a b' * g a' b`. Then the
product of the `g a_k b_k` along two lists of the same length does not change when the second list
is permuted. -/
private theorem prod_zipWith_eq_of_perm {α β M : Type*} [CommMonoid M] {g : α → β → M}
    (hg : ∀ a a' b b', g a b * g a' b' = g a b' * g a' b) {l' l'' : List β} (h : l'.Perm l'')
    (l : List α) (hl : l.length = l'.length) :
    (List.zipWith g l l').prod = (List.zipWith g l l'').prod := by
  induction h generalizing l with
  | nil => rfl
  | cons x _ ih =>
    obtain _ | ⟨a, l⟩ := l
    · simp at hl
    · rw [List.zipWith_cons_cons, List.zipWith_cons_cons, List.prod_cons, List.prod_cons,
        ih l (by simpa using hl)]
  | swap x y t =>
    obtain _ | ⟨a, _ | ⟨b, l⟩⟩ := l
    · simp at hl
    · simp at hl
    · simp only [List.zipWith_cons_cons, List.prod_cons, ← mul_assoc]
      rw [hg]
  | trans h _ ih ih' => rw [ih l hl, ih' l (hl.trans h.length_eq)]

variable (R) in
/-- The class of `X_{i_1 j_1} ⋯ X_{i_d j_d}` for lists of indices `i` and `j`. -/
private noncomputable def zipProd (l : List m) (l' : List n) : MvPolynomial (m × n) R ⧸ I₂ :=
  (List.zipWith (fun i j ↦ Ideal.Quotient.mk I₂ (X (i, j))) l l').prod

/-- Permuting the column indices does not change the class of the product. -/
private theorem zipProd_perm_right {l' l'' : List n} (h : l'.Perm l'') (l : List m)
    (hl : l.length = l'.length) : zipProd R l l' = zipProd R l l'' :=
  prod_zipWith_eq_of_perm mk_determinantalIdeal_X_mul_X h l hl

/-- Permuting the row indices does not change the class of the product. -/
private theorem zipProd_perm_left {l l₁ : List m} (h : l.Perm l₁) (l' : List n)
    (hl : l.length = l'.length) : zipProd R l l' = zipProd R l₁ l' := by
  rw [zipProd, zipProd, ← List.zipWith_flip, ← List.zipWith_flip _ l₁]
  refine prod_zipWith_eq_of_perm (fun j j' i i' ↦ ?_) h l' hl.symm
  rw [flip, flip, flip, flip, mul_comm, mk_determinantalIdeal_X_mul_X]

/-- The class of `X_{i_1 j_1} ⋯ X_{i_d j_d}` for multisets of row and column indices of the same
cardinality, and zero if the cardinalities differ. -/
private noncomputable def tableProd (S : Multiset m) (T : Multiset n) :
    MvPolynomial (m × n) R ⧸ I₂ :=
  if S.card = T.card then zipProd R S.toList T.toList else 0

private theorem mk_X_mul_tableProd (i : m) (j : n) (S : Multiset m) (T : Multiset n) :
    Ideal.Quotient.mk I₂ (X (i, j)) * tableProd S T = tableProd (R := R) (i ::ₘ S) (j ::ₘ T) := by
  simp only [tableProd, Multiset.card_cons, add_left_inj, mul_ite, mul_zero]
  split_ifs with h
  · have hS : (i ::ₘ S).toList.Perm (i :: S.toList) := by
      rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.cons_coe, Multiset.coe_toList]
    have hT : (j ::ₘ T).toList.Perm (j :: T.toList) := by
      rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.cons_coe, Multiset.coe_toList]
    rw [zipProd_perm_left hS _ (by simp [h]), zipProd_perm_right hT _ (by simp [h]), zipProd,
      zipProd, List.zipWith_cons_cons, List.prod_cons]
  · rfl

variable (R m n) in
/-- The retraction of the Segre homomorphism modulo the `2 × 2` minors, on the basis of
monomials. -/
private noncomputable def segreRetraction :
    MvPolynomial (m ⊕ n) R →ₗ[R] MvPolynomial (m × n) R ⧸ I₂ :=
  (basisMonomials (m ⊕ n) R).constr R fun d ↦
    tableProd (Finsupp.sumFinsuppAddEquivProdFinsupp d).1.toMultiset
      (Finsupp.sumFinsuppAddEquivProdFinsupp d).2.toMultiset

private theorem segreRetraction_monomial (d : m ⊕ n →₀ ℕ) :
    segreRetraction R m n (monomial d 1) =
      tableProd (Finsupp.sumFinsuppAddEquivProdFinsupp d).1.toMultiset
        (Finsupp.sumFinsuppAddEquivProdFinsupp d).2.toMultiset := by
  have h : monomial d (1 : R) = basisMonomials (m ⊕ n) R d := by rw [coe_basisMonomials]
  rw [segreRetraction, h, Module.Basis.constr_basis]

private theorem segreRetraction_X_mul_X_mul (i : m) (j : n) (x : MvPolynomial (m ⊕ n) R) :
    segreRetraction R m n (X (.inl i) * X (.inr j) * x) =
      Ideal.Quotient.mk I₂ (X (i, j)) * segreRetraction R m n x := by
  have h : segreRetraction R m n ∘ₗ LinearMap.mulLeft R (X (.inl i) * X (.inr j)) =
      LinearMap.mulLeft R (Ideal.Quotient.mk I₂ (X (i, j))) ∘ₗ segreRetraction R m n := by
    refine (basisMonomials (m ⊕ n) R).ext fun d ↦ ?_
    have hi : Finsupp.sumFinsuppAddEquivProdFinsupp (Finsupp.single (.inl i : m ⊕ n) 1) =
        (Finsupp.single i 1, 0) := by
      classical ext <;> simp [Finsupp.single_apply]
    have hj : Finsupp.sumFinsuppAddEquivProdFinsupp (Finsupp.single (.inr j : m ⊕ n) 1) =
        (0, Finsupp.single j 1) := by
      classical ext <;> simp [Finsupp.single_apply]
    have hX : X (.inl i) * (X (.inr j) * monomial d (1 : R)) =
        monomial (.single (.inl i) 1 + (.single (.inr j) 1 + d)) 1 := by
      simp only [X, monomial_mul_monomial, one_mul]
    simp only [coe_basisMonomials, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_assoc, hX,
      segreRetraction_monomial, mk_X_mul_tableProd, map_add, hi, hj]
    simp
  exact LinearMap.congr_fun h x

/-- The retraction is linear over the source of the Segre homomorphism. -/
private theorem segreRetraction_segreHom_mul (p : MvPolynomial (m × n) R)
    (x : MvPolynomial (m ⊕ n) R) : segreRetraction R m n (segreHom R m n p * x) =
      Ideal.Quotient.mk I₂ p * segreRetraction R m n x := by
  induction p using MvPolynomial.induction_on generalizing x with
  | C a =>
    rw [← algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def, map_smul,
      Ideal.Quotient.mk_algebraMap, ← Algebra.smul_def]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | mul_X p q hp =>
    rw [map_mul (segreHom R m n), mul_assoc, hp, segreHom_X, segreRetraction_X_mul_X_mul,
      map_mul, mul_assoc]

private theorem segreRetraction_one : segreRetraction R m n 1 = 1 := by
  rw [← C_1, ← monomial_zero', segreRetraction_monomial]
  simp [tableProd, zipProd]

private theorem segreRetraction_segreHom (p : MvPolynomial (m × n) R) :
    segreRetraction R m n (segreHom R m n p) = Ideal.Quotient.mk I₂ p := by
  simpa only [mul_one, segreRetraction_one] using segreRetraction_segreHom_mul p 1

variable (R m n) in
/-- **The kernel of the Segre homomorphism** is the ideal of the `2 × 2` minors of the generic
matrix. -/
theorem ker_segreHom :
    RingHom.ker (segreHom R m n : MvPolynomial (m × n) R →+* MvPolynomial (m ⊕ n) R) = I₂ := by
  refine le_antisymm (fun p hp ↦ ?_)
    (determinantalIdeal_le_iff.2 fun r c ↦ RingHom.mem_ker.2 (segreHom_mvPolynomialMinor r c))
  rw [RingHom.mem_ker, RingHom.coe_coe] at hp
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← segreRetraction_segreHom, hp, map_zero]

variable (R m n) in
/-- The homomorphism `R[X_ij] ⧸ (2 × 2 minors) → R[s_i, t_j]` induced by the Segre homomorphism. -/
noncomputable def segreQuotientHom : MvPolynomial (m × n) R ⧸ I₂ →ₐ[R] MvPolynomial (m ⊕ n) R :=
  Ideal.Quotient.liftₐ I₂ (segreHom R m n) fun _ hp ↦ RingHom.mem_ker.1 ((ker_segreHom R m n).ge hp)

/-- The induced homomorphism sends the class of `p` to its image under the Segre homomorphism. -/
@[simp]
theorem segreQuotientHom_mk (p : MvPolynomial (m × n) R) :
    segreQuotientHom R m n (Ideal.Quotient.mk I₂ p) = segreHom R m n p := by
  rw [segreQuotientHom, ← Ideal.Quotient.mkₐ_eq_mk R, ← AlgHom.comp_apply,
    Ideal.Quotient.liftₐ_comp]

variable (R m n) in
/-- **The Segre homomorphism is pure** modulo the `2 × 2` minors: it has a retraction that is linear
over its source. -/
theorem isPure_segreQuotientHom :
    (segreQuotientHom R m n : MvPolynomial (m × n) R ⧸ I₂ →+* MvPolynomial (m ⊕ n) R).IsPure := by
  let : Algebra (MvPolynomial (m × n) R ⧸ I₂) (MvPolynomial (m ⊕ n) R) :=
    (segreQuotientHom R m n : MvPolynomial (m × n) R ⧸ I₂ →+* MvPolynomial (m ⊕ n) R).toAlgebra
  let ρ : MvPolynomial (m ⊕ n) R →ₗ[MvPolynomial (m × n) R ⧸ I₂] MvPolynomial (m × n) R ⧸ I₂ :=
    { segreRetraction R m n with
      map_smul' x y := by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.coe_coe, segreQuotientHom_mk,
          RingHom.id_apply, smul_eq_mul]
        exact segreRetraction_segreHom_mul p y }
  refine RingHom.isPure_algebraMap_iff.2
    (LinearMap.isPure_of_comp_eq_id (g := ρ) (LinearMap.ext_ring ?_))
  rw [LinearMap.comp_apply, Algebra.linearMap_apply, map_one (algebraMap _ _), LinearMap.id_apply]
  -- `ρ` is `segreRetraction` as a function
  exact segreRetraction_one

end MvPolynomial
