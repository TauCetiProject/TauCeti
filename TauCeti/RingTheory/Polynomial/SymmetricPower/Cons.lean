/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.RingTheory.Polynomial.SymmetricPower
import TauCeti.Algebra.Polynomial.OfFn

/-!
# Adjoining a root in elementary symmetric coordinates

The elementary symmetric coordinates `Sym.coeffEquiv K n` of an unordered tuple are the lower
coefficients of its monic polynomial `P = ∏ (X - xᵢ)`. The formal derivative of `P` in the root `xᵢ`
is `-∏_{j ≠ i} (X - xⱼ)`, whose coefficients form the vector `TauCeti.rootDeriv x i`.

Adjoining a root `q` multiplies `P` by `X - q`. In coordinates this is an affine map with linear
part `TauCeti.consLinear q` (`Sym.coeffEquiv_cons_eq_consLinear_add`), which is injective. It is
also affine in `q`, with slope `Sym.consDeriv s`, the vector of all the coefficients of `-P`
(`Sym.coeffEquiv_cons`). Evaluation at `q` vanishes on the image of `TauCeti.consLinear q` and takes
the value `-P(q)` on `Sym.consDeriv s`, so the two are independent when `q` is not in the tuple.

The analytic counterparts are in `TauCeti.Analysis.Polynomial.SymmetricPower.Cons` and
`TauCeti.Analysis.Polynomial.SymmetricPower.Torus`.

## Main definitions

* `TauCeti.consLinear`, `Sym.consDeriv`: the derivatives of the coordinates of `q ::ₛ s` in `s` and
  in `q`.
* `TauCeti.rootDeriv`: the derivative of the coordinates of `Sym.ofFn x` in the point `x i`.

## Main results

* `TauCeti.consLinear_injective`: multiplication by `X - q` is injective in coefficients.
* `TauCeti.linearIndependent_rootDeriv`: at distinct points the derivatives in the points are
  independent.
* `Sym.coeffEquiv_cons_eq_consLinear_add`, `Sym.coeffEquiv_cons`: the coordinates of `q ::ₛ s` are
  affine in those of `s` and in `q`.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Multiplication by `X - q` on polynomials of degree less than `n`, in coefficients: the
derivative of the elementary symmetric coordinates of `q ::ₛ s` in those of `s`. -/
def consLinear (q : R) : (Fin n → R) →ₗ[R] Fin (n + 1) → R where
  toFun c := (Fin.cons 0 c : Fin (n + 1) → R) - q • (Fin.snoc c 0 : Fin (n + 1) → R)
  map_add' c d := by
    have h₁ : (Fin.cons 0 (c + d) : Fin (n + 1) → R) = Fin.cons 0 c + Fin.cons 0 d := by
      funext k; cases k using Fin.cases <;> simp
    have h₂ : (Fin.snoc (c + d) 0 : Fin (n + 1) → R) = Fin.snoc c 0 + Fin.snoc d 0 := by
      funext k; cases k using Fin.lastCases <;> simp
    rw [h₁, h₂, smul_add]
    abel
  map_smul' r c := by
    have h₁ : (Fin.cons 0 (r • c) : Fin (n + 1) → R) = r • Fin.cons 0 c := by
      funext k; cases k using Fin.cases <;> simp
    have h₂ : (Fin.snoc (r • c) 0 : Fin (n + 1) → R) = r • Fin.snoc c 0 := by
      funext k; cases k using Fin.lastCases <;> simp
    rw [h₁, h₂, RingHom.id_apply, smul_sub, smul_comm]

/-- The coordinates of `TauCeti.consLinear q c`. -/
theorem consLinear_apply (q : R) (c : Fin n → R) : consLinear q c =
    (Fin.cons 0 c : Fin (n + 1) → R) - q • (Fin.snoc c 0 : Fin (n + 1) → R) := (rfl)

/-- `TauCeti.consLinear q` multiplies by `X - q`: if `c` are the coefficients of `p`, of degree less
than `n`, the result has the coefficients of `(X - q) p`. -/
theorem consLinear_coeff (q : R) {p : R[X]} (hp : p.degree < n) :
    consLinear q (fun i : Fin n ↦ p.coeff i) = fun i : Fin (n + 1) ↦ ((X - C q) * p).coeff i := by
  funext k
  have hs : (Fin.snoc (fun i : Fin n ↦ p.coeff i) 0 : Fin (n + 1) → R) k = p.coeff k := by
    cases k using Fin.lastCases with
    | last => simpa using (coeff_eq_zero_of_degree_lt hp).symm
    | cast i => simp
  rw [consLinear_apply, Pi.sub_apply, Pi.smul_apply, hs, sub_mul, coeff_sub, coeff_C_mul,
    smul_eq_mul]
  cases k using Fin.cases <;> simp

/-- Multiplying by `X - q` raises the degree bound by one. -/
private theorem degree_X_sub_C_mul_lt (q : R) {p : R[X]} (hp : p.degree < n) :
    ((X - C q) * p).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  nontriviality R
  rw [mul_comm, (monic_X_sub_C q).degree_mul, degree_X_sub_C, Nat.cast_succ]
  exact WithBot.add_lt_add_right (by simp) hp

/-- `TauCeti.consLinear q c` is the coefficient vector of `(X - q) * Polynomial.ofFn n c`. -/
private theorem consLinear_eq_toFn [DecidableEq R] (q : R) (c : Fin n → R) :
    consLinear q c = toFn (n + 1) ((X - C q) * ofFn n c) := by
  have hc : (fun i : Fin n ↦ (ofFn n c).coeff i) = c := by
    funext i
    rw [← toFn_apply, toFn_comp_ofFn_eq_id]
  have h := consLinear_coeff q (ofFn_degree_lt c)
  rw [hc] at h
  exact h.trans (funext fun i ↦ (toFn_apply _ _ i).symm)

/-- The polynomial with coefficients `TauCeti.consLinear q c` vanishes at `q`. -/
theorem sum_consLinear_mul_pow (q : R) (c : Fin n → R) :
    ∑ k, consLinear q c k * q ^ (k : ℕ) = 0 := by
  classical
  rw [consLinear_eq_toFn, ← eval_ofFn,
    ofFn_comp_toFn_eq_id_of_degree_lt (degree_X_sub_C_mul_lt q (ofFn_degree_lt c))]
  simp

/-- Multiplication by `X - q` is injective. -/
theorem consLinear_injective (q : R) :
    Function.Injective (consLinear q : (Fin n → R) →ₗ[R] Fin (n + 1) → R) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  have h0 : (X - C q) * ofFn n c = 0 := by
    rw [← ofFn_comp_toFn_eq_id_of_degree_lt (degree_X_sub_C_mul_lt q (ofFn_degree_lt c)),
      ← consLinear_eq_toFn, hc, map_zero]
  rw [← toFn_comp_ofFn_eq_id n c, (monic_X_sub_C q).mul_right_eq_zero_iff.1 h0, map_zero]

/-- The coefficients of `-∏_{j ≠ i} (X - xⱼ)`: the derivative of the elementary symmetric
coordinates of the unordered tuple `Sym.ofFn x` in the point `x i`. -/
def rootDeriv (x : Fin n → R) (i : Fin n) : Fin n → R :=
  fun k ↦ -(Lagrange.nodal (Finset.univ.erase i) x).coeff k

/-- The coordinates of `TauCeti.rootDeriv x i`. -/
theorem rootDeriv_apply (x : Fin n → R) (i k : Fin n) :
    rootDeriv x i k = -(Lagrange.nodal (Finset.univ.erase i) x).coeff k := (rfl)

/-- The derivative in the point of a one-point tuple. -/
@[simp]
theorem rootDeriv_fin_one (x : Fin 1 → R) (i : Fin 1) : rootDeriv x i = fun _ ↦ -1 := by
  funext k
  rw [rootDeriv_apply, Subsingleton.elim i 0, Subsingleton.elim k 0]
  simp

/-- Permuting the points permutes the derivatives. -/
theorem rootDeriv_comp_perm (x : Fin n → R) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    rootDeriv (x ∘ σ) i = rootDeriv x (σ i) := by
  funext k
  rw [rootDeriv_apply, rootDeriv_apply, Lagrange.nodal_eq, Lagrange.nodal_eq]
  exact congrArg (fun p : R[X] ↦ -p.coeff k) (Finset.prod_equiv σ (by simp) fun _ _ ↦ rfl)

/-- The product omitting one factor has degree less than the number of points. -/
private theorem degree_nodal_erase_lt [Nontrivial R] (x : Fin n → R) (i : Fin n) :
    (Lagrange.nodal (Finset.univ.erase i) x).degree < n := by
  rw [Lagrange.degree_nodal, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  exact_mod_cast Nat.sub_lt i.pos one_pos

/-- After adjoining a point `q`, the derivatives in the old points are multiplied by `X - q`. -/
@[simp]
theorem rootDeriv_cons_succ (q : R) (x : Fin n → R) (i : Fin n) :
    rootDeriv (Fin.cons q x : Fin (n + 1) → R) i.succ = consLinear q (rootDeriv x i) := by
  nontriviality R
  have hprod : Lagrange.nodal (Finset.univ.erase i.succ) (Fin.cons q x : Fin (n + 1) → R) =
      (X - C q) * Lagrange.nodal (Finset.univ.erase i) x := by
    have h : (Finset.univ.erase i.succ : Finset (Fin (n + 1))) =
        Finset.cons 0 ((Finset.univ.erase i).map (Fin.succEmb n)) (by simp) := by
      ext j
      cases j using Fin.cases <;> simp [(Fin.succ_ne_zero _).symm]
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, h, Finset.prod_cons, Finset.prod_map]
    simp
  have hneg : rootDeriv x i =
      -fun k : Fin n ↦ (Lagrange.nodal (Finset.univ.erase i) x).coeff k := by
    funext k
    rw [rootDeriv_apply, Pi.neg_apply]
  rw [hneg, map_neg, consLinear_coeff q (degree_nodal_erase_lt x i)]
  funext k
  rw [rootDeriv_apply, hprod, Pi.neg_apply]

/-- The value at `y` of the polynomial with coefficients `TauCeti.rootDeriv x i`. -/
theorem sum_rootDeriv_mul_pow (x : Fin n → R) (i : Fin n) (y : R) :
    ∑ k, rootDeriv x i k * y ^ (k : ℕ) = -∏ j ∈ Finset.univ.erase i, (y - x j) := by
  nontriviality R
  have h := eval_eq_sum_range' ((natDegree_lt_iff_degree_lt Lagrange.nodal_ne_zero).2
    (degree_nodal_erase_lt x i)) y
  rw [Lagrange.eval_nodal, Finset.sum_range] at h
  simp only [rootDeriv_apply, neg_mul, Finset.sum_neg_distrib, h]

/-- At distinct points the derivatives in the points are linearly independent. -/
theorem linearIndependent_rootDeriv [IsDomain R] {x : Fin n → R} (hx : Function.Injective x) :
    LinearIndependent R (rootDeriv x) := by
  refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
  -- evaluate the polynomials at `x i`
  have h : ∑ j, g j * ∑ k, rootDeriv x j k * x i ^ (k : ℕ) = 0 := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.sum_mul]
    simpa using congrArg (· * x i ^ (k : ℕ)) (congrFun hg k)
  simp only [sum_rootDeriv_mul_pow, ← Lagrange.eval_nodal] at h
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by
    rw [Lagrange.eval_nodal_at_node (Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ i⟩),
      neg_zero, mul_zero]) (by simp)] at h
  exact (mul_eq_zero.1 h).resolve_right (neg_ne_zero.2 (Lagrange.eval_nodal_not_at_node
    fun j hj ↦ hx.ne (Finset.ne_of_mem_erase hj).symm))

end TauCeti

namespace Sym

open TauCeti

section CommRing

variable {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}

/-- The coefficients of `-P`, where `P` is the monic polynomial of `s`, including the leading one:
the derivative of the elementary symmetric coordinates of `q ::ₛ s` in `q`. -/
def consDeriv (s : Sym R n) : Fin (n + 1) → R := fun k ↦ -(toMonic s : R[X]).coeff k

/-- `Sym.consDeriv s` consists of the coefficients of the negative of the monic polynomial. -/
theorem consDeriv_apply (s : Sym R n) (k : Fin (n + 1)) :
    consDeriv s k = -(toMonic s : R[X]).coeff k := (rfl)

/-- The derivative in the point of a one-point tuple, in the empty tuple. -/
@[simp]
theorem consDeriv_nil : consDeriv (.nil : Sym R 0) = fun _ ↦ -1 := by
  funext k
  rw [consDeriv_apply, toMonic_nil, Fin.fin_one_eq_zero k]
  simp

/-- Adjoining a point `q` to `s` multiplies the polynomial with coefficients `Sym.consDeriv s` by
`X - q`. -/
@[simp]
theorem consDeriv_cons (q : R) (s : Sym R n) :
    consDeriv (q ::ₛ s) = consLinear q (consDeriv s) := by
  have h : consDeriv s = -fun k : Fin (n + 1) ↦ (toMonic s : R[X]).coeff k := rfl
  have hdeg : (toMonic s : R[X]).degree < ((n + 1 : ℕ) : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by rw [natDegree_toMonic]; exact_mod_cast n.lt_succ_self)
  rw [h, map_neg, consLinear_coeff q hdeg]
  funext k
  rw [consDeriv_apply, toMonic_cons, Pi.neg_apply]

/-- The value at `q` of the polynomial with coefficients `Sym.consDeriv s`. -/
theorem sum_consDeriv_mul_pow (s : Sym R n) (q : R) :
    ∑ k, consDeriv s k * q ^ (k : ℕ) = -(toMonic s : R[X]).eval q := by
  rw [eval_eq_sum_range, natDegree_toMonic,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ (toMonic s : R[X]).coeff k * q ^ k),
    ← Finset.sum_neg_distrib]
  simp only [consDeriv_apply, neg_mul]

/-- After adjoining a point `q`, the derivative in `q` is `Sym.consDeriv`. -/
@[simp]
theorem _root_.TauCeti.rootDeriv_cons_zero (q : R) (x : Fin n → R) :
    rootDeriv (Fin.cons q x : Fin (n + 1) → R) 0 = consDeriv (ofFn x) := by
  funext k
  have h : (Finset.univ.erase 0 : Finset (Fin (n + 1))) = Finset.univ.map (Fin.succEmb n) := by
    ext j
    cases j using Fin.cases <;> simp
  rw [rootDeriv_apply, consDeriv_apply, toMonic_ofFn, Lagrange.nodal_eq, h, Finset.prod_map]
  simp

end CommRing

variable {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}

/-- `Sym.consDeriv s` in the elementary symmetric coordinates of `s`. -/
theorem consDeriv_eq_neg_snoc (s : Sym K n) :
    consDeriv s = -(Fin.snoc (coeffEquiv K n s) 1 : Fin (n + 1) → K) := by
  funext k
  rw [consDeriv_apply, Pi.neg_apply]
  congr 1
  cases k using Fin.lastCases with
  | last =>
    have h := monic_toMonic s
    rw [Monic, leadingCoeff, natDegree_toMonic] at h
    simp [h]
  | cast i => rw [Fin.snoc_castSucc, coeffEquiv_apply_eq_coeff, Fin.val_castSucc]

/-- The elementary symmetric coordinates of `q ::ₛ s` are affine in `q`, with slope
`Sym.consDeriv s`. -/
theorem coeffEquiv_cons (q : K) (s : Sym K n) : coeffEquiv K (n + 1) (q ::ₛ s) =
    (Fin.cons 0 (coeffEquiv K n s) : Fin (n + 1) → K) + q • consDeriv s := by
  funext k
  rw [coeffEquiv_apply_eq_coeff, toMonic_cons, sub_mul, coeff_sub, coeff_C_mul, Pi.add_apply,
    Pi.smul_apply, consDeriv_apply, smul_eq_mul, mul_neg, ← sub_eq_add_neg]
  congr 1
  cases k using Fin.cases with
  | zero => simp
  | succ i => rw [Fin.val_succ, coeff_X_mul, Fin.cons_succ, coeffEquiv_apply_eq_coeff]

/-- The elementary symmetric coordinates of `q ::ₛ s` are affine in those of `s`, with linear part
`TauCeti.consLinear q`. -/
theorem coeffEquiv_cons_eq_consLinear_add (q : K) (s : Sym K n) : coeffEquiv K (n + 1) (q ::ₛ s) =
    consLinear q (coeffEquiv K n s) + Pi.single (Fin.last n) (-q) := by
  rw [coeffEquiv_cons, consLinear_apply, consDeriv_eq_neg_snoc]
  funext k
  cases k using Fin.lastCases <;>
    simp [sub_eq_add_neg, -coeffEquiv_apply, (Fin.castSucc_lt_last _).ne]

end Sym
