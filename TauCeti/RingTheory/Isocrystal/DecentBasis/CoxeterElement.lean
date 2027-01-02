/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.GroupTheory.Coxeter.TwistedCoxeterElement.Basic
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.Polynomial.DivX
import TauCeti.RingTheory.AdjoinRoot.Basis
import TauCeti.RingTheory.Isocrystal.DecentBasis.Companion

/-!
# Coxeter elements and matrices with given Newton slopes

Let `L` be a field with a valuation `v` and an endomorphism `σ` which fixes an element `π ≠ 0` with
`v π < 1`. Let `c` be a Coxeter element of `S_(n+1)`, a product of all adjacent transpositions in
some order, with permutation matrix `M_c`, so that `M_c e_j = e_(c j)`. Let `w` be an integral
vector and `ν` a Newton vector of length `n + 1` with `ν ≼ (w n, …, w 0)` in the dominance order.
This file constructs an upper triangular matrix `U` with integral entries and diagonal entries of
valuation `1` such that `x ↦ U M_c diag(π ^ w) σ(x)` has the Newton slopes `ν`. If all partial sums
of `ν` except the total are strictly smaller than those of `(w n, …, w 0)`, then the entries of `U`
off the diagonal have valuation less than `1`.

The matrices are related to Steinberg's cross-section of the adjoint quotient, whose elements are
products over the letters of a Coxeter word, and to the factorizations of companion matrices into
elementary ones due to Fiedler, which exist for every order of the factors.

## The proof

There is a monic polynomial `P` with coefficients fixed by `σ` such that `Φ(p) = X * σ(p)` has the
Newton slopes `ν` on `L[X] / (P)`, with bounds for the valuations of the coefficients of `P`
(`TauCeti.exists_monic_semilinearMap_hasNewtonSlopes`). Put `d_i = π ^ w i`. It suffices to find
polynomials `f_0, …, f_n` which represent a basis of `L[X] / (P)`, are fixed by `σ`, and satisfy
`X * f_i = ∑ k, d_i * U_(k, c i) * f_k` modulo `P`.

Let `H_m` be the quotient of `P` by `X ^ (n + 1 - m)`, a monic polynomial of degree `m`, so that
`H_0 = 1`, `H_(n+1) = P` and `H_(m+1) = X * H_m - x_m * d_0 ⋯ d_m` for certain `x_m`. The
polynomials `f_i` are constructed by induction on `n`. A Coxeter element of `S_(n+2)` arises from a
Coxeter element `c` of `S_(n+1)` by multiplication with the last adjacent transposition on the left
or on the right. In both cases the index `n + 1` is inserted into the cycle `c` directly after an
index `q`. The relations for `c` hold exactly, except that the relation for `q` has an error term,
which is a multiple of `H_(n+1)` after the insertion. The new polynomial `f_(n+1)` is either a
multiple of `H_(n+1)`, or a constant if the other ones are multiplied by `X`, according to the index
at which the next insertion takes place. The new entries of `U` off the diagonal are among `0`,
`x_n` and the old entries. The polynomials `f_0, …, f_n` have distinct degrees at most `n`, so they
represent a basis. At the end the error term is a multiple of `P`, and one diagonal entry of `U` is
`x_n = -P(0) / (d_0 ⋯ d_n)`, which has valuation `1`.

## Main results

* `TauCeti.exists_blockTriangular_mul_permMatrix_mul_diagonal_hasNewtonSlopes`: the matrix `U` for a
  Coxeter element `c`, a Newton vector `ν` and an integral vector `w`.

## References

* R. Steinberg, *Regular elements of semi-simple algebraic groups*, Publ. Math. IHÉS 25 (1965),
  49–80, §7.
* M. Fiedler, *A note on companion matrices*, Linear Algebra Appl. 372 (2003), 325–331.
* R. Kottwitz and M. Rapoport, *On the existence of F-crystals*, Comment. Math. Helv. 78 (2003),
  153–184, for the companion matrices.
-/

public section

open Finset Module Polynomial

namespace TauCeti

variable {L : Type*} [Field L]

/-- The data of the inductive construction for a permutation `c` of `{0, …, n}`. They consist of an
upper triangular matrix `U` with diagonal entries `1` and other entries in `S`, and of polynomials
`f_0, …, f_n` which are fixed by `σ`, nonzero and of distinct degrees at most `n`. For `i ≠ q` they
satisfy the relation `X * f_i = ∑ k, d_i * U_(k, c i) * f_k`. The relation for `i = q` has the error
term `ρ * X * H_n - d_q * f_(c q)`, where `d_q * f_(c q)` is the constant `ρ * d_0 ⋯ d_n`. -/
private structure IsCoxeterChain (σ : L →+* L) (S : AddSubgroup L) (d : ℕ → L) (H : ℕ → L[X])
    (c : Equiv.Perm ℕ) (n q : ℕ) (U : ℕ → ℕ → L) (f : ℕ → L[X]) (ρ : L) : Prop where
  ne_zero : ρ ≠ 0
  upper {k j : ℕ} : j < k → U k j = 0
  diag (k : ℕ) : U k k = 1
  mem {k j : ℕ} : k ≠ j → U k j ∈ S
  map {k : ℕ} : k ≤ n → (f k).map σ = f k
  apply_ne_zero {k : ℕ} : k ≤ n → f k ≠ 0
  natDegree_le {k : ℕ} : k ≤ n → (f k).natDegree ≤ n
  injOn : Set.InjOn (fun k ↦ (f k).natDegree) (Set.Iic n)
  mul_eq : C (d q) * f (c q) = C (ρ * ∏ j ∈ range (n + 1), d j)
  X_mul {i : ℕ} : i ≤ n → X * f i = ∑ k ∈ range (n + 1), C (d i * U k (c i)) * f k +
    if i = q then C ρ * (X * H n) - C (d q) * f (c q) else 0

variable {σ : L →+* L} {S : AddSubgroup L} {d x : ℕ → L} {H : ℕ → L[X]} {c c' : Equiv.Perm ℕ}
  {n q : ℕ} {U : ℕ → ℕ → L} {f : ℕ → L[X]} {ρ : L}

/-- The matrix after the insertion of the index `m`, for `p = c q`. The new column `m` is the old
column `p` with the diagonal entry replaced by `y` and with a new diagonal entry `1`, and the new
column `p` is a standard basis vector. -/
private def insertEntry (U : ℕ → ℕ → L) (p m : ℕ) (y : L) (k j : ℕ) : L :=
  if j = m then if k = m then 1 else if k = p then y else U k p
  else if j = p then if k = p then 1 else 0 else U k j

/-- `c'` arises from the permutation `c` of `{0, …, n}` by the insertion of `n + 1` into its cycle
decomposition directly after `q`. -/
private structure IsInsertion (c c' : Equiv.Perm ℕ) (n q : ℕ) : Prop where
  mapsTo : Set.MapsTo c (Set.Iic n) (Set.Iic n)
  le : q ≤ n
  apply_eq : c' q = n + 1
  apply_succ : c' (n + 1) = c q
  apply_of_ne : ∀ i ≤ n, i ≠ q → c' i = c i

private theorem IsInsertion.apply_le (hc : IsInsertion c c' n q) {i : ℕ} (hi : i ≤ n) :
    c i ≤ n :=
  hc.mapsTo hi

/-- The new matrix is upper triangular. -/
private theorem insertEntry_of_lt (hU : ∀ {k j}, j < k → U k j = 0) {p : ℕ} (hp : p ≤ n) (y : L)
    {k j : ℕ} (hkj : j < k) : insertEntry U p (n + 1) y k j = 0 := by
  simp only [insertEntry]
  split_ifs <;> first | omega | exact hU (by omega) | rfl

/-- The diagonal entries of the new matrix are `1`. -/
private theorem insertEntry_self (hU : ∀ k, U k k = 1) (p m : ℕ) (y : L) (k : ℕ) :
    insertEntry U p m y k k = 1 := by
  simp only [insertEntry]
  split_ifs <;> first | rfl | exact hU k

/-- The entries of the new matrix off the diagonal lie in `S`. -/
private theorem insertEntry_mem (hU : ∀ {k j}, k ≠ j → U k j ∈ S) (p m : ℕ) {y : L} (hy : y ∈ S)
    {k j : ℕ} (hkj : k ≠ j) : insertEntry U p m y k j ∈ S := by
  simp only [insertEntry]
  split_ifs
  exacts [by omega, hy, hU ‹_›, by omega, zero_mem _, hU hkj]

/-- The columns of the new matrix which are not affected by the insertion. -/
private theorem sum_insertEntry_of_ne (hc : IsInsertion c c' n q)
    (hU : ∀ {k j}, j < k → U k j = 0) (a y : L) (g : ℕ → L[X]) {i : ℕ} (hi : i ≤ n)
    (hiq : i ≠ q) :
    ∑ k ∈ range (n + 1 + 1), C (a * insertEntry U (c q) (n + 1) y k (c' i)) * g k =
      ∑ k ∈ range (n + 1), C (a * U k (c i)) * g k := by
  have hci := hc.apply_le hi
  have (k : ℕ) : insertEntry U (c q) (n + 1) y k (c' i) = U k (c i) := by
    rw [insertEntry, hc.apply_of_ne i hi hiq, ite_eq_right (by omega),
      ite_eq_right (c.injective.ne hiq)]
  simp only [this]
  rw [sum_range_succ, hU (Nat.lt_succ_of_le hci), mul_zero, C_0, zero_mul, add_zero]

/-- The column `c' (n + 1)` of the new matrix is a standard basis vector. -/
private theorem sum_insertEntry_succ (hc : IsInsertion c c' n q) (a y : L) (g : ℕ → L[X]) :
    ∑ k ∈ range (n + 1 + 1), C (a * insertEntry U (c q) (n + 1) y k (c' (n + 1))) * g k =
      C a * g (c q) := by
  have hp := hc.apply_le hc.le
  rw [Finset.sum_eq_single (c q)]
  · simp [insertEntry, hc.apply_succ, show c q ≠ n + 1 by omega]
  · intro k _ hk
    simp [insertEntry, hc.apply_succ, show c q ≠ n + 1 by omega, hk]
  · exact fun h ↦ absurd (mem_range.2 (by omega)) h

/-- The column `c' q = n + 1` of the new matrix, in terms of the column `c q` of the old one. -/
private theorem sum_insertEntry_self (hc : IsInsertion c c' n q) (hU : ∀ k, U k k = 1) (a y : L)
    (g : ℕ → L[X]) :
    ∑ k ∈ range (n + 1 + 1), C (a * insertEntry U (c q) (n + 1) y k (c' q)) * g k =
      ∑ k ∈ range (n + 1), C (a * U k (c q)) * g k + C (a * (y - 1)) * g (c q) +
        C a * g (n + 1) := by
  have hp := hc.apply_le hc.le
  have hmem : c q ∈ range (n + 1) := mem_range.2 (by omega)
  have hrest : ∀ k ∈ (range (n + 1)).erase (c q),
      C (a * insertEntry U (c q) (n + 1) y k (n + 1)) * g k = C (a * U k (c q)) * g k :=
    fun k hk ↦ by
      obtain ⟨hk, hk'⟩ := mem_erase.1 hk
      have := mem_range.1 hk'
      simp [insertEntry, hk, show k ≠ n + 1 by omega]
  have hy : insertEntry U (c q) (n + 1) y (c q) (n + 1) = y := by
    simp [insertEntry, show c q ≠ n + 1 by omega]
  rw [sum_range_succ, hc.apply_eq, insertEntry_self hU, mul_one, ← Finset.add_sum_erase _ _ hmem,
    ← Finset.add_sum_erase _ _ hmem, sum_congr rfl hrest, hU, hy]
  simp only [C_mul, C_sub, C_1]
  ring

/-- The relation of a chain for the index `q`, in terms of the next polynomial `H (n + 1)`. -/
private theorem IsCoxeterChain.X_mul_self (h : IsCoxeterChain σ S d H c n q U f ρ) (hq : q ≤ n)
    (hH : H (n + 1) = X * H n - C (x n * ∏ j ∈ range (n + 1), d j)) :
    X * f q = ∑ k ∈ range (n + 1), C (d q * U k (c q)) * f k + C (d q * (x n - 1)) * f (c q) +
      C ρ * H (n + 1) := by
  have hm := h.mul_eq
  rw [h.X_mul hq, ite_eq_left rfl, hH]
  simp only [C_mul, C_sub, C_1] at hm ⊢
  linear_combination (-C (x n)) * hm

/-- Injectivity on `{0, …, n + 1}` from injectivity on `{0, …, n}`. -/
private theorem injOn_Iic_succ {g : ℕ → ℕ} (h : Set.InjOn g (Set.Iic n))
    (hne : ∀ k ≤ n, g k ≠ g (n + 1)) : Set.InjOn g (Set.Iic (n + 1)) := by
  rw [← Order.succ_eq_add_one, Order.Iic_succ, Set.injOn_insert (by simp)]
  exact ⟨h, fun ⟨k, hk, hkn⟩ ↦ hne k hk hkn⟩

/-- The insertion step for `q' = n + 1`: the new polynomial is a multiple of `H (n + 1)`. -/
private theorem IsCoxeterChain.succ_last (h : IsCoxeterChain σ S d H c n q U f ρ)
    (hc : IsInsertion c c' n q) (hd : ∀ j, d j ≠ 0) (hσd : ∀ j, σ (d j) = d j) (hσρ : σ ρ = ρ)
    (hx : x n ∈ S) (hH : H (n + 1) = X * H n - C (x n * ∏ j ∈ range (n + 1), d j))
    (hHσ : (H (n + 1)).map σ = H (n + 1)) (hHdeg : (H (n + 1)).natDegree = n + 1) :
    IsCoxeterChain σ S d H c' (n + 1) (n + 1) (insertEntry U (c q) (n + 1) (x n))
      (Function.update f (n + 1) (C (ρ / d q) * H (n + 1))) (ρ / d q) := by
  have hp := hc.apply_le hc.le
  have hρ : ρ / d q ≠ 0 := div_ne_zero h.ne_zero (hd q)
  have hρ' : C (d q) * C (ρ / d q) = C ρ := by rw [← C_mul, mul_div_cancel₀ _ (hd q)]
  have hHne : H (n + 1) ≠ 0 := fun h0 ↦ by simp [h0] at hHdeg
  set g := Function.update f (n + 1) (C (ρ / d q) * H (n + 1))
  have hg {k : ℕ} (hk : k ≤ n) : g k = f k := Function.update_of_ne (by omega) _ _
  have hgn : g (n + 1) = C (ρ / d q) * H (n + 1) := Function.update_self ..
  have hdeg : (g (n + 1)).natDegree = n + 1 := by rw [hgn, natDegree_C_mul hρ, hHdeg]
  have hsum (i : ℕ) : ∑ k ∈ range (n + 1), C (d i * U k (c i)) * g k =
      ∑ k ∈ range (n + 1), C (d i * U k (c i)) * f k :=
    sum_congr rfl fun k hk ↦ by rw [hg (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  refine ⟨hρ, insertEntry_of_lt h.upper hp _, insertEntry_self h.diag _ _ _,
    insertEntry_mem h.mem _ _ hx, fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_, ?_, ?_, fun {i} hi ↦ ?_⟩
  · obtain hk | rfl := Nat.le_succ_iff.1 hk
    · rw [hg hk, h.map hk]
    · rw [hgn, Polynomial.map_mul, map_C, map_div₀, hσρ, hσd, hHσ]
  · obtain hk | rfl := Nat.le_succ_iff.1 hk
    · exact hg hk ▸ h.apply_ne_zero hk
    · exact hgn ▸ mul_ne_zero (C_ne_zero.2 hρ) hHne
  · obtain hk | rfl := Nat.le_succ_iff.1 hk
    · exact hg hk ▸ (h.natDegree_le hk).trans n.le_succ
    · exact hdeg.le
  · refine injOn_Iic_succ ((h.injOn.congr fun k hk ↦ ?_)) fun k hk ↦ ?_
    · rw [hg hk]
    · have := h.natDegree_le hk
      rw [hg hk, hdeg]
      omega
  · rw [hc.apply_succ, hg hp, prod_range_succ]
    have hm := h.mul_eq
    refine mul_left_cancel₀ (C_ne_zero.2 (hd q)) ?_
    simp only [C_mul] at hm ⊢
    linear_combination C (d (n + 1)) * hm -
      (C (∏ j ∈ range (n + 1), d j) * C (d (n + 1))) * hρ'
  · obtain hi | rfl := Nat.le_succ_iff.1 hi
    · rw [ite_eq_right (by omega), add_zero, hg hi]
      obtain rfl | hiq := eq_or_ne i q
      · rw [sum_insertEntry_self hc h.diag, hsum, hg hp, hgn, h.X_mul_self hi hH, ← mul_assoc,
          hρ']
      · rw [sum_insertEntry_of_ne hc h.upper _ _ _ hi hiq, h.X_mul hi, ite_eq_right hiq, add_zero,
          hsum]
    · rw [ite_eq_left rfl, sum_insertEntry_succ hc, hc.apply_succ, hgn]
      ring

/-- The insertion step for `q' = q`: the old polynomials are multiplied by `X`, and the new
polynomial is constant. -/
private theorem IsCoxeterChain.succ_self (h : IsCoxeterChain σ S d H c n q U f ρ)
    (hc : IsInsertion c c' n q) (hd : ∀ j, d j ≠ 0) (hσd : ∀ j, σ (d j) = d j) (hσρ : σ ρ = ρ)
    (hx : x n ∈ S) (hH : H (n + 1) = X * H n - C (x n * ∏ j ∈ range (n + 1), d j)) :
    IsCoxeterChain σ S d H c' (n + 1) q (insertEntry U (c q) (n + 1) (x n))
      (Function.update (fun k ↦ X * f k) (n + 1)
        (C (ρ * (∏ j ∈ range (n + 1 + 1), d j) / d q))) ρ := by
  have hp := hc.apply_le hc.le
  have hb : ρ * (∏ j ∈ range (n + 1 + 1), d j) / d q ≠ 0 :=
    div_ne_zero (mul_ne_zero h.ne_zero (prod_ne_zero_iff.2 fun j _ ↦ hd j)) (hd q)
  set g := Function.update (fun k ↦ X * f k) (n + 1)
    (C (ρ * (∏ j ∈ range (n + 1 + 1), d j) / d q))
  have hg {k : ℕ} (hk : k ≤ n) : g k = X * f k := Function.update_of_ne (by omega) _ _
  have hgn : g (n + 1) = C (ρ * (∏ j ∈ range (n + 1 + 1), d j) / d q) := Function.update_self ..
  have hdeg {k : ℕ} (hk : k ≤ n) : (g k).natDegree = (f k).natDegree + 1 := by
    rw [hg hk, natDegree_X_mul (h.apply_ne_zero hk)]
  have hdeg' : (g (n + 1)).natDegree = 0 := by rw [hgn, natDegree_C]
  have hsum (i : ℕ) : ∑ k ∈ range (n + 1), C (d i * U k (c i)) * g k =
      X * ∑ k ∈ range (n + 1), C (d i * U k (c i)) * f k := by
    rw [mul_sum]
    exact sum_congr rfl fun k hk ↦ by rw [hg (Nat.lt_succ_iff.1 (mem_range.1 hk)), mul_left_comm]
  have hcancel : C (d q) * g (n + 1) = C (ρ * ∏ j ∈ range (n + 1 + 1), d j) := by
    rw [hgn, ← C_mul, mul_div_cancel₀ _ (hd q)]
  refine ⟨h.ne_zero, insertEntry_of_lt h.upper hp _, insertEntry_self h.diag _ _ _,
    insertEntry_mem h.mem _ _ hx, fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_, ?_, ?_, fun {i} hi ↦ ?_⟩
  · obtain hk | rfl := Nat.le_succ_iff.1 hk
    · rw [hg hk, Polynomial.map_mul, map_X, h.map hk]
    · rw [hgn, map_C, map_div₀, map_mul, hσρ, hσd, map_prod, prod_congr rfl fun j _ ↦ hσd j]
  · obtain hk | rfl := Nat.le_succ_iff.1 hk
    · exact hg hk ▸ mul_ne_zero X_ne_zero (h.apply_ne_zero hk)
    · exact hgn ▸ C_ne_zero.2 hb
  · obtain hk | rfl := Nat.le_succ_iff.1 hk
    · exact hdeg hk ▸ Nat.succ_le_succ (h.natDegree_le hk)
    · exact hdeg' ▸ Nat.zero_le _
  · refine injOn_Iic_succ (((Nat.succ_injective.injOn (s := Set.univ)).comp h.injOn
      (Set.mapsTo_univ _ _)).congr fun k hk ↦ ?_) fun k hk ↦ ?_
    · exact (hdeg hk).symm
    · rw [hdeg hk, hdeg']
      exact Nat.succ_ne_zero _
  · rw [hc.apply_eq, hcancel]
  · obtain hi | rfl := Nat.le_succ_iff.1 hi
    · obtain rfl | hiq := eq_or_ne i q
      · rw [ite_eq_left rfl, sum_insertEntry_self hc h.diag, hsum, hg hp, hg hi,
          h.X_mul_self hi hH, hc.apply_eq]
        ring
      · rw [ite_eq_right hiq, add_zero, sum_insertEntry_of_ne hc h.upper _ _ _ hi hiq, hg hi,
          h.X_mul hi, ite_eq_right hiq, add_zero, hsum]
    · have hq := hc.le
      have hm := h.mul_eq
      rw [ite_eq_right (by omega), add_zero, sum_insertEntry_succ hc, hg hp]
      refine mul_left_cancel₀ (C_ne_zero.2 (hd q)) ?_
      rw [prod_range_succ] at hcancel
      simp only [C_mul] at hm hcancel ⊢
      linear_combination X * hcancel - X * C (d (n + 1)) * hm

/-- The insertion step for both positions of the error term. -/
private theorem IsCoxeterChain.exists_succ (h : IsCoxeterChain σ S d H c n q U f ρ)
    (hc : IsInsertion c c' n q) (hd : ∀ j, d j ≠ 0) (hσd : ∀ j, σ (d j) = d j) (hσρ : σ ρ = ρ)
    (hx : x n ∈ S) (hH : H (n + 1) = X * H n - C (x n * ∏ j ∈ range (n + 1), d j))
    (hHσ : (H (n + 1)).map σ = H (n + 1)) (hHdeg : (H (n + 1)).natDegree = n + 1) {q' : ℕ}
    (hq' : q' = n + 1 ∨ q' = q) :
    ∃ U f ρ, IsCoxeterChain σ S d H c' (n + 1) q' U f ρ ∧ σ ρ = ρ := by
  obtain rfl | rfl := hq'
  · exact ⟨_, _, _, h.succ_last hc hd hσd hσρ hx hH hHσ hHdeg, by rw [map_div₀, hσρ, hσd]⟩
  · exact ⟨_, _, _, h.succ_self hc hd hσd hσρ hx hH, hσρ⟩

/-- A Coxeter element of `S_(n+2)` arises from a Coxeter element `c` of `S_(n+1)` by an insertion
after `n`, or after the preimage of `n` under `c`. -/
private theorem exists_isInsertion {ω : List ℕ} (hω : ω.Perm (List.range (n + 1))) :
    ∃ (ω' : List ℕ) (q : ℕ), ω'.Perm (List.range n) ∧
      (q = n ∨ (ω'.map fun k ↦ Equiv.swap k (k + 1)).prod q = n) ∧
      IsInsertion (ω'.map fun k ↦ Equiv.swap k (k + 1)).prod
        (ω.map fun k ↦ Equiv.swap k (k + 1)).prod n q := by
  obtain ⟨ω', hω', hc⟩ := exists_perm_range_prod_map_swap_eq hω
  set c := (ω'.map fun k ↦ Equiv.swap k (k + 1)).prod
  have hfix {i : ℕ} (hi : n < i) : c i = i := prod_map_swap_apply_of_lt
    (fun k hk ↦ List.mem_range.1 (hω'.mem_iff.1 hk)) hi
  have hmaps : Set.MapsTo c (Set.Iic n) (Set.Iic n) := fun i hi ↦ by
    by_contra hlt
    have := c.injective (hfix (not_le.1 hlt))
    exact hlt (this.symm ▸ hi)
  obtain hc | hc := hc
  · refine ⟨ω', n, hω', .inl rfl, hmaps, le_rfl, ?_, ?_, fun i hi hin ↦ ?_⟩
    · rw [hc, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hfix n.lt_succ_self]
    · rw [hc, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    · rw [hc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hin (by omega)]
  · have hcn : c (c.symm n) = n := c.apply_symm_apply n
    have hle : c.symm n ≤ n := by
      by_contra! hlt
      have := hfix hlt
      omega
    refine ⟨ω', c.symm n, hω', .inr hcn, hmaps, hle, ?_, ?_, fun i hi hin ↦ ?_⟩
    · rw [hc, Equiv.Perm.mul_apply, hcn, Equiv.swap_apply_left]
    · rw [hc, Equiv.Perm.mul_apply, hfix n.lt_succ_self, Equiv.swap_apply_right, hcn]
    · have h1 : c i ≤ n := hmaps hi
      have h2 : c i ≠ n := fun h ↦ hin (by rw [← h, c.symm_apply_apply])
      rw [hc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 (by omega)]

/-- Chains exist for every Coxeter element of `S_(n+1)`, if the error term is placed at the last
index or at its preimage. -/
private theorem exists_isCoxeterChain (hd : ∀ j, d j ≠ 0) (hσd : ∀ j, σ (d j) = d j)
    (hH0 : H 0 = 1) (hx : ∀ j < n, x j ∈ S)
    (hH : ∀ j < n, H (j + 1) = X * H j - C (x j * ∏ i ∈ range (j + 1), d i))
    (hHσ : ∀ j ≤ n, (H j).map σ = H j) (hHdeg : ∀ j ≤ n, (H j).natDegree = j)
    {ω : List ℕ} (hω : ω.Perm (List.range n)) (hq : q ≤ n)
    (hqn : q = n ∨ (ω.map fun k ↦ Equiv.swap k (k + 1)).prod q = n) :
    ∃ U f ρ, IsCoxeterChain σ S d H (ω.map fun k ↦ Equiv.swap k (k + 1)).prod n q U f ρ ∧
      σ ρ = ρ := by
  induction n generalizing ω q with
  | zero =>
    obtain rfl : ω = [] := by simpa using hω
    obtain rfl : q = 0 := by omega
    refine ⟨fun k j ↦ if k = j then 1 else 0, fun _ ↦ 1, 1, ⟨one_ne_zero,
      fun h ↦ ite_eq_right h.ne', by simp, fun h ↦ (ite_eq_right h).symm ▸ zero_mem S, by simp,
      by simp, by simp, fun i hi j hj _ ↦ ?_, by simp, fun hi ↦ ?_⟩, map_one σ⟩
    · exact (Nat.le_zero.1 hi).trans (Nat.le_zero.1 hj).symm
    · simp [Nat.le_zero.1 hi, hH0]
  | succ n ih =>
    obtain ⟨ω', r, hω', hr, hc⟩ := exists_isInsertion hω
    obtain ⟨U, f, ρ, h, hρ⟩ := ih (fun j hj ↦ hx j (by omega)) (fun j hj ↦ hH j (by omega))
      (fun j hj ↦ hHσ j (by omega)) (fun j hj ↦ hHdeg j (by omega)) hω' hc.le hr
    exact h.exists_succ hc hd hσd hρ (hx n (by omega)) (hH n (by omega)) (hHσ _ le_rfl)
      (hHdeg _ le_rfl) (hqn.imp_right fun h ↦ Equiv.injective _ (h.trans hc.apply_eq.symm))

/-- The relations of a chain whose last index closes the cycle, with the coefficient `x n` in the
diagonal entry of `U` at `c n`. -/
private theorem IsCoxeterChain.X_mul_eq (h : IsCoxeterChain σ S d H c n n U f ρ)
    (hc : c n ≤ n) (hH : H (n + 1) = X * H n - C (x n * ∏ j ∈ range (n + 1), d j)) {i : ℕ}
    (hi : i ≤ n) :
    X * f i = ∑ k ∈ range (n + 1),
      C ((if k = c n ∧ c i = c n then x n else U k (c i)) * d i) * f k +
        if i = n then C ρ * H (n + 1) else 0 := by
  obtain rfl | hin := eq_or_ne i n
  · have hsplit : ∀ k ∈ range (i + 1), C ((if k = c i ∧ c i = c i then x i else U k (c i)) * d i) *
        f k = C (d i * U k (c i)) * f k +
          if k = c i then C (d i * (x i - 1)) * f k else 0 := fun k _ ↦ by
      obtain rfl | hk := eq_or_ne k (c i)
      · simp only [and_self, ite_true, h.diag, C_mul, C_sub, C_1]
        ring
      · simp [hk, mul_comm]
    rw [h.X_mul_self le_rfl hH, sum_congr rfl hsplit, sum_add_distrib, sum_ite_eq',
      ite_eq_left (mem_range.2 (Nat.lt_succ_of_le hc)), ite_eq_left rfl]
  · simp only [c.injective.ne hin, and_false, ite_false, hin, h.X_mul hi, mul_comm (d i)]

/-- The polynomials `H_j` in the construction, the quotients of `P` by the powers of `X`. -/
private theorem iterate_divX_sub_succ {P : L[X]} (hd : ∀ j, d j ≠ 0) {j : ℕ} (hj : j ≤ n) :
    divX^[n + 1 - (j + 1)] P = X * divX^[n + 1 - j] P -
      C (-(P.coeff (n - j) / ∏ i ∈ range (j + 1), d i) * ∏ i ∈ range (j + 1), d i) := by
  have := iterate_divX_succ_mul_X_add_C (n - j) P
  rw [neg_mul, div_mul_cancel₀ _ (prod_ne_zero_iff.2 fun j _ ↦ hd j), C_neg, sub_neg_eq_add,
    mul_comm, Nat.add_sub_add_right, ← this, Nat.sub_add_comm hj]

/-- A chain for the quotients of a monic polynomial `P` of degree `n + 1` by the powers of `X`. -/
private theorem exists_isCoxeterChain_iterate_divX {P : L[X]} (hP : P.Monic)
    (hPn : P.natDegree = n + 1) (hPσ : P.map σ = P) (hd : ∀ j, d j ≠ 0) (hσd : ∀ j, σ (d j) = d j)
    (hS : ∀ j < n, P.coeff (n - j) / ∏ i ∈ range (j + 1), d i ∈ S) {ω : List ℕ}
    (hω : ω.Perm (List.range n)) :
    ∃ U f ρ, IsCoxeterChain σ S d (fun j ↦ divX^[n + 1 - j] P)
      (ω.map fun k ↦ Equiv.swap k (k + 1)).prod n n U f ρ := by
  have hcoeff : P.coeff (n + 1) = 1 := hPn ▸ hP.coeff_natDegree
  obtain ⟨U, f, ρ, h, -⟩ := exists_isCoxeterChain (H := fun j ↦ divX^[n + 1 - j] P) hd hσd
    (by rw [Nat.sub_zero, iterate_divX_eq_C_iff.2 hPn.le, hcoeff, C_1])
    (fun j hj ↦ neg_mem (hS j hj)) (fun j hj ↦ iterate_divX_sub_succ hd hj.le)
    (fun j _ ↦ by rw [← iterate_divX_map, hPσ])
    (fun j hj ↦ natDegree_eq_of_le_of_coeff_ne_zero
      ((natDegree_iterate_divX_le _ _).trans (by omega)) (by
        rw [coeff_iterate_divX, show j + (n + 1 - j) = n + 1 by omega, hcoeff]
        exact one_ne_zero)) hω le_rfl (.inl rfl)
  exact ⟨U, f, ρ, h⟩

/-- For a Coxeter element `c` and a monic polynomial `P` of degree `n + 1`, the semilinear map
`p ↦ X * σ(p)` on `L[X] / (P)` has a matrix `U * M_c * diag(d)` in a suitable basis, where `U` is
upper triangular with explicit diagonal entries, and with entries off the diagonal in an additive
subgroup `S` which contains the quotients of the coefficients of `X ^ (n - j)` in `P` by
`d_0 ⋯ d_j`, for `j < n`. -/
private theorem exists_basis_toMatrix_eq_mul_permMatrix_mul_diagonal {P : L[X]} (hP : P.Monic)
    (hPn : P.natDegree = n + 1) (hPσ : P.map σ = P) {Φ : AdjoinRoot P →ₛₗ[σ] AdjoinRoot P}
    (hΦ : ∀ p, Φ (AdjoinRoot.mk P p) = AdjoinRoot.mk P (X * p.map σ)) (hd : ∀ j, d j ≠ 0)
    (hσd : ∀ j, σ (d j) = d j) (hS : ∀ j < n, P.coeff (n - j) / ∏ i ∈ range (j + 1), d i ∈ S)
    {c : Equiv.Perm (Fin (n + 1))}
    (hc : (permCoxeterSystem (n + 1)).IsTwistedCoxeterElement 1 c) :
    ∃ (U : Matrix (Fin (n + 1)) (Fin (n + 1)) L) (e : Basis (Fin (n + 1)) L (AdjoinRoot P)),
      U.BlockTriangular id ∧ (∀ i j, i ≠ j → U i j ∈ S) ∧
      (∀ i, U i i = 1 ∨ U i i = -(P.coeff 0 / ∏ i ∈ range (n + 1), d i)) ∧
      e.toMatrix (Φ ∘ e) =
        U * Equiv.Perm.permMatrix L c⁻¹ * Matrix.diagonal fun i : Fin (n + 1) ↦ d i := by
  obtain ⟨l, hl, hmem, rfl⟩ := CoxeterSystem.isTwistedCoxeterElement_one_iff.1 hc
  have hω : (l.map Fin.val).Perm (List.range n) := by
    refine (List.perm_ext_iff_of_nodup (hl.map Fin.val_injective) List.nodup_range).2 fun k ↦ ?_
    simp only [List.mem_map, List.mem_range]
    exact ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ i.isLt, fun hk ↦ ⟨⟨k, hk⟩, hmem _, rfl⟩⟩
  obtain ⟨U, f, ρ, h⟩ := exists_isCoxeterChain_iterate_divX hP hPn hPσ hd hσd hS hω
  set c := (permCoxeterSystem (n + 1)).wordProd l
  set c' := ((l.map Fin.val).map fun k ↦ Equiv.swap k (k + 1)).prod
  have hcc (i : Fin (n + 1)) : c' i = c i := (val_permCoxeterSystem_wordProd_apply l i).symm
  have hrel {i : ℕ} (hi : i ≤ n) := h.X_mul_eq ((hcc (Fin.last n)).trans_le (Fin.is_le _))
    (x := fun j ↦ -(P.coeff (n - j) / ∏ i ∈ range (j + 1), d i))
    (iterate_divX_sub_succ hd le_rfl) hi
  let e := AdjoinRoot.basisOfInjectiveNatDegree (f := fun i : Fin (n + 1) ↦ f i) hP.ne_zero
    (by rw [Fintype.card_fin, hPn]) (fun i ↦ h.apply_ne_zero i.is_le)
    (fun i ↦ (Nat.lt_succ_of_le (h.natDegree_le i.is_le)).trans_eq hPn.symm)
    fun i j hij ↦ Fin.ext (h.injOn i.is_le j.is_le hij)
  have he (i : Fin (n + 1)) : e i = AdjoinRoot.mk P (f i) :=
    AdjoinRoot.basisOfInjectiveNatDegree_apply ..
  simp only [Nat.sub_self, Function.iterate_zero, id_eq] at hrel
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) L := Matrix.of fun k j ↦
    if (k : ℕ) = c' n ∧ (j : ℕ) = c' n then -(P.coeff 0 / ∏ i ∈ range (n + 1), d i) else U k j
  have hV (k j : Fin (n + 1)) : V k j = if (k : ℕ) = c' n ∧ (j : ℕ) = c' n then
      -(P.coeff 0 / ∏ i ∈ range (n + 1), d i) else U k j := Matrix.of_apply ..
  refine ⟨V, e, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_, Matrix.ext fun k i ↦ ?_⟩
  · have hij' : (j : ℕ) < i := hij
    rw [hV, ite_eq_right (by omega), h.upper hij']
  · have hij' := Fin.val_injective.ne hij
    rw [hV, ite_eq_right (by omega)]
    exact h.mem hij'
  · rw [hV]
    split_ifs
    exacts [.inr rfl, .inl (h.diag _)]
  · have hΦe : Φ (e i) = ∑ k, (V k (c i) * d i) • e k := by
      have h0 : AdjoinRoot.mk P (if (i : ℕ) = n then C ρ * P else 0) = 0 := by
        split_ifs <;> simp
      rw [he, hΦ, h.map i.is_le, hrel i.is_le, map_add, h0, add_zero, map_sum, sum_range]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [he, AdjoinRoot.smul_mk, smul_eq_C_mul, hV, hcc]
    rw [Basis.toMatrix_apply, Function.comp_apply, hΦe, e.repr_sum_self, Matrix.mul_diagonal,
      PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply, id, Equiv.Perm.inv_symm]

/-- The elements of valuation at most `1`, or those of valuation less than `1` if the proposition
`q` holds, form an additive subgroup. -/
private theorem exists_addSubgroup_mem_iff {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation L Γ₀) (q : Prop) :
    ∃ S : AddSubgroup L, ∀ x, x ∈ S ↔ v x ≤ 1 ∧ (q → v x < 1) :=
  ⟨v.leAddSubgroup 1 ⊓ ⨅ _ : q, v.ltAddSubgroup 1, fun x ↦ by
    simp only [AddSubgroup.mem_inf, AddSubgroup.mem_iInf, Valuation.mem_leAddSubgroup_iff,
      Valuation.mem_ltAddSubgroup_iff, Units.val_one]⟩

/-- **Coxeter elements and matrices with given Newton slopes.** Let `σ` fix an element `π ≠ 0` with
`v π < 1`. Let `c` be a Coxeter element of `S_(n+1)`, a product of all adjacent transpositions in
some order. Let `w` be an integral vector, not necessarily monotone, and let `ν` be a Newton vector
with `ν ≼ (w n, …, w 0)`. Then there is an upper triangular matrix `U` with integral entries and
diagonal entries of valuation `1` such that `x ↦ U * M_c * diag(π ^ w) * σ(x)` has the Newton slopes
`ν`, for the permutation matrix `M_c` with `M_c e_j = e_(c j)`. If for `0 < m < n + 1` the `m`-th
partial sum of `ν` is less than that of `(w n, …, w 0)`, then the entries of `U` off the diagonal
have valuation less than `1`. -/
theorem exists_blockTriangular_mul_permMatrix_mul_diagonal_hasNewtonSlopes {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀} {π : L} (hπ : π ≠ 0) (hvπ : v π < 1)
    (hσπ : σ π = π) {ν : Fin (n + 1) → ℚ} (hν : IsNewtonVector ν) {w : Fin (n + 1) → ℤ}
    (h : Dominates ν fun i ↦ (w i.rev : ℚ)) {c : Equiv.Perm (Fin (n + 1))}
    (hc : (permCoxeterSystem (n + 1)).IsTwistedCoxeterElement 1 c) :
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) L, U.BlockTriangular id ∧ (∀ i j, v (U i j) ≤ 1) ∧
      (∀ i, v (U i i) = 1) ∧
      ((∀ m, 0 < m → m < n + 1 → prefixSum m ν < prefixSum m fun i ↦ (w i.rev : ℚ)) →
        ∀ i j, i ≠ j → v (U i j) < 1) ∧
      ((U * Equiv.Perm.permMatrix L c⁻¹ *
        Matrix.diagonal fun i ↦ π ^ w i).mulVecSemilinear σ).HasNewtonSlopes π ν := by
  have hvπ0 : 0 < v π := pos_iff_ne_zero.2 (v.ne_zero_iff.2 hπ)
  obtain ⟨hsum, hle⟩ := dominates_iff_forall_prefixSum_le.1 h
  obtain ⟨P, Φ, hP, hPn, hPσ, hcoeff, hP0, hΦ, hs⟩ :=
    exists_monic_semilinearMap_hasNewtonSlopes hπ hvπ hσπ hν
  let d : ℕ → L := fun i ↦ π ^ (if h : i < n + 1 then w ⟨i, h⟩ else 0)
  have hd (m : ℕ) : v (∏ i ∈ range m, d i) = v π ^ prefixSum m w := by
    rw [prefixSum_eq_sum_range_dite, prod_zpow_eq_zpow_sum_of_isUnit _ hπ.isUnit, map_zpow₀]
  have hrev (m : ℕ) : ((prefixSum m w : ℤ) : ℚ) =
      ∑ i, ν i - prefixSum (n + 1 - m) fun i ↦ (w i.rev : ℚ) := by
    rw [← hsum, ← prefixSum_comp_rev_eq_sum_sub, Int.cast_prefixSum]
    simp only [Fin.rev_rev]
  -- the off-diagonal entries are integral, and lie in the maximal ideal if `ν` is strictly smaller
  let strict : Prop := ∀ m, 0 < m → m < n + 1 → prefixSum m ν < prefixSum m fun i ↦ (w i.rev : ℚ)
  obtain ⟨S, hS⟩ := exists_addSubgroup_mem_iff v strict
  have hmem (j : ℕ) (hj : j < n) : P.coeff (n - j) / ∏ i ∈ range (j + 1), d i ∈ S := by
    have hdj : 0 < v π ^ prefixSum (j + 1) w := zpow_pos hvπ0 _
    have hw : ((prefixSum (j + 1) w : ℤ) : ℚ) =
        ∑ i, ν i - prefixSum (n - j) fun i ↦ (w i.rev : ℚ) := by
      rw [hrev, Nat.add_sub_add_right]
    rw [hS, map_div₀, hd, div_le_one₀ hdj, div_lt_one₀ hdj]
    refine ⟨(hcoeff _).trans
      (zpow_le_zpow_right_of_le_one₀ hvπ0 hvπ.le ((Int.cast_le (R := ℚ)).1 ?_)),
      fun hst ↦ (hcoeff _).trans_lt (zpow_lt_zpow_right_of_lt_one₀ hvπ0 hvπ (Int.lt_ceil.2 ?_))⟩
    · refine le_trans ?_ (Int.le_ceil _)
      linarith [hle (n - j)]
    · linarith [hst (n - j) (by omega) (by omega)]
  obtain ⟨U, e, hU, hUS, hUd, he⟩ := exists_basis_toMatrix_eq_mul_permMatrix_mul_diagonal
    (S := S) (d := d) hP hPn hPσ hΦ (fun j ↦ zpow_ne_zero _ hπ)
    (fun j ↦ by rw [map_zpow₀, hσπ]) hmem hc
  have hdiag (i) : v (U i i) = 1 := by
    obtain hi | hi := hUd i
    · rw [hi, map_one]
    · have hsum' : ∑ i, ν i = (prefixSum (n + 1) w : ℤ) := by simp [hrev]
      rw [hi, v.map_neg, map_div₀, hP0 _ hsum', hd, div_self (zpow_ne_zero _ hvπ0.ne')]
  refine ⟨U, hU, fun i j ↦ ?_, hdiag, fun hst i j hij ↦ ((hS _).1 (hUS i j hij)).2 hst, ?_⟩
  · obtain rfl | hij := eq_or_ne i j
    · exact (hdiag i).le
    · exact ((hS _).1 (hUS i j hij)).1
  · have hdw : (fun i : Fin (n + 1) ↦ d i) = fun i ↦ π ^ w i := funext fun i ↦ by
      simp only [d, i.isLt, dite_true]
    rw [← hdw, ← he]
    exact (Φ.hasNewtonSlopes_mulVecSemilinear_toMatrix_iff e).2 hs

end TauCeti
