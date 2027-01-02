/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Combinatorics.Young.Transcendental
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# The eigenvalues of Macdonald's difference operators

On symmetric polynomials in `N` variables, Macdonald's difference operator `D_N^r` is triangular in
the monomial symmetric polynomials `m_μ`, with diagonal entry
`e_r(q^{μ₀} t^{N-1}, q^{μ₁} t^{N-2}, …, q^{μ_{N-1}})` at `μ`
(`TauCeti.Macdonald.toMatrix_differenceEnd_apply_self`). This is also its eigenvalue on the
Macdonald polynomial `P_μ`. Here we define these elements and prove that those of the first operator
`D_N^1` separate the partitions with at most `N` parts, when `q` and `t` are algebraically
independent. They still do at `t = q` when `q` is transcendental, and at `t = 1` when `q` is
transcendental over a ring of characteristic zero.

## Main definitions

* `TauCeti.Macdonald.eigenvalue q t N r μ`: the element
  `e_r(q^{μ₀} t^{N-1}, …, q^{μ_{N-1}})`.

## Main results

* `TauCeti.Macdonald.map_eigenvalue`: compatibility with specialization of `q` and `t`.
* `TauCeti.Macdonald.isUnit_eigenvalue_sub_map_iff`: a local homomorphism does not change whether
  two eigenvalues differ by a unit.
* `TauCeti.Macdonald.eigenvalue_one`: the eigenvalue of `D_N^1` is `∑ᵢ q^{μᵢ} t^{N-1-i}`.
* `TauCeti.Macdonald.eigenvalue_one_add`: its dependence on the number `N` of variables, once `N` is
  at least the number of parts. By `TauCeti.Macdonald.isUnit_eigenvalue_one_sub_iff`, for a unit `t`
  whether two of them differ by a unit does not depend on such an `N`.
* `TauCeti.Macdonald.eigenvalue_one_q_zero`: at `q = 0`, the eigenvalue of `D_N^1` at a partition
  with `ℓ ≤ N` parts is `1 + t + ⋯ + t^{N-ℓ-1}`.
* `TauCeti.Macdonald.eigenvalue_one_injOn`: for algebraically independent `q` and `t`, the
  eigenvalues of `D_N^1` separate the partitions with at most `N` parts; in particular
  (`TauCeti.Macdonald.eigenvalue_one_injective`) those of `D_n^1` separate the partitions of `n`.
* `TauCeti.Macdonald.eigenvalue_one_q_q_injOn`, `TauCeti.Macdonald.eigenvalue_one_t_one_injOn`: the
  same separation for transcendental `q` at `t = q` and, in characteristic zero, at `t = 1`.
* `TauCeti.Macdonald.isUnit_eigenvalue_one_sub_of_injOn`: over a field, such a separation makes the
  eigenvalues of `D_N^1` at comparable partitions differ by units;
  `TauCeti.Macdonald.isUnit_eigenvalue_one_sub_of_strictlyDominates` is the case of `D_n^1`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §4, pp. 321–325: the eigenvalues of `D_N^1`, which are distinct, and those of
  the `D_N^r`, (4.15).
-/

public section

open Finset MvPolynomial YoungDiagram

namespace TauCeti.Macdonald

variable {n : ℕ}

/-- The element `e_r(q^{μ₀} t^{N-1}, q^{μ₁} t^{N-2}, …, q^{μ_{N-1}})`, where `μᵢ` is the `i`-th
largest part of `μ` (zero for `i` beyond the number of parts). It is the diagonal entry at the
partition `μ` of Macdonald's difference operator `D_N^r` on the monomial symmetric polynomials. -/
noncomputable def eigenvalue {R : Type*} [CommSemiring R] (q t : R) (N r : ℕ) (μ : n.Partition) :
    R :=
  ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
    q ^ (ofPartition μ).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm r

/-- Unfolding `eigenvalue`. -/
theorem eigenvalue_def {R : Type*} [CommSemiring R] (q t : R) (N r : ℕ) (μ : n.Partition) :
    eigenvalue q t N r μ = ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
      q ^ (ofPartition μ).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm r :=
  (rfl)

/-- The diagonal entries of the identity `D_N^0` are `1`. -/
@[simp]
theorem eigenvalue_zero {R : Type*} [CommSemiring R] (q t : R) (N : ℕ) (μ : n.Partition) :
    eigenvalue q t N 0 μ = 1 := by
  simp [eigenvalue_def, Multiset.esymm]

/-- The diagonal entry of `D_N^1` at `μ` is `∑ᵢ q^{μᵢ} t^{N-1-i}`. -/
theorem eigenvalue_one {R : Type*} [CommSemiring R] (q t : R) (N : ℕ) (μ : n.Partition) :
    eigenvalue q t N 1 μ =
      ∑ i : Fin N, q ^ (ofPartition μ).rowLen i * t ^ (N - 1 - (i : ℕ)) := by
  rw [eigenvalue_def, Multiset.esymm_one, sum_eq_multiset_sum]

/-- **The diagonal entries of the first operators in different numbers of variables**: if `μ` has at
most `N` parts, then
`eigenvalue q t (N + k) 1 μ = t^k * eigenvalue q t N 1 μ + (1 + t + ⋯ + t^{k-1})`. -/
theorem eigenvalue_one_add {R : Type*} [CommSemiring R] (q t : R) {N : ℕ} (k : ℕ)
    {μ : n.Partition} (hμ : μ.parts.card ≤ N) :
    eigenvalue q t (N + k) 1 μ = t ^ k * eigenvalue q t N 1 μ + ∑ i ∈ range k, t ^ i := by
  have hrow (i : Fin k) : (ofPartition μ).rowLen (N + i) = 0 :=
    rowLen_eq_zero_iff.2 ((colLen_zero_ofPartition μ).trans_le (hμ.trans (Nat.le_add_right N i)))
  rw [eigenvalue_one, eigenvalue_one, Fin.sum_univ_add, mul_sum, ← sum_range_reflect,
    ← Fin.sum_univ_eq_sum_range fun i ↦ t ^ (k - 1 - i)]
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [Fin.val_castAdd, show N + k - 1 - (i : ℕ) = k + (N - 1 - i) by omega, pow_add]
    ring
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [Fin.val_natAdd, hrow, pow_zero, one_mul,
      show N + k - 1 - (N + (i : ℕ)) = k - 1 - i by omega]

/-- **The diagonal entries of the first operator at `q = 0`** only depend on the number of parts: if
`μ` has `ℓ` parts, then `eigenvalue 0 t N 1 μ = 1 + t + ⋯ + t^{N-ℓ-1}`, which is `0` for `N ≤ ℓ`. -/
theorem eigenvalue_one_q_zero {R : Type*} [CommSemiring R] (t : R) (N : ℕ) (μ : n.Partition) :
    eigenvalue 0 t N 1 μ = ∑ i ∈ range (N - μ.parts.card), t ^ i := by
  have hrow (i : ℕ) (hi : i < μ.parts.card) : (0 : R) ^ (ofPartition μ).rowLen i = 0 :=
    zero_pow (rowLen_ofPartition_pos_iff.2 hi).ne'
  rcases le_total μ.parts.card N with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [eigenvalue_one_add 0 t k le_rfl, eigenvalue_one, Nat.add_sub_cancel_left,
      sum_eq_zero fun i _ ↦ by rw [hrow i i.isLt, zero_mul], mul_zero, zero_add]
  · rw [eigenvalue_one, Nat.sub_eq_zero_of_le h, range_zero, sum_empty]
    exact sum_eq_zero fun i _ ↦ by rw [hrow i (i.isLt.trans_le h), zero_mul]

/-- For a unit `t`, whether the diagonal entries of the first operator at `μ` and `ν` differ by a
unit does not depend on the number of variables, as long as it is at least the number of parts of
`μ` and of `ν`. -/
theorem isUnit_eigenvalue_one_sub_iff {R : Type*} [CommRing R] {q t : R} (ht : IsUnit t)
    {N M : ℕ} {μ ν : n.Partition} (hμN : μ.parts.card ≤ N) (hνN : ν.parts.card ≤ N)
    (hμM : μ.parts.card ≤ M) (hνM : ν.parts.card ≤ M) :
    IsUnit (eigenvalue q t N 1 μ - eigenvalue q t N 1 ν) ↔
      IsUnit (eigenvalue q t M 1 μ - eigenvalue q t M 1 ν) := by
  have h : t ^ M * (eigenvalue q t N 1 μ - eigenvalue q t N 1 ν) =
      t ^ N * (eigenvalue q t M 1 μ - eigenvalue q t M 1 ν) := by
    have hμ := eigenvalue_one_add q t M hμN
    have hν := eigenvalue_one_add q t M hνN
    rw [add_comm N M, eigenvalue_one_add q t N hμM] at hμ
    rw [add_comm N M, eigenvalue_one_add q t N hνM] at hν
    linear_combination hν - hμ
  rw [← (ht.pow M).mul_left_iff, h, (ht.pow N).mul_left_iff]

/-- The diagonal entries of `D_N^r` vanish when `r` is larger than the number of variables. -/
@[simp]
theorem eigenvalue_eq_zero_of_lt {R : Type*} [CommSemiring R] (q t : R) {N r : ℕ} (hr : N < r)
    (μ : n.Partition) : eigenvalue q t N r μ = 0 := by
  rw [eigenvalue_def, Multiset.esymm_of_card_lt (by simpa using hr)]

/-- The eigenvalues are compatible with specialization of the parameters. -/
@[simp]
theorem map_eigenvalue {R S G : Type*} [CommSemiring R] [CommSemiring S] [FunLike G R S]
    [RingHomClass G R S] (f : G) (q t : R) (N r : ℕ) (μ : n.Partition) :
    f (eigenvalue q t N r μ) = eigenvalue (f q) (f t) N r μ := by
  simp [eigenvalue_def, ← Multiset.esymm_map, -Fin.univ_val_map]

/-- Whether two diagonal entries of `D_N^r` differ by a unit does not change when `q` and `t` are
specialized by a local homomorphism. So it can be checked in the residue field of a local ring. -/
theorem isUnit_eigenvalue_sub_map_iff {A B G : Type*} [CommRing A] [CommRing B] [FunLike G A B]
    [RingHomClass G A B] (ψ : G) [IsLocalHom ψ] {q t : A} {N r : ℕ} {μ ν : n.Partition} :
    IsUnit (eigenvalue (ψ q) (ψ t) N r μ - eigenvalue (ψ q) (ψ t) N r ν) ↔
      IsUnit (eigenvalue q t N r μ - eigenvalue q t N r ν) := by
  rw [← map_eigenvalue ψ, ← map_eigenvalue ψ, ← map_sub, isUnit_map_iff]

/-- **The eigenvalues of `D_N^1` separate partitions**: if `q` and `t` are algebraically
independent, then `∑ᵢ q^{μᵢ} t^{N-1-i}` determines `μ` among the partitions of `n` with at most `N`
parts. -/
theorem eigenvalue_one_injOn {A R : Type*} [CommRing A] [Nontrivial A] [CommRing R] [Algebra A R]
    {q t : R} {N : ℕ} (hqt : AlgebraicIndependent A ![q, t]) :
    Set.InjOn (eigenvalue q t N 1) {μ : n.Partition | μ.parts.card ≤ N} := by
  intro μ hμ ν hν h
  -- The exponent of the monomial `q^{λᵢ} t^{N-1-i}`.
  set e : n.Partition → Fin N → Fin 2 →₀ ℕ := fun lam i ↦
    Finsupp.single 0 ((ofPartition lam).rowLen i) + Finsupp.single 1 (N - 1 - (i : ℕ))
  have he (lam : n.Partition) : aeval ![q, t] (∑ i, monomial (e lam i) (1 : A)) =
      eigenvalue q t N 1 lam := by
    simp [eigenvalue_one, e, aeval_monomial, Finsupp.prod_add_index', pow_add]
  have hpoly := hqt ((he μ).trans (h.trans (he ν).symm))
  have he1 (lam lam' : n.Partition) (i j : Fin N) (hij : e lam i = e lam' j) :
      i = j ∧ (ofPartition lam).rowLen i = (ofPartition lam').rowLen j := by
    have h : N - 1 - (i : ℕ) = N - 1 - (j : ℕ) := by simpa [e] using DFunLike.congr_fun hij 1
    exact ⟨Fin.ext (by omega), by simpa [e] using DFunLike.congr_fun hij 0⟩
  refine ofPartition_injective (rowLen_injective (funext fun i ↦ ?_))
  by_cases hi : i < N
  · -- Compare the coefficients of `q^{μᵢ} t^{N-1-i}`.
    have hc := congrArg (fun p : MvPolynomial (Fin 2) A ↦ p.coeff (e μ ⟨i, hi⟩)) hpoly
    simp only [coeff_sum, coeff_monomial] at hc
    rw [sum_eq_single (⟨i, hi⟩ : Fin N)
      (fun j _ hj ↦ ite_eq_right fun h ↦ hj (he1 _ _ _ _ h).1.symm)
      fun h ↦ absurd (mem_univ _) h, ite_eq_left rfl] at hc
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero (hc.symm.trans_ne one_ne_zero)
    obtain ⟨rfl, h⟩ := he1 μ ν _ _ (by_contra fun h ↦ hj (ite_eq_right h))
    exact h
  · have hz (lam : n.Partition) (hlam : lam.parts.card ≤ N) : (ofPartition lam).rowLen i = 0 :=
      Nat.eq_zero_of_not_pos fun h ↦ hi ((rowLen_ofPartition_pos_iff.1 h).trans_le hlam)
    rw [hz μ hμ, hz ν hν]

/-- **The eigenvalues of `D_n^1` are pairwise distinct**: if `q` and `t` are algebraically
independent, then `∑_{i < n} q^{μᵢ} t^{n-1-i}` determines the partition `μ` of `n`. -/
theorem eigenvalue_one_injective {A R : Type*} [CommRing A] [Nontrivial A] [CommRing R]
    [Algebra A R] {q t : R} (hqt : AlgebraicIndependent A ![q, t]) :
    Function.Injective (eigenvalue q t n 1 : n.Partition → R) := fun μ ν h ↦
  eigenvalue_one_injOn hqt μ.card_parts_le ν.card_parts_le h

/-- **The eigenvalues of `D_N^1` separate partitions at `t = q`**: if `q` is transcendental, then
`∑ᵢ q^{μᵢ + N - 1 - i}` determines `μ` among the partitions of `n` with at most `N` parts. -/
theorem eigenvalue_one_q_q_injOn {S R : Type*} [CommRing S] [Nontrivial S] [CommRing R]
    [Algebra S R] {q : R} {N : ℕ} (hq : Transcendental S q) :
    Set.InjOn (eigenvalue q q N 1) {μ : n.Partition | μ.parts.card ≤ N} := fun μ hμ ν hν h ↦
  ofPartition_injective <| eq_of_sum_pow_betaNumber_eq hq
    ((colLen_zero_ofPartition μ).trans_le hμ) ((colLen_zero_ofPartition ν).trans_le hν)
    (by simpa only [betaNumber_def, pow_add, eigenvalue_one] using h)

/-- **The eigenvalues of `D_N^1` separate partitions at `t = 1`**: if `q` is transcendental over a
ring of characteristic zero, then `∑ᵢ q^{μᵢ}` determines `μ` among the partitions of `n` with at
most `N` parts. -/
theorem eigenvalue_one_t_one_injOn {S R : Type*} [CommRing S] [CharZero S] [CommRing R]
    [Algebra S R] {q : R} {N : ℕ} (hq : Transcendental S q) :
    Set.InjOn (eigenvalue q 1 N 1) {μ : n.Partition | μ.parts.card ≤ N} := fun μ hμ ν hν h ↦
  ofPartition_injective <| eq_of_sum_pow_rowLen_eq hq
    ((colLen_zero_ofPartition μ).trans_le hμ) ((colLen_zero_ofPartition ν).trans_le hν)
    (by simpa only [one_pow, mul_one, eigenvalue_one] using h)

/-- **Distinct eigenvalues separate comparable partitions by units** over a field: if the
eigenvalues of `D_N^1` are pairwise distinct for the partitions of `n` with at most `N` parts, then
those at `μ` and `ν` differ by a unit when `μ` strictly dominates `ν` and `ν` has at most `N`
parts. -/
theorem isUnit_eigenvalue_one_sub_of_injOn {K : Type*} [Field K] {q t : K} {N : ℕ}
    (hinj : Set.InjOn (eigenvalue q t N 1) {μ : n.Partition | μ.parts.card ≤ N})
    {μ ν : n.Partition} (hν : ν.parts.card ≤ N) (hμν : μ.StrictlyDominates ν) :
    IsUnit (eigenvalue q t N 1 μ - eigenvalue q t N 1 ν) := by
  obtain ⟨hdom, hne⟩ := Nat.Partition.strictlyDominates_iff.1 hμν
  exact isUnit_iff_ne_zero.2 (sub_ne_zero.2 (hinj.ne (hdom.card_parts_le.trans hν) hν hne))

/-- **Pairwise distinct eigenvalues of `D_n^1` separate comparable partitions by units** over a
field. The hypothesis holds when `q` and `t` are algebraically independent over a nontrivial
commutative ring, by `TauCeti.Macdonald.eigenvalue_one_injective`. -/
theorem isUnit_eigenvalue_one_sub_of_strictlyDominates {K : Type*} [Field K] {q t : K}
    (hinj : Function.Injective (eigenvalue q t n 1 : n.Partition → K))
    (lam ν : n.Partition) (h : lam.StrictlyDominates ν) :
    IsUnit (eigenvalue q t n 1 lam - eigenvalue q t n 1 ν) :=
  isUnit_eigenvalue_one_sub_of_injOn hinj.injOn ν.card_parts_le h

end TauCeti.Macdonald
