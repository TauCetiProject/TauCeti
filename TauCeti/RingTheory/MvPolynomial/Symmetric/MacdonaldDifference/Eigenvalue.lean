/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# The eigenvalues of Macdonald's difference operators

On symmetric polynomials in `N` variables, Macdonald's difference operator `D_N^r` is triangular in
the monomial symmetric polynomials `m_μ`, with diagonal entry
`e_r(q^{μ₀} t^{N-1}, q^{μ₁} t^{N-2}, …, q^{μ_{N-1}})` at `μ`
(`TauCeti.Macdonald.toMatrix_differenceEnd_apply_self`). This is also its eigenvalue on the
Macdonald polynomial `P_μ`. Here we define these elements and prove that those of the first operator
`D_N^1` separate the partitions with at most `N` parts, when `q` and `t` are algebraically
independent.

## Main definitions

* `TauCeti.Macdonald.eigenvalue q t N r μ`: the element
  `e_r(q^{μ₀} t^{N-1}, …, q^{μ_{N-1}})`.

## Main results

* `TauCeti.Macdonald.map_eigenvalue`: compatibility with specialization of `q` and `t`.
* `TauCeti.Macdonald.eigenvalue_one`: the eigenvalue of `D_N^1` is `∑ᵢ q^{μᵢ} t^{N-1-i}`.
* `TauCeti.Macdonald.eigenvalue_one_injOn`: for algebraically independent `q` and `t`, the
  eigenvalues of `D_N^1` separate the partitions with at most `N` parts.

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

end TauCeti.Macdonald
