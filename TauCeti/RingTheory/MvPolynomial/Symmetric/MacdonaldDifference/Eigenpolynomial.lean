/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Triangular
import TauCeti.LinearAlgebra.Eigenspace.LeadingTerm
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.End
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial

/-!
# The eigenpolynomials of Macdonald's first difference operator

Let `K` be a field, let `q t : K` be algebraically independent over a subring, for instance over
`ℚ`, and let `μ` be a partition with at most `N` parts. We prove that there is exactly one symmetric
polynomial in `N` variables of the form
`P_μ = m_μ + ∑_{ν ◁ μ} c_ν m_ν`,
the sum running over partitions strictly dominated by `μ`, that is an eigenvector of Macdonald's
first difference operator `D_N^1` (`TauCeti.Macdonald.existsUnique_difference_one_eq`). This is the
**Macdonald polynomial** `P_μ(x₁, …, x_N; q, t)`.

The operator `D_N^1` is triangular on the monomial symmetric polynomials in dominance order, and its
diagonal entries `∑ᵢ q^{νᵢ} t^{N-1-i}` are distinct for distinct `ν` with at most `N` parts, so it
has exactly one eigenvector with leading term `m_μ`. The argument applies to all `q` and `t` for
which `μ` has a different diagonal entry from the partitions it strictly dominates
(`TauCeti.Macdonald.existsUnique_difference_one_eq_of_eigenvalue_ne`).

If a polynomial of this form is an eigenvector of the operator `D_N^r`, for any `r`, then its
eigenvalue is the elementary symmetric function
`e_r(q^{μ₀} t^{N-1}, q^{μ₁} t^{N-2}, …, q^{μ_{N-1}})`
(`TauCeti.Macdonald.eq_eigenvalue_of_difference_eq`).

## Main definitions

* `TauCeti.Macdonald.eigenvalue q t N r μ`: the element
  `e_r(q^{μ₀} t^{N-1}, …, q^{μ_{N-1}})`.

## Main results

* `TauCeti.Macdonald.eigenvalue_one_injOn`: for algebraically independent `q` and `t`, the
  eigenvalues of `D_N^1` separate the partitions with at most `N` parts.
* `TauCeti.Macdonald.eq_eigenvalue_of_difference_eq`: the eigenvalue of an eigenvector of `D_N^r`
  with leading term `m_μ`.
* `TauCeti.Macdonald.existsUnique_difference_one_eq_of_eigenvalue_ne`: existence and uniqueness of
  the eigenvector of `D_N^1` with leading term `m_μ`, when the eigenvalues separate `μ` from the
  partitions below it.
* `TauCeti.Macdonald.existsUnique_difference_one_eq`: the case of algebraically independent `q`
  and `t`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §4, pp. 321–325: the construction of `P_μ` as the eigenvector of a triangular
  operator with distinct eigenvalues, (4.7), and the eigenvalues of the `D_N^r`, (4.15).
-/

public section

open MvPolynomial Finset YoungDiagram Submodule
open scoped TauCeti.DominanceOrder

namespace TauCeti.Macdonald

variable {n N : ℕ}

/-! ### The eigenvalues -/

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

/-- **The eigenvalues of `D_N^1` separate partitions**: if `q` and `t` are algebraically
independent, then `∑ᵢ q^{μᵢ} t^{N-1-i}` determines `μ` among the partitions of `n` with at most `N`
parts. -/
theorem eigenvalue_one_injOn {A R : Type*} [CommRing A] [Nontrivial A] [CommRing R] [Algebra A R]
    {q t : R} (hqt : AlgebraicIndependent A ![q, t]) :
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

/-! ### The monomial symmetric polynomials as a triangular family -/

section SymMsymm

variable {R : Type*} [CommRing R]

/-- The monomial symmetric polynomial `m_ν` as an element of the algebra of symmetric
polynomials. -/
private noncomputable def symMsymm (N : ℕ) (R : Type*) [CommRing R] (ν : n.Partition) :
    symmetricSubalgebra (Fin N) R :=
  ⟨msymm (Fin N) R ν, (mem_symmetricSubalgebra _).2 (msymm_isSymmetric _ _ _)⟩

private theorem coe_sum_smul_symMsymm (c : n.Partition → R) :
    ((∑ ν, c ν • symMsymm N R ν : symmetricSubalgebra (Fin N) R) : MvPolynomial (Fin N) R) =
      ∑ ν, c ν • msymm (Fin N) R ν := by
  simp [symMsymm]

/-- `m_μ` is not a combination of the `m_ν` with `ν` strictly dominated by `μ`. -/
private theorem symMsymm_notMem_span [Nontrivial R] {μ : n.Partition} (hμ : μ.parts.card ≤ N) :
    symMsymm N R μ ∉ span R (symMsymm N R '' Set.Iio μ) := by
  have hcard : μ.parts.card ≤ Fintype.card (Fin N) := by simpa using hμ
  intro h
  have hle : span R (symMsymm N R '' Set.Iio μ) ≤ LinearMap.ker
      ((lcoeff R (partWeight (Fin N) μ)).comp (symmetricSubalgebra (Fin N) R).val.toLinearMap) := by
    refine span_le.2 ?_
    rintro _ ⟨ν, hν, rfl⟩
    simp [symMsymm, coeff_msymm_partWeight R ν μ hcard, (Set.mem_Iio.1 hν).ne']
  have h0 := hle h
  simp [symMsymm, coeff_msymm_partWeight R μ μ hcard] at h0

variable [IsDomain R]

/-- The operators `D_N^r` are triangular in the family of the `m_ν`, with diagonal the
eigenvalues. -/
private theorem differenceEnd_symMsymm_sub_mem_span (q t : R) (r : ℕ) (ν : n.Partition) :
    differenceEnd q t r (symMsymm N R ν) - eigenvalue q t N r ν • symMsymm N R ν ∈
      span R (symMsymm N R '' Set.Iio ν) := by
  obtain ⟨c, hc, hcν, h⟩ := exists_algebraMap_sum_smul_msymm_eq_difference_msymm (N := N) q t r ν
  have hD : differenceEnd q t r (symMsymm N R ν) = ∑ κ, c κ • symMsymm N R κ :=
    differenceEnd_apply_eq_iff.2 (by rw [coe_sum_smul_symMsymm]; exact h.symm)
  rw [hD, eigenvalue_def, ← hcν]
  exact sum_smul_sub_smul_mem_span_image_Iio _ hc

private theorem differenceEnd_eq_smul_iff {q t : R} {r : ℕ} {p : symmetricSubalgebra (Fin N) R}
    {e : R} : differenceEnd q t r p = e • p ↔ difference q t r (p : MvPolynomial (Fin N) R) =
      algebraMap R _ e * algebraMap (MvPolynomial (Fin N) R)
        (FractionRing (MvPolynomial (Fin N) R)) p := by
  rw [differenceEnd_apply_eq_iff, Subalgebra.coe_smul, smul_eq_C_mul, map_mul, ← algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]

end SymMsymm

/-! ### Existence and uniqueness -/

variable {K : Type*} [Field K]

/-- **The eigenvalues of the Macdonald polynomials**: a combination of the `m_ν` with `ν` dominated
by `μ` in which `m_μ` has coefficient `1` can be an eigenvector of `D_N^r` only for the eigenvalue
`e_r(q^{μ₀} t^{N-1}, …, q^{μ_{N-1}})`, if `μ` has at most `N` parts. -/
theorem eq_eigenvalue_of_difference_eq {q t : K} {r : ℕ} {μ : n.Partition}
    (hμ : μ.parts.card ≤ N) {c : n.Partition → K} (hcμ : c μ = 1)
    (hc : ∀ ν, c ν ≠ 0 → μ.Dominates ν) {e : K}
    (h : difference q t r (∑ ν, c ν • msymm (Fin N) K ν) = algebraMap K _ e *
      algebraMap (MvPolynomial (Fin N) K) (FractionRing (MvPolynomial (Fin N) K))
        (∑ ν, c ν • msymm (Fin N) K ν)) :
    e = eigenvalue q t N r μ := by
  rw [← coe_sum_smul_symMsymm, ← differenceEnd_eq_smul_iff] at h
  exact Module.End.eq_of_apply_eq_smul_of_sub_mem_span_image_Iio
    (fun ν _ ↦ differenceEnd_symMsymm_sub_mem_span q t r ν) (symMsymm_notMem_span hμ)
    (sub_mem_span_image_Iio_iff.2 ⟨c, hcμ, hc, rfl⟩) h

/-- **Existence and uniqueness of the eigenvector of `D_N^1` with leading term `m_μ`**, when its
eigenvalue `∑ᵢ q^{μᵢ} t^{N-1-i}` at `μ` differs from those at the partitions with at most `N` parts
that `μ` strictly dominates. The eigenvalue `e` is given by
`TauCeti.Macdonald.eq_eigenvalue_of_difference_eq`. -/
theorem existsUnique_difference_one_eq_of_eigenvalue_ne {q t : K} {μ : n.Partition}
    (hμ : μ.parts.card ≤ N) (hne : ∀ ν : n.Partition, μ.StrictlyDominates ν → ν.parts.card ≤ N →
      eigenvalue q t N 1 ν ≠ eigenvalue q t N 1 μ) :
    ∃! P : MvPolynomial (Fin N) K,
      (∃ c : n.Partition → K, c μ = 1 ∧ (∀ ν, c ν ≠ 0 → μ.Dominates ν) ∧
        P = ∑ ν, c ν • msymm (Fin N) K ν) ∧
      ∃ e : K, difference q t 1 P = algebraMap K _ e *
        algebraMap (MvPolynomial (Fin N) K) (FractionRing (MvPolynomial (Fin N) K)) P := by
  have hd (ν : n.Partition) (hν : ν < μ) (h0 : symMsymm N K ν ≠ 0) :
      eigenvalue q t N 1 ν ≠ eigenvalue q t N 1 μ := by
    refine hne ν (Nat.Partition.strictlyDominates_iff.2 ⟨hν.le, hν.ne'⟩)
      (not_lt.1 fun h ↦ h0 (Subtype.ext ?_))
    exact msymm_eq_zero_of_card_lt K ν (by simpa using h)
  obtain ⟨p, ⟨hp, hDp⟩, huniq⟩ :=
    Module.End.existsUnique_sub_mem_span_image_Iio_and_apply_eq_smul (Set.toFinite _)
      (fun ν _ ↦ differenceEnd_symMsymm_sub_mem_span (N := N) q t 1 ν) hd
  refine ⟨p, ⟨?_, eigenvalue q t N 1 μ, differenceEnd_eq_smul_iff.1 hDp⟩, ?_⟩
  · obtain ⟨c, hcμ, hc, rfl⟩ := sub_mem_span_image_Iio_iff.1 hp
    exact ⟨c, hcμ, hc, coe_sum_smul_symMsymm c⟩
  · rintro _ ⟨⟨c, hcμ, hc, rfl⟩, e, he⟩
    obtain rfl := eq_eigenvalue_of_difference_eq hμ hcμ hc he
    rw [← coe_sum_smul_symMsymm] at he ⊢
    exact congrArg _ (huniq _ ⟨sub_mem_span_image_Iio_iff.2 ⟨c, hcμ, hc, rfl⟩,
      differenceEnd_eq_smul_iff.2 he⟩)

/-- **Existence and uniqueness of the Macdonald polynomials in `N` variables**, as eigenvectors of
`D_N^1`. Let `q` and `t` be algebraically independent, for instance over `ℚ`, and let `μ` be a
partition with at most `N` parts. There is exactly one combination `P` of the monomial symmetric
polynomials `m_ν` with `ν` dominated by `μ`, with coefficient `1` at `m_μ`, that is an eigenvector
of Macdonald's first difference operator. -/
theorem existsUnique_difference_one_eq {A : Type*} [CommRing A] [Nontrivial A] [Algebra A K]
    {q t : K} (hqt : AlgebraicIndependent A ![q, t]) {μ : n.Partition} (hμ : μ.parts.card ≤ N) :
    ∃! P : MvPolynomial (Fin N) K,
      (∃ c : n.Partition → K, c μ = 1 ∧ (∀ ν, c ν ≠ 0 → μ.Dominates ν) ∧
        P = ∑ ν, c ν • msymm (Fin N) K ν) ∧
      ∃ e : K, difference q t 1 P = algebraMap K _ e *
        algebraMap (MvPolynomial (Fin N) K) (FractionRing (MvPolynomial (Fin N) K)) P :=
  existsUnique_difference_one_eq_of_eigenvalue_ne hμ fun _ hν hνN h ↦
    (Nat.Partition.strictlyDominates_iff.1 hν).2 (eigenvalue_one_injOn hqt hμ hνN h.symm)

end TauCeti.Macdonald
