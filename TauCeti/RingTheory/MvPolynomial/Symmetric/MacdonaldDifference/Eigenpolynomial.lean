/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Commute
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Triangular.Eigenvector

/-!
# Macdonald polynomials in finitely many variables

Let `R` be a commutative domain and `q t : R`. For a partition `λ` of `n`, the Macdonald
polynomial `P_λ(x₀, …, x_{N-1}; q, t)` is the symmetric polynomial

`P_λ = m_λ + ∑_{μ ◁ λ} c_μ m_μ`,

monic in the monomial symmetric polynomial `m_λ` with only strictly dominance-lower terms, that is
an eigenvector of every Macdonald difference operator `D_N^r`. We prove that it exists and is
unique as soon as the joint eigenvalues of the `D_N^r` separate `λ` by units from the partitions
that it strictly dominates
(`TauCeti.Macdonald.existsUnique_macdonald_of_forall_exists_isUnit_sub`), and in particular over a
field when `q` and `t` are algebraically independent over a base ring such as `ℚ`
(`TauCeti.Macdonald.existsUnique_macdonald`). In that case the first operator `D_N^1` alone
determines `P_λ` (`TauCeti.Macdonald.existsUnique_difference_one_eq`). The eigenvalue of `D_N^r` on
`P_λ` is `e_r(q^{λ₀} t^{N-1}, q^{λ₁} t^{N-2}, …, q^{λ_{N-1}})`
(`TauCeti.Macdonald.eq_eigenvalue_of_difference_sum_smul_msymm_eq_mul`). When `λ` has more than `N`
parts, every `m_μ` with `μ ⊴ λ` vanishes in `N` variables, and so does `P_λ`.

## Main results

* `TauCeti.Macdonald.eq_eigenvalue_of_difference_sum_smul_msymm_eq_mul`: the eigenvalue of a monic
  dominance-triangular eigenpolynomial of `D_N^r` is its diagonal coefficient.
* `TauCeti.Macdonald.existsUnique_macdonald_of_forall_exists_isUnit_sub`: existence and uniqueness
  of the Macdonald polynomial `P_λ`, as a joint eigenvector of any set of the `D_N^r` whose joint
  eigenvalues separate `λ` by units from the partitions that it strictly dominates.
* `TauCeti.Macdonald.existsUnique_macdonald`: existence and uniqueness of the Macdonald polynomial
  over a field, for `q` and `t` algebraically independent over a base ring such as `ℚ`.
* `TauCeti.Macdonald.existsUnique_difference_one_eq`: the same for the eigenvectors of `D_N^1`
  alone. `TauCeti.Macdonald.existsUnique_macdonald_of_one_mem` covers every set of the `D_N^r` that
  contains `D_N^1`.

## Proof

In the basis of the monomial symmetric polynomials of degree `n`, the matrices of the operators
`D_N^r` (`TauCeti.Macdonald.differenceEnd`) are triangular for the dominance order
(`TauCeti.Macdonald.toMatrix_differenceEnd_apply_eq_zero`) and commute
(`TauCeti.Macdonald.differenceEnd_commute`). If their diagonal entries separate `λ` by units from
the partitions that it strictly dominates, there is a unique unitriangular joint eigenvector at `λ`
(`TauCeti.triangularEigenvector`), whose coordinates are those of `P_λ`. For algebraically
independent `q` and `t`, the diagonal entries `∑ᵢ q^{λᵢ} t^{N-1-i}` of `D_N^1` already separate all
partitions with at most `N` parts (`TauCeti.Macdonald.eigenvalue_one_injOn`).

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §4, (4.7), p. 322, for the characterization of `P_λ`, and (4.15)–(4.16),
  pp. 324–325, for its eigenvalues as a joint eigenvector of the operators `D_N^r`.
-/

public section

open Finset MvPolynomial YoungDiagram
open scoped Matrix

namespace TauCeti.Macdonald

variable {n N : ℕ}

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A symmetric polynomial `P` of degree `n` is an eigenvector of `D_N^r` for `e` exactly when its
coordinates in the monomial basis are an eigenvector of the matrix of `D_N^r` for `e`. -/
private theorem difference_eq_mul_iff_mulVec_eq_smul {q t e : R} {r : ℕ}
    {P : MvPolynomial (Fin N) R} (hP : P ∈ symmetricHomogeneousSubmodule (Fin N) R n) :
    difference q t r P = algebraMap R (FractionRing (MvPolynomial (Fin N) R)) e *
        algebraMap _ _ P ↔
      LinearMap.toMatrix (msymmBasis (Fin N) R n) (msymmBasis (Fin N) R n)
          (differenceEnd N q t r n) *ᵥ (msymmBasis (Fin N) R n).repr ⟨P, hP⟩ =
        e • (msymmBasis (Fin N) R n).repr ⟨P, hP⟩ := by
  rw [← differenceEnd_apply_eq_smul_iff (p := ⟨P, hP⟩), LinearMap.toMatrix_mulVec_repr,
    ← FunLike.coe_smul, ← map_smul, DFunLike.coe_fn_eq,
    (msymmBasis (Fin N) R n).repr.injective.eq_iff]

/-- **The eigenvalue of a monic dominance-triangular eigenpolynomial.** If `λ` has at most `N`
parts and `P = ∑_ν c_ν m_ν` with `c_λ = 1` and `c_ν = 0` unless `λ` dominates `ν`, and if
`D_N^r P = e P`, then `e = eigenvalue q t N r λ = e_r(q^{λ_i} t^{N - 1 - i} : i < N)`, the diagonal
coefficient of `D_N^r` at `m_λ`. -/
theorem eq_eigenvalue_of_difference_sum_smul_msymm_eq_mul {q t e : R} {r : ℕ} {lam : n.Partition}
    (hlam : lam.parts.card ≤ N) {c : n.Partition → R} (hclam : c lam = 1)
    (hc : ∀ ν, c ν ≠ 0 → lam.Dominates ν)
    (h : difference q t r (∑ ν, c ν • msymm (Fin N) R ν) =
      algebraMap R _ e * algebraMap _ _ (∑ ν, c ν • msymm (Fin N) R ν)) :
    e = eigenvalue q t N r lam := by
  let _ : PartialOrder n.Partition :=
    @OrderDual.instPartialOrder _ TauCeti.DominanceOrder.partitionPartialOrder
  set l : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)} :=
    ⟨lam, by simpa using hlam⟩
  have hmv := congrFun ((difference_eq_mul_iff_mulVec_eq_smul
    (sum_smul_msymm_mem_symmetricHomogeneousSubmodule c)).1 h) l
  -- The coordinate of `D_N^r P` at `m_λ` is the diagonal coefficient times `c_λ = 1`.
  rw [funext (msymmBasis_repr_sum_smul_msymm c), Matrix.mulVec_apply_of_minimal
    (Y := LinearMap.toMatrix (msymmBasis (Fin N) R n) (msymmBasis (Fin N) R n)
      (differenceEnd N q t r n)) (U := {s | lam.Dominates s.val})
    (fun s u hus ↦ toMatrix_differenceEnd_apply_eq_zero q t r n hus)
    (fun s hs ↦ by_contra fun hne ↦ hs (hc _ hne)) (fun u hu hul ↦ le_antisymm hul hu),
    toMatrix_differenceEnd_apply_self, Pi.smul_apply, smul_eq_mul] at hmv
  simpa [hclam, l] using hmv.symm

omit [IsDomain R] in
/-- A combination of the `m_ν` in `N` variables depends only on the coefficients of the partitions
with at most `N` parts, since the other `m_ν` vanish. -/
private theorem sum_smul_msymm_congr {c c' : n.Partition → R}
    (h : ∀ ν, ν.parts.card ≤ Fintype.card (Fin N) → c ν = c' ν) :
    ∑ ν, c ν • msymm (Fin N) R ν = ∑ ν, c' ν • msymm (Fin N) R ν := by
  refine sum_congr rfl fun ν _ ↦ ?_
  by_cases hν : ν.parts.card ≤ Fintype.card (Fin N)
  · rw [h ν hν]
  · rw [msymm_eq_zero_of_card_lt R ν (not_le.1 hν), smul_zero, smul_zero]

omit [IsDomain R] in
/-- With more than `N` parts, the only polynomial `∑_ν c_ν m_ν` with `c_ν = 0` unless `λ`
dominates `ν` is zero: every such `ν` has more than `N` parts too. -/
private theorem sum_smul_msymm_eq_zero {lam : n.Partition} (hlam : ¬ lam.parts.card ≤ N)
    {c : n.Partition → R} (hc : ∀ ν, c ν ≠ 0 → lam.Dominates ν) :
    ∑ ν, c ν • msymm (Fin N) R ν = 0 := by
  rw [sum_smul_msymm_congr (c' := 0) fun ν hν ↦ by_contra fun h ↦
    hlam ((hc ν h).card_parts_le.trans (by simpa using hν))]
  simp

/-- With more than `N` parts, the Macdonald polynomial in `N` variables is zero. -/
private theorem existsUnique_macdonald_of_not_card_parts_le {q t : R} {S : Set ℕ}
    {lam : n.Partition} (hlam : ¬ lam.parts.card ≤ N) :
    ∃! P : MvPolynomial (Fin N) R,
      (∃ c : n.Partition → R, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
        P = ∑ ν, c ν • msymm (Fin N) R ν) ∧
      ∀ r ∈ S, ∃ e : R, difference q t r P = algebraMap R _ e * algebraMap _ _ P := by
  classical
  have hsingle (ν : n.Partition) (hν : (Pi.single lam 1 : n.Partition → R) ν ≠ 0) : ν = lam :=
    by_contra fun h ↦ hν (Pi.single_eq_of_ne h _)
  refine ⟨0, ⟨⟨Pi.single lam 1, Pi.single_eq_same _ _,
    fun ν hν ↦ hsingle ν hν ▸ lam.dominates_refl,
    (sum_smul_msymm_eq_zero hlam fun ν hν ↦ hsingle ν hν ▸ lam.dominates_refl).symm⟩,
      fun r _ ↦ ⟨0, by simp⟩⟩, ?_⟩
  rintro P ⟨⟨c, -, hc, rfl⟩, -⟩
  exact sum_smul_msymm_eq_zero hlam hc

/-- **Existence and uniqueness of the Macdonald polynomials**, when the joint eigenvalues of some of
the difference operators separate `λ` by units from the partitions that it strictly dominates. Let
`S` be a set of natural numbers. Suppose that for every partition `ν` with at most `N` parts that is
strictly dominated by `λ`, some `D_N^r` with `r ∈ S` has eigenvalues `eigenvalue q t N r λ` and
`eigenvalue q t N r ν` whose difference is a unit; over a field, it is enough that they differ. Then
there is a unique symmetric polynomial `P = ∑_ν c_ν m_ν` with `c_λ = 1` and `c_ν = 0` unless `λ`
dominates `ν`, that is an eigenvector of every `D_N^r` with `r ∈ S`. It is zero when `λ` has more
than `N` parts. -/
theorem existsUnique_macdonald_of_forall_exists_isUnit_sub {q t : R} {S : Set ℕ} {lam : n.Partition}
    (hsep : ∀ ν : n.Partition, ν.parts.card ≤ N → lam.StrictlyDominates ν →
      ∃ r ∈ S, IsUnit (eigenvalue q t N r lam - eigenvalue q t N r ν)) :
    ∃! P : MvPolynomial (Fin N) R,
      (∃ c : n.Partition → R, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
        P = ∑ ν, c ν • msymm (Fin N) R ν) ∧
      ∀ r ∈ S, ∃ e : R, difference q t r P = algebraMap R _ e * algebraMap _ _ P := by
  by_cases hlam : lam.parts.card ≤ N
  swap
  · exact existsUnique_macdonald_of_not_card_parts_le hlam
  -- The matrices `X r` of the `D_N^r` in the monomial basis are lower triangular for the dual of
  -- the dominance order, in which `μ ≤ ν` means that `μ` dominates `ν`.
  let _ : PartialOrder n.Partition :=
    @OrderDual.instPartialOrder _ TauCeti.DominanceOrder.partitionPartialOrder
  set X : S → Matrix {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)}
    {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)} R := fun r ↦
      LinearMap.toMatrix (msymmBasis (Fin N) R n) (msymmBasis (Fin N) R n)
        (differenceEnd N q t r n) with hXdef
  have hX : ∀ r s u, ¬ u ≤ s → X r s u = 0 := fun r _ _ ↦
    toMatrix_differenceEnd_apply_eq_zero q t r n
  have hcomm (r s : S) : Commute (X r) (X s) := by
    simp only [hXdef, Commute, SemiconjBy, ← LinearMap.toMatrix_mul,
      (differenceEnd_commute q t r s n).eq]
  set l : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)} := ⟨lam, by simpa using hlam⟩
  have hsep' (u) (hlu : l < u) : ∃ r, IsUnit (X r l l - X r u u) := by
    obtain ⟨r, hrS, hr⟩ := hsep u.val (by simpa using u.property)
      (Nat.Partition.strictlyDominates_iff.2 ⟨hlu.le, Subtype.coe_ne_coe.2 hlu.ne⟩)
    exact ⟨⟨r, hrS⟩, by rwa [← toMatrix_differenceEnd_apply_self q t r n l,
      ← toMatrix_differenceEnd_apply_self q t r n u] at hr⟩
  have hmem := sum_smul_msymm_mem_symmetricHomogeneousSubmodule (σ := Fin N) (R := R) (n := n)
  -- The coordinates of the Macdonald polynomial are those of the triangular eigenvector at `λ`.
  set v := triangularEigenvector X l
  set c : n.Partition → R := fun ν ↦
    if h : ν.parts.card ≤ Fintype.card (Fin N) then v ⟨ν, h⟩ else 0
  have hvc : (fun μ : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)} ↦ c μ.val) = v :=
    funext fun μ ↦ dite_eq_left μ.property
  refine ⟨∑ ν, c ν • msymm (Fin N) R ν,
    ⟨⟨c, ?_, fun ν hν ↦ ?_, rfl⟩, fun r hr ↦ ⟨X ⟨r, hr⟩ l l, ?_⟩⟩, ?_⟩
  · exact (congrFun hvc l).trans (triangularEigenvector_apply_self hX hcomm hsep')
  · by_cases h : ν.parts.card ≤ Fintype.card (Fin N)
    · refine by_contra fun hl ↦ hν ((dite_eq_left h).trans ?_)
      exact triangularEigenvector_apply_of_not_le hX hcomm hsep' (s := ⟨ν, h⟩) hl
    · exact absurd (dite_eq_right h) hν
  · rw [difference_eq_mul_iff_mulVec_eq_smul (hmem c),
      funext (msymmBasis_repr_sum_smul_msymm c), hvc]
    exact mulVec_triangularEigenvector hX hcomm hsep' ⟨r, hr⟩
  -- Uniqueness: the coordinates of another such polynomial are the triangular eigenvector too.
  rintro P ⟨⟨c', hc'l, hc', rfl⟩, h'⟩
  have hw : (fun μ : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)} ↦ c' μ.val) = v := by
    refine eq_triangularEigenvector hX hsep' hc'l (fun s hs ↦ by_contra fun hne ↦ hs (hc' _ hne))
      fun r ↦ ?_
    obtain ⟨e, he⟩ := h' r r.property
    have hev := (difference_eq_mul_iff_mulVec_eq_smul (hmem c')).1 he
    rwa [funext (msymmBasis_repr_sum_smul_msymm c'),
      eq_eigenvalue_of_difference_sum_smul_msymm_eq_mul hlam hc'l hc' he,
      ← toMatrix_differenceEnd_apply_self q t r n l] at hev
  exact sum_smul_msymm_congr fun ν hν ↦ congrFun (hw.trans hvc.symm) ⟨ν, hν⟩

end Domain

section Field

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K] {q t : K}

/-- Over a field `K`, for `q` and `t` algebraically independent over a commutative ring `k`, any set
of Macdonald's difference operators that contains `D_N^1` has the Macdonald polynomials as its joint
eigenvectors: for every partition `λ` of `n` there is a unique symmetric polynomial
`P = ∑_ν c_ν m_ν` in `N` variables with `c_λ = 1` and `c_ν = 0` unless `λ` dominates `ν`, that is an
eigenvector of every `D_N^r` with `r ∈ S`. -/
theorem existsUnique_macdonald_of_one_mem (hqt : AlgebraicIndependent k ![q, t]) {S : Set ℕ}
    (hS : 1 ∈ S) (lam : n.Partition) :
    ∃! P : MvPolynomial (Fin N) K,
      (∃ c : n.Partition → K, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
        P = ∑ ν, c ν • msymm (Fin N) K ν) ∧
      ∀ r ∈ S, ∃ e : K, difference q t r P = algebraMap K _ e * algebraMap _ _ P := by
  have : Nontrivial k := (algebraMap k K).domain_nontrivial
  refine existsUnique_macdonald_of_forall_exists_isUnit_sub fun ν hν hlamν ↦
    ⟨1, hS, isUnit_iff_ne_zero.2 (sub_ne_zero.2 fun h ↦ ?_)⟩
  obtain ⟨hdom, hne⟩ := Nat.Partition.strictlyDominates_iff.1 hlamν
  exact hne (eigenvalue_one_injOn hqt (hdom.card_parts_le.trans hν) hν h)

/-- **Existence and uniqueness of the Macdonald polynomials** over a field `K`, for `q` and `t`
algebraically independent over a commutative ring `k`, such as `ℚ`: for every partition `λ` of `n`
there is a unique symmetric polynomial `P_λ = ∑_ν c_ν m_ν` in `N` variables with `c_λ = 1` and
`c_ν = 0` unless `λ` dominates `ν`, that is an eigenvector of every Macdonald difference operator
`D_N^r`. It is zero when `λ` has more than `N` parts. -/
theorem existsUnique_macdonald (hqt : AlgebraicIndependent k ![q, t]) (lam : n.Partition) :
    ∃! P : MvPolynomial (Fin N) K,
      (∃ c : n.Partition → K, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
        P = ∑ ν, c ν • msymm (Fin N) K ν) ∧
      ∀ r, ∃ e : K, difference q t r P = algebraMap K _ e * algebraMap _ _ P := by
  simpa only [Set.mem_univ, true_imp_iff] using
    existsUnique_macdonald_of_one_mem hqt (Set.mem_univ 1) lam

/-- **The Macdonald polynomials are determined by the first difference operator**: over a field `K`,
for `q` and `t` algebraically independent over a commutative ring `k`, such as `ℚ`, and every
partition `λ` of `n`, there is a unique symmetric polynomial `P = ∑_ν c_ν m_ν` in `N` variables with
`c_λ = 1` and `c_ν = 0` unless `λ` dominates `ν`, that is an eigenvector of `D_N^1`. By
`TauCeti.Macdonald.existsUnique_macdonald`, it is an eigenvector of every `D_N^r`. -/
theorem existsUnique_difference_one_eq (hqt : AlgebraicIndependent k ![q, t])
    (lam : n.Partition) :
    ∃! P : MvPolynomial (Fin N) K,
      (∃ c : n.Partition → K, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
        P = ∑ ν, c ν • msymm (Fin N) K ν) ∧
      ∃ e : K, difference q t 1 P = algebraMap K _ e * algebraMap _ _ P := by
  simpa only [Set.mem_singleton_iff, forall_eq] using
    existsUnique_macdonald_of_one_mem hqt (Set.mem_singleton 1) lam

end Field

end TauCeti.Macdonald
