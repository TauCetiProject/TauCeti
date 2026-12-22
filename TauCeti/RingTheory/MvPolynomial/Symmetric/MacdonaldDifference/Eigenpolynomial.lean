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
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Macdonald polynomials in finitely many variables

Let `K` be a field and `q t : K`. For a partition `λ` of `n`, the Macdonald polynomial
`P_λ(x₀, …, x_{N-1}; q, t)` is the symmetric polynomial

`P_λ = m_λ + ∑_{μ ◁ λ} c_μ m_μ`,

monic in the monomial symmetric polynomial `m_λ` with only strictly dominance-lower terms, that is
an eigenvector of every Macdonald difference operator `D_N^r`. We prove that it exists and is
unique as soon as the joint eigenvalues of the `D_N^r` separate partitions comparable in the
dominance order (`TauCeti.Macdonald.existsUnique_macdonald_of_forall_exists_ne`), and in
particular when `q` and `t` are algebraically independent over `ℚ`
(`TauCeti.Macdonald.existsUnique_macdonald`). Its eigenvalue for `D_N^r` is
`e_r(q^{λ₀} t^{N-1}, q^{λ₁} t^{N-2}, …, q^{λ_{N-1}})`
(`TauCeti.Macdonald.eq_esymm_of_difference_sum_smul_msymm_eq_mul`). When `λ` has more than `N`
parts, every `m_μ` with `μ ⊴ λ` vanishes in `N` variables, and so does `P_λ`.

## Main results

* `TauCeti.Macdonald.eq_esymm_of_difference_sum_smul_msymm_eq_mul`: the eigenvalue of a monic
  dominance-triangular eigenpolynomial of `D_N^r` is its diagonal coefficient.
* `TauCeti.Macdonald.existsUnique_macdonald_of_forall_exists_ne`: existence and uniqueness of the
  Macdonald polynomial when the joint eigenvalues of the `D_N^r` separate comparable partitions.
* `TauCeti.Macdonald.existsUnique_macdonald`: existence and uniqueness of the Macdonald polynomial
  for `q` and `t` algebraically independent over `ℚ`.

## Proof

In the basis of the monomial symmetric polynomials of degree `n`, the matrices of the operators
`D_N^r` (`TauCeti.Macdonald.differenceEnd`) are triangular for the dominance order
(`TauCeti.Macdonald.toMatrix_differenceEnd_apply_eq_zero`) and commute
(`TauCeti.Macdonald.differenceEnd_commute`). If their diagonal entries separate comparable
partitions, each `λ` has a unique unitriangular joint eigenvector
(`TauCeti.triangularEigenvector`), whose coordinates are those of `P_λ`. For indeterminates `q`
and `t`, the diagonal entries `∑ᵢ q^{λᵢ} t^{N-1-i}` of `D_N^1` already separate all partitions
with at most `N` parts (`TauCeti.Macdonald.injOn_sum_C_X_pow_mul_X_pow`).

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

/-- The dominance order on the partitions indexing the monomial basis, oriented so that `μ ≤ ν`
means that `μ` dominates `ν`. The matrices of the operators `D_N^r` in the monomial basis are
lower triangular for it. -/
private abbrev dominatesOrder (M : ℕ) : PartialOrder {ν : n.Partition // ν.parts.card ≤ M} where
  le μ ν := μ.val.Dominates ν.val
  le_refl μ := Nat.Partition.dominates_refl μ.val
  le_trans _ _ _ h h' := h.trans h'
  le_antisymm _ _ h h' := Subtype.ext (h.antisymm h')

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
  have h : algebraMap R (FractionRing (MvPolynomial (Fin N) R)) e * algebraMap _ _ P =
      algebraMap _ _ ((e • ⟨P, hP⟩ : symmetricHomogeneousSubmodule (Fin N) R n) :
        MvPolynomial (Fin N) R) := by
    rw [SetLike.val_smul, smul_eq_C_mul, map_mul, ← algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
  rw [h, eq_comm, ← differenceEnd_apply_eq_iff (p := ⟨P, hP⟩), LinearMap.toMatrix_mulVec_repr,
    ← FunLike.coe_smul, ← map_smul, DFunLike.coe_fn_eq,
    (msymmBasis (Fin N) R n).repr.injective.eq_iff]

/-- **The eigenvalue of a monic dominance-triangular eigenpolynomial.** If `λ` has at most `N`
parts and `P = ∑_ν c_ν m_ν` with `c_λ = 1` and `c_ν = 0` unless `λ` dominates `ν`, and if
`D_N^r P = e P`, then `e = e_r(q^{λ_i} t^{N - 1 - i} : i < N)`, the diagonal coefficient of `D_N^r`
at `m_λ`. -/
theorem eq_esymm_of_difference_sum_smul_msymm_eq_mul {q t e : R} {r : ℕ} {lam : n.Partition}
    (hlam : lam.parts.card ≤ N) {c : n.Partition → R} (hclam : c lam = 1)
    (hc : ∀ ν, c ν ≠ 0 → lam.Dominates ν)
    (h : difference q t r (∑ ν, c ν • msymm (Fin N) R ν) =
      algebraMap R _ e * algebraMap _ _ (∑ ν, c ν • msymm (Fin N) R ν)) :
    e = ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
      q ^ (ofPartition lam).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm r := by
  let _ := dominatesOrder (n := n) (Fintype.card (Fin N))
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

end Domain

variable {K : Type*} [Field K]

/-- With more than `N` parts, the only polynomial `∑_ν c_ν m_ν` with `c_ν = 0` unless `λ`
dominates `ν` is zero: every such `ν` has more than `N` parts too. -/
private theorem sum_smul_msymm_eq_zero {lam : n.Partition} (hlam : ¬ lam.parts.card ≤ N)
    {c : n.Partition → K} (hc : ∀ ν, c ν ≠ 0 → lam.Dominates ν) :
    ∑ ν, c ν • msymm (Fin N) K ν = 0 := by
  refine sum_eq_zero fun ν _ ↦ ?_
  by_cases hν : c ν = 0
  · rw [hν, zero_smul]
  · rw [msymm_eq_zero_of_card_lt (σ := Fin N) K ν
      (by simpa using (not_le.1 hlam).trans_le (hc ν hν).card_parts_le), smul_zero]

/-- With more than `N` parts, the Macdonald polynomial in `N` variables is zero. -/
private theorem existsUnique_macdonald_of_not_card_parts_le {q t : K} {lam : n.Partition}
    (hlam : ¬ lam.parts.card ≤ N) :
    ∃! P : MvPolynomial (Fin N) K,
      (∃ c : n.Partition → K, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
        P = ∑ ν, c ν • msymm (Fin N) K ν) ∧
      ∀ r, ∃ e : K, difference q t r P = algebraMap K _ e * algebraMap _ _ P := by
  classical
  have hsingle (ν : n.Partition) (hν : (Pi.single lam 1 : n.Partition → K) ν ≠ 0) : ν = lam :=
    by_contra fun h ↦ hν (Pi.single_eq_of_ne h _)
  refine ⟨0, ⟨⟨Pi.single lam 1, Pi.single_eq_same _ _,
    fun ν hν ↦ hsingle ν hν ▸ lam.dominates_refl,
    (sum_smul_msymm_eq_zero hlam fun ν hν ↦ hsingle ν hν ▸ lam.dominates_refl).symm⟩,
      fun r ↦ ⟨0, by simp⟩⟩, ?_⟩
  rintro P ⟨⟨c, -, hc, rfl⟩, -⟩
  exact sum_smul_msymm_eq_zero hlam hc

/-- Under the separation hypothesis of
`TauCeti.Macdonald.existsUnique_macdonald_of_forall_exists_ne`, the diagonal entries of the
matrices of the `D_N^r` in the monomial basis separate strictly comparable partitions by units. -/
private theorem exists_isUnit_toMatrix_differenceEnd_sub {q t : K}
    (hsep : ∀ μ ν : n.Partition, μ.parts.card ≤ N → ν.parts.card ≤ N → μ.StrictlyDominates ν →
      ∃ r, ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
          q ^ (ofPartition μ).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm r ≠
        ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
          q ^ (ofPartition ν).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm r)
    {μ ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)}}
    (hμν : μ.val.StrictlyDominates ν.val) :
    ∃ r, IsUnit (LinearMap.toMatrix (msymmBasis (Fin N) K n) (msymmBasis (Fin N) K n)
      (differenceEnd N q t r n) μ μ -
        LinearMap.toMatrix (msymmBasis (Fin N) K n) (msymmBasis (Fin N) K n)
          (differenceEnd N q t r n) ν ν) := by
  obtain ⟨r, hr⟩ := hsep μ.val ν.val (by simpa using μ.property) (by simpa using ν.property) hμν
  refine ⟨r, isUnit_iff_ne_zero.2 (sub_ne_zero.2 ?_)⟩
  rwa [toMatrix_differenceEnd_apply_self, toMatrix_differenceEnd_apply_self]

/-- **Existence and uniqueness of the Macdonald polynomials**, when the joint eigenvalues of the
difference operators separate partitions comparable in the dominance order. Suppose that for any
partitions `μ` strictly dominating `ν`, both with at most `N` parts, some `D_N^r` has different
diagonal coefficients `e_r(q^{μ_i} t^{N - 1 - i})` and `e_r(q^{ν_i} t^{N - 1 - i})`. Then for every
partition `λ` of `n` there is a unique symmetric polynomial `P = ∑_ν c_ν m_ν` with `c_λ = 1` and
`c_ν = 0` unless `λ` dominates `ν`, that is an eigenvector of every `D_N^r`. It is zero when `λ` has
more than `N` parts. -/
theorem existsUnique_macdonald_of_forall_exists_ne {q t : K}
    (hsep : ∀ μ ν : n.Partition, μ.parts.card ≤ N → ν.parts.card ≤ N → μ.StrictlyDominates ν →
      ∃ r, ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
          q ^ (ofPartition μ).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm r ≠
        ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
          q ^ (ofPartition ν).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm r)
    (lam : n.Partition) :
    ∃! P : MvPolynomial (Fin N) K,
      (∃ c : n.Partition → K, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
        P = ∑ ν, c ν • msymm (Fin N) K ν) ∧
      ∀ r, ∃ e : K, difference q t r P = algebraMap K _ e * algebraMap _ _ P := by
  by_cases hlam : lam.parts.card ≤ N
  swap
  · exact existsUnique_macdonald_of_not_card_parts_le hlam
  -- The matrices `X r` of the `D_N^r` in the monomial basis are lower triangular for the order
  -- `dominatesOrder`, in which `μ ≤ ν` means that `μ` dominates `ν`.
  let _ := dominatesOrder (n := n) (Fintype.card (Fin N))
  set X : ℕ → Matrix {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)}
    {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)} K := fun r ↦
      LinearMap.toMatrix (msymmBasis (Fin N) K n) (msymmBasis (Fin N) K n)
        (differenceEnd N q t r n) with hXdef
  have hX : ∀ r s u, ¬ u ≤ s → X r s u = 0 := fun r _ _ ↦
    toMatrix_differenceEnd_apply_eq_zero q t r n
  have hcomm (r s : ℕ) : Commute (X r) (X s) := by
    simp only [hXdef, Commute, SemiconjBy, ← LinearMap.toMatrix_mul,
      (differenceEnd_commute q t r s n).eq]
  have hsep' (s u) (hsu : s < u) : ∃ r, IsUnit (X r s s - X r u u) :=
    exists_isUnit_toMatrix_differenceEnd_sub hsep
      (Nat.Partition.strictlyDominates_iff.2 ⟨hsu.le, Subtype.coe_ne_coe.2 hsu.ne⟩)
  set l : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)} := ⟨lam, by simpa using hlam⟩
  -- The coordinates of the Macdonald polynomial are those of the triangular eigenvector at `λ`.
  set v := triangularEigenvector X l
  set c : n.Partition → K := fun ν ↦
    if h : ν.parts.card ≤ Fintype.card (Fin N) then v ⟨ν, h⟩ else 0
  have hvc : (fun μ : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)} ↦ c μ.val) = v :=
    funext fun μ ↦ dite_eq_left μ.property
  refine ⟨∑ ν, c ν • msymm (Fin N) K ν, ⟨⟨c, ?_, fun ν hν ↦ ?_, rfl⟩, fun r ↦ ⟨X r l l, ?_⟩⟩, ?_⟩
  · exact (congrFun hvc l).trans (triangularEigenvector_apply_self hX hcomm hsep' l)
  · by_cases h : ν.parts.card ≤ Fintype.card (Fin N)
    · refine by_contra fun hl ↦ hν ((dite_eq_left h).trans ?_)
      exact triangularEigenvector_apply_of_not_le hX hcomm hsep' (t := l) (s := ⟨ν, h⟩) hl
    · exact absurd (dite_eq_right h) hν
  · rw [difference_eq_mul_iff_mulVec_eq_smul
      (sum_smul_msymm_mem_symmetricHomogeneousSubmodule c),
      funext (msymmBasis_repr_sum_smul_msymm c), hvc]
    exact mulVec_triangularEigenvector hX hcomm hsep' r l
  -- Uniqueness: the coordinates of another such polynomial are the triangular eigenvector too.
  rintro P ⟨⟨c', hc'l, hc', rfl⟩, h'⟩
  have hw : (fun μ : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)} ↦ c' μ.val) = v := by
    refine eq_triangularEigenvector hX hsep' hc'l (fun s hs ↦ by_contra fun hne ↦ hs (hc' _ hne))
      fun r ↦ ?_
    obtain ⟨e, he⟩ := h' r
    have hev := (difference_eq_mul_iff_mulVec_eq_smul
      (sum_smul_msymm_mem_symmetricHomogeneousSubmodule c')).1 he
    rwa [funext (msymmBasis_repr_sum_smul_msymm c'),
      eq_esymm_of_difference_sum_smul_msymm_eq_mul hlam hc'l hc' he,
      ← toMatrix_differenceEnd_apply_self q t r n l] at hev
  exact congrArg Subtype.val <| (msymmBasis (Fin N) K n).repr.injective
    (a₁ := ⟨_, sum_smul_msymm_mem_symmetricHomogeneousSubmodule c'⟩)
    (a₂ := ⟨_, sum_smul_msymm_mem_symmetricHomogeneousSubmodule c⟩) <| DFunLike.coe_injective <| by
      rw [funext (msymmBasis_repr_sum_smul_msymm c'), funext (msymmBasis_repr_sum_smul_msymm c), hw,
        hvc]

/-- **Existence and uniqueness of the Macdonald polynomials** for `q` and `t` algebraically
independent over `ℚ`: for every partition `λ` of `n` there is a unique symmetric polynomial
`P_λ = ∑_ν c_ν m_ν` in `N` variables with `c_λ = 1` and `c_ν = 0` unless `λ` dominates `ν`, that is
an eigenvector of every Macdonald difference operator `D_N^r`. It is zero when `λ` has more than `N`
parts. -/
theorem existsUnique_macdonald [Algebra ℚ K] {q t : K} (hqt : AlgebraicIndependent ℚ ![q, t])
    (lam : n.Partition) :
    ∃! P : MvPolynomial (Fin N) K,
      (∃ c : n.Partition → K, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
        P = ∑ ν, c ν • msymm (Fin N) K ν) ∧
      ∀ r, ∃ e : K, difference q t r P = algebraMap K _ e * algebraMap _ _ P := by
  refine existsUnique_macdonald_of_forall_exists_ne (fun μ ν hμ hν hμν ↦ ⟨1, fun h ↦ ?_⟩) lam
  -- The diagonal coefficient of `D_N^1` at `μ` is the value at `(q, t)` of a polynomial over `ℚ`.
  let F (ξ : n.Partition) : MvPolynomial (Fin 2) ℚ :=
    ∑ i : Fin N, X 0 ^ (ofPartition ξ).rowLen i * X 1 ^ (N - 1 - (i : ℕ))
  have h' : ∑ i : Fin N, q ^ (ofPartition μ).rowLen i * t ^ (N - 1 - (i : ℕ)) =
      ∑ i : Fin N, q ^ (ofPartition ν).rowLen i * t ^ (N - 1 - (i : ℕ)) := by
    simpa only [Multiset.esymm_one, Finset.sum_map_val] using h
  have hF : F μ = F ν := algebraicIndependent_iff_injective_aeval.1 hqt (by
    simpa only [F, map_sum, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] using h')
  -- Those polynomials separate partitions after substituting the indeterminates of `ℚ[X][X]`.
  have := congrArg (aeval ![(Polynomial.C Polynomial.X : Polynomial (Polynomial ℚ)),
    Polynomial.X]) hF
  simp only [F, map_sum, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at this
  exact (Nat.Partition.strictlyDominates_iff.1 hμν).2 (injOn_sum_C_X_pow_mul_X_pow hμ hν this)

end TauCeti.Macdonald
