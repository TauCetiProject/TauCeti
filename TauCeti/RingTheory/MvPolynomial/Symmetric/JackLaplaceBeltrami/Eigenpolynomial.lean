/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.JackLaplaceBeltrami.Triangular
import Mathlib.RingTheory.Algebraic.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.TriangularEigenvector

/-!
# The Jack polynomials in finitely many variables

For a partition `λ` of `n`, the Jack polynomial `P_λ^(α)(x₀, …, x_{N-1})` is the eigenfunction of
Stanley's operator `D(α)` (`TauCeti.Jack.laplaceBeltrami`) of the form

`P_λ^(α) = m_λ + ∑_{ν ◁ λ} c_ν m_ν`,

a combination of the monomial symmetric polynomial `m_λ` and of the `m_ν` with `ν` strictly
dominated by `λ`. This file proves that such an eigenfunction exists and is unique, over a
commutative ring, as soon as the parameter `α` is such that `a α + b` is a unit for all positive
integers `a` and `b`: for instance `α ≥ 0` in a partially ordered field, or `α` transcendental over
`ℚ` in a field, as in the field `ℚ(α)` of rational functions. When `λ` has more than `N` parts,
every `m_ν` with `ν ⊴ λ` vanishes in `N` variables, and so does `P_λ^(α)`.

`D(α)` is triangular on the `m_μ`, with diagonal coefficient `α n(λ') - n(λ) + (N - 1) |λ|` at
`m_λ` (`TauCeti.Jack.exists_sum_smul_msymm_eq_laplaceBeltrami_msymm`), whose part depending on
`λ` is the `α`-content sum `YoungDiagram.jackContentSum`. When `λ` strictly dominates `μ` the two
content sums differ by `a α + b` with positive integers `a` and `b`
(`Nat.Partition.StrictlyDominates.exists_jackContentSum_eq_add`). Existence and uniqueness then
follow from the linear algebra of triangular operators
(`TauCeti.existsUnique_eq_sum_smul_msymm_and_apply_eq_smul`).

Only partitions comparable with `λ` in the dominance order are separated this way: the diagonal
coefficients of incomparable partitions can agree, so `D(α)` alone does not give the orthogonality
of the Jack polynomials. That uses Sekiguchi's operators as well
(`TauCeti.Jack.jackHallInner_eq_zero_of_laplaceBeltrami_eq_smul`).

## Main results

* `TauCeti.Jack.eq_of_laplaceBeltrami_eq_smul`: over any commutative ring, the eigenvalue of an
  eigenvector `c_λ m_λ + ∑_{ν ◁ λ} c_ν m_ν` of `D(α)`, with `c_λ` regular and `λ` of
  at most `N` parts, is `α n(λ') - n(λ) + (N - 1) |λ|`.
* `TauCeti.Jack.existsUnique_jack_of_isUnit_jackContentSum_sub`: over any commutative ring,
  existence and uniqueness of the triangular eigenvector when the `α`-content sum of `λ` differs by
  units from those of the partitions it strictly dominates.
* `TauCeti.Jack.existsUnique_jack`: the same when `a α + b` is a unit for all positive integers `a`
  and `b`; `TauCeti.Jack.existsUnique_jack_of_nonneg` and
  `TauCeti.Jack.existsUnique_jack_of_transcendental` for `α ≥ 0` and for `α` transcendental over
  `ℚ`, over a field.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, Example 3, pp. 319–320: the operator `D(α)`, its triangularity on the
  `m_λ`, and the Jack polynomials as its eigenfunctions.
* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77
  (1989), 76–115, §3, Theorem 3.1, p. 84, for the eigenvalue `α n(λ') - n(λ) + (N - 1) |λ|`.
-/

public section

open MvPolynomial YoungDiagram

namespace TauCeti.Jack

variable {n N : ℕ}

section CommRing

variable {R : Type*} [CommRing R]

/-- **The eigenvalue of a Jack polynomial.** Over any commutative ring, if
`P = c_λ m_λ + ∑_{ν ◁ λ} c_ν m_ν` in `N` variables, with `c_λ` regular and `λ` of at most `N`
parts, satisfies `D(α) P = e P`, then `e = α n(λ') - n(λ) + (N - 1) |λ|`, where `α n(λ') - n(λ)` is
the `α`-content sum of `λ`. -/
theorem eq_of_laplaceBeltrami_eq_smul {α : R} {lam : n.Partition}
    (hlam : lam.parts.card ≤ N) {c : n.Partition → R} (hclam : IsLeftRegular (c lam))
    (hc : ∀ ν, c ν ≠ 0 → lam.Dominates ν) {e : R}
    (he : laplaceBeltrami α (∑ ν, c ν • msymm (Fin N) R ν) = e • ∑ ν, c ν • msymm (Fin N) R ν) :
    e = (ofPartition lam).jackContentSum α + (N - 1) * n :=
  eq_of_apply_sum_smul_msymm_eq_smul (d := fun μ ↦ (ofPartition μ).jackContentSum α + (N - 1) * n)
    (by simpa using hlam) (fun μ _ ↦ exists_sum_smul_msymm_eq_laplaceBeltrami_msymm α μ) hclam hc he

/-- **Existence and uniqueness of the Jack polynomials** over a commutative ring, under the
hypothesis that the `α`-content sum of `λ` differs by a unit from that of every partition with at
most `N` parts strictly dominated by `λ`. Then exactly one polynomial `P = m_λ + ∑_{ν ◁ λ} c_ν m_ν`
in `N` variables is an eigenvector of `D(α)`. It is `0` when `λ` has more than `N` parts. -/
theorem existsUnique_jack_of_isUnit_jackContentSum_sub (α : R) {lam : n.Partition}
    (hα : ∀ μ : n.Partition, lam.StrictlyDominates μ → μ.parts.card ≤ N →
      IsUnit ((ofPartition lam).jackContentSum α - (ofPartition μ).jackContentSum α)) :
    ∃! P : MvPolynomial (Fin N) R,
      (∃ c : n.Partition → R, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
        P = ∑ ν, c ν • msymm (Fin N) R ν) ∧ ∃ e : R, laplaceBeltrami α P = e • P :=
  existsUnique_eq_sum_smul_msymm_and_apply_eq_smul
    (d := fun μ ↦ (ofPartition μ).jackContentSum α + (N - 1) * n)
    (fun μ _ ↦ exists_sum_smul_msymm_eq_laplaceBeltrami_msymm α μ)
    fun μ hμ hμN ↦ by simpa using hα μ hμ (by simpa using hμN)

/-- **Existence and uniqueness of the Jack polynomials** `P_λ^(α)(x₀, …, x_{N-1})`: if
`a α + b` is a unit for all positive integers `a` and `b`, then for every partition `λ` exactly one
polynomial `P = m_λ + ∑_{ν ◁ λ} c_ν m_ν` in `N` variables is an eigenvector of Stanley's operator
`D(α)`. It is `0` when `λ` has more than `N` parts. -/
theorem existsUnique_jack (α : R) (lam : n.Partition)
    (hα : ∀ a b : ℕ, 0 < a → 0 < b → IsUnit ((a : R) * α + b)) :
    ∃! P : MvPolynomial (Fin N) R,
      (∃ c : n.Partition → R, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
        P = ∑ ν, c ν • msymm (Fin N) R ν) ∧ ∃ e : R, laplaceBeltrami α P = e • P :=
  existsUnique_jack_of_isUnit_jackContentSum_sub α fun _ hμ _ ↦ hμ.isUnit_jackContentSum_sub hα

end CommRing

section Field

variable {K : Type*} [Field K]

/-- **Existence and uniqueness of the Jack polynomials for `α ≥ 0`** in a partially ordered field
(for instance a linearly ordered one): exactly one polynomial `P = m_λ + ∑_{ν ◁ λ} c_ν m_ν` in `N`
variables is an eigenvector of `D(α)`. It is `0` when `λ` has more than `N` parts. -/
theorem existsUnique_jack_of_nonneg [PartialOrder K] [IsOrderedRing K] {α : K} (hα : 0 ≤ α)
    (lam : n.Partition) :
    ∃! P : MvPolynomial (Fin N) K,
      (∃ c : n.Partition → K, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
        P = ∑ ν, c ν • msymm (Fin N) K ν) ∧ ∃ e : K, laplaceBeltrami α P = e • P :=
  existsUnique_jack_of_isUnit_jackContentSum_sub α fun _ hμ _ ↦
    (sub_ne_zero.2 (hμ.jackContentSum_lt hα).ne').isUnit

/-- **Existence and uniqueness of the Jack polynomials for a transcendental parameter**, as in the
field `ℚ(α)` of rational functions: exactly one polynomial `P = m_λ + ∑_{ν ◁ λ} c_ν m_ν` in `N`
variables is an eigenvector of `D(α)`. It is `0` when `λ` has more than `N` parts. -/
theorem existsUnique_jack_of_transcendental [CharZero K] {α : K} (hα : Transcendental ℚ α)
    (lam : n.Partition) :
    ∃! P : MvPolynomial (Fin N) K,
      (∃ c : n.Partition → K, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
        P = ∑ ν, c ν • msymm (Fin N) K ν) ∧ ∃ e : K, laplaceBeltrami α P = e • P := by
  refine existsUnique_jack α lam fun a b ha _ ↦ isUnit_iff_ne_zero.2 fun h ↦ hα ?_
  have ha' : (a : K) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have : α = algebraMap ℚ K (-b / a) := by
    rw [map_div₀, map_neg, map_natCast, map_natCast, eq_div_iff ha']
    linear_combination h
  rw [this]
  exact isAlgebraic_algebraMap _

end Field

end TauCeti.Jack
