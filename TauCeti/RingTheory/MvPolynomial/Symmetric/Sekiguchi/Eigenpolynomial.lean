/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.JackLaplaceBeltrami.Triangular
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Sekiguchi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.TriangularEigenvector
import TauCeti.RingTheory.MvPolynomial.Symmetric.Sekiguchi.Commute

/-!
# The Jack polynomials are eigenvectors of Sekiguchi's operators

Let `λ` be a partition of `n`. In `N` variables over a commutative ring, let
`P = c_λ m_λ + ∑_{ν ◁ λ} c_ν m_ν`, with `c_λ` regular, be an eigenvector of Stanley's operator
`D(α)` (`TauCeti.Jack.laplaceBeltrami`). The Jack polynomial `P_λ^(α)`, for which `c_λ = 1`, and its
multiples by regular elements are of this form. The eigenvalue of `D(α)` at `λ` is, up to a
constant, the `α`-content sum of `λ`. Suppose that it differs by regular elements from those at the
partitions with at most `N` parts that `λ` strictly dominates. Then `P` is an eigenvector of all of
Sekiguchi's operators `S(u)` (`TauCeti.Jack.sekiguchi`), with eigenvalue
`∏_{i < N} (u + N - 1 - i + α λᵢ)`.

This adds information about `P`. The eigenvalues of `D(α)` can agree at two partitions that are not
comparable in the dominance order, such as `(4, 1, 1)` and `(3, 3)`. Those of the family `S(u)`
separate all partitions with at most `N` parts, over a domain in which `a + b α ≠ 0` for all natural
numbers `a` and `b` with `b > 0` (`TauCeti.Jack.eq_of_forall_prod_add_mul_rowLen_eq`).

## Main results

* `TauCeti.Jack.sekiguchi_eq_smul_of_laplaceBeltrami_eq_smul_of_isLeftRegular`: under these
  conditions, a dominance-triangular eigenvector of `D(α)` with regular leading coefficient is an
  eigenvector of every `S(u)`.
* `TauCeti.Jack.sekiguchi_eq_smul_of_laplaceBeltrami_eq_smul`: the same over a domain in which
  `a α + b ≠ 0` for all positive integers `a` and `b`, for a nonzero leading coefficient.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, Example 3, pp. 319–320, for the operators and their eigenvalues; §4,
  (4.15)–(4.16), pp. 324–325, for the analogous joint eigenvalue equations of Macdonald's operators,
  from which commutation is deduced there. Here the implication goes the other way.
-/

public section

open MvPolynomial Finset YoungDiagram

namespace TauCeti.Jack

variable {R : Type*} [CommRing R] {n N : ℕ}

/-- **A triangular eigenvector of `D(α)` is an eigenvector of Sekiguchi's operators**, over any
commutative ring. Let `P = c_λ m_λ + ∑_{ν ◁ λ} c_ν m_ν` in `N` variables, with `c_λ` regular,
satisfy `D(α) P = e P`. If the `α`-content sum of `λ` differs by a regular element from that of
every partition with at most `N` parts strictly dominated by `λ`, then
`S(u) P = ∏_{i < N} (u + N - 1 - i + α λᵢ) P` for all `u`, where `λᵢ` is the `i`-th largest part of
`λ`. If `λ` has more than `N` parts, then `P = 0`. -/
theorem sekiguchi_eq_smul_of_laplaceBeltrami_eq_smul_of_isLeftRegular {α : R} {lam : n.Partition}
    (hα : ∀ μ : n.Partition, lam.StrictlyDominates μ → μ.parts.card ≤ N →
      IsLeftRegular ((ofPartition lam).jackContentSum α - (ofPartition μ).jackContentSum α))
    {c : n.Partition → R} (hclam : IsLeftRegular (c lam))
    (hc : ∀ ν, c ν ≠ 0 → lam.Dominates ν) {e : R}
    (he : laplaceBeltrami α (∑ ν, c ν • msymm (Fin N) R ν) = e • ∑ ν, c ν • msymm (Fin N) R ν)
    (u : R) :
    sekiguchi α u (∑ ν, c ν • msymm (Fin N) R ν) =
      (∏ i : Fin N, (u + ((Fin.rev i).val : R) + α * (ofPartition lam).rowLen i)) •
        ∑ ν, c ν • msymm (Fin N) R ν :=
  apply_sum_smul_msymm_eq_smul_of_comm
    (d := fun μ ↦ (ofPartition μ).jackContentSum α + (N - 1) * n)
    (d' := fun μ ↦ ∏ i : Fin N, (u + ((Fin.rev i).val : R) + α * (ofPartition μ).rowLen i))
    (fun μ _ ↦ exists_sum_smul_msymm_eq_laplaceBeltrami_msymm α μ)
    (fun μ _ ↦ exists_sum_smul_msymm_eq_sekiguchi_msymm α u μ)
    (fun μ hμ hμN ↦ by simpa using hα μ hμ (by simpa using hμN)) hclam hc he
    (laplaceBeltrami_commutes_sekiguchi α u
      (mem_symmetricHomogeneousSubmodule.1
        (sum_smul_msymm_mem_symmetricHomogeneousSubmodule c)).1)

/-- **The Jack polynomials are eigenvectors of Sekiguchi's operators.** Over a domain, let
`a α + b ≠ 0` for all positive integers `a` and `b`; for instance `α ≥ 0` in an ordered field, or
`α` is transcendental over `ℚ`. If `P = c_λ m_λ + ∑_{ν ◁ λ} c_ν m_ν` in `N` variables, with
`c_λ ≠ 0`, satisfies `D(α) P = e P`, then `S(u) P = ∏_{i < N} (u + N - 1 - i + α λᵢ) P` for all `u`,
where `λᵢ` is the `i`-th largest part of `λ`. If `λ` has more than `N` parts, then `P = 0`. -/
theorem sekiguchi_eq_smul_of_laplaceBeltrami_eq_smul [IsDomain R] {α : R}
    (hα : ∀ a b : ℕ, 0 < a → 0 < b → (a : R) * α + b ≠ 0) {lam : n.Partition}
    {c : n.Partition → R} (hclam : c lam ≠ 0) (hc : ∀ ν, c ν ≠ 0 → lam.Dominates ν) {e : R}
    (he : laplaceBeltrami α (∑ ν, c ν • msymm (Fin N) R ν) = e • ∑ ν, c ν • msymm (Fin N) R ν)
    (u : R) :
    sekiguchi α u (∑ ν, c ν • msymm (Fin N) R ν) =
      (∏ i : Fin N, (u + ((Fin.rev i).val : R) + α * (ofPartition lam).rowLen i)) •
        ∑ ν, c ν • msymm (Fin N) R ν := by
  refine sekiguchi_eq_smul_of_laplaceBeltrami_eq_smul_of_isLeftRegular (fun μ hμ _ ↦ ?_)
    (IsRegular.of_ne_zero hclam).left hc he u
  obtain ⟨a, b, ha, hb, hab⟩ := hμ.exists_jackContentSum_eq_add R
  rw [hab α, add_sub_cancel_left]
  exact (IsRegular.of_ne_zero (hα a b ha hb)).left

end TauCeti.Jack
