/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.Jack.LaplaceBeltrami
import TauCeti.LinearAlgebra.Eigenspace.TriangularEigenvector
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import TauCeti.RingTheory.MvPolynomial.Symmetric.JackLaplaceBeltrami.Triangular
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.TriangularEigenvector

/-!
# The Jack symmetric functions `P_λ^(α)`

Let `R` be a commutative ring in which `2` is invertible, and `α ∈ R`. For a partition `λ` of `n`,
the Jack symmetric function `P_λ = P_λ^(α)` is the symmetric function of degree `n`

`P_λ = m_λ + ∑_{μ ◁ λ} c_{λμ} m_μ`,

monic in the monomial symmetric function `m_λ` with only strictly dominance-lower terms, that is an
eigenvector of the stable Laplace–Beltrami operator `□(α)`
(`TauCeti.Jack.stableLaplaceBeltrami`). This operator is triangular on the `m_λ`, with diagonal
coefficient at `m_λ` the `α`-content sum `α n(λ') - n(λ)` (`YoungDiagram.jackContentSum`), so `P_λ`
exists and is unique as soon as the `α`-content sums separate `λ` by units from the partitions that
it strictly dominates. This holds for every `λ` when `a α + b` is a unit for all positive integers
`a` and `b` (`Nat.Partition.StrictlyDominates.isUnit_jackContentSum_sub`), for instance for `α`
transcendental over `ℚ` in a field, or for `α ≥ 0` in an ordered field. In particular the
coefficients `c_{λμ}` lie in every ring containing `α` in which `2` and these elements are units,
and they are compatible with changes of coefficients: those for an indeterminate `α` can be
specialized to every such value of `α`.

The member of `P_λ` in `N` variables is an eigenvector of Stanley's operator `D(α)`
(`TauCeti.Jack.laplaceBeltrami`). Under the separation above it is zero exactly when `λ` has more
than `N` parts, and it is the Jack polynomial of `λ` in `N` variables, the unique monic
dominance-triangular eigenvector of `D(α)`.

Over a `ℚ`-algebra, `□(α)` is self-adjoint for the `α`-scalar product
`TauCeti.SymmetricFunction.jackHallInner`, so `P_λ` and `P_μ` are orthogonal as soon as their
`α`-content sums differ by a non-zero-divisor; under the separation above this holds when `λ`
strictly dominates `μ`. The `α`-content sums of dominance-incomparable partitions can agree, as for
`(4, 1, 1)` and `(3, 3)`, and then this argument says nothing about `P_λ` and `P_μ`.

## Main definitions

* `TauCeti.Jack.stableJackP α λ`: the Jack symmetric function `P_λ^(α)`. For special `α` for which
  no monic dominance-triangular eigenvector of `□(α)` exists it is `0`, and where several exist it
  is an unspecified choice among them.
* `TauCeti.Jack.stableJackPBasis`: the basis of the symmetric functions of degree `n` formed by the
  `P_λ`, when the `α`-content sums separate all comparable partitions.

## Main results

* `TauCeti.Jack.stableMsymmBasis_repr_stableJackP_eq_zero`,
  `TauCeti.Jack.stableLaplaceBeltrami_of_stableJackP`: for arbitrary `α`, `P_λ` is
  dominance-triangular and an eigenvector of `□(α)`.
* `TauCeti.Jack.stableMsymmBasis_repr_stableJackP_self`, `TauCeti.Jack.eq_stableJackP`: under
  separation by units, `P_λ` is monic, and these properties characterize it; for uniqueness,
  separation by regular elements is enough.
* `TauCeti.Jack.laplaceBeltrami_stableSymmetricProj_stableJackP`,
  `TauCeti.Jack.eq_stableSymmetricProj_stableJackP_iff`,
  `TauCeti.Jack.stableSymmetricProj_stableJackP_eq_zero_iff`: the members of `P_λ` in finitely many
  variables are the Jack polynomials, and vanish exactly when `λ` has too many parts.
* `TauCeti.Jack.stableSymmetricMap_stableJackP`: compatibility with changes of coefficients.
* `TauCeti.Jack.stableJackP_ones`: `P_{(1ⁿ)} = e_n`.
* `TauCeti.Jack.jackHallInner_of_stableJackP_of_stableJackP_eq_zero`: orthogonality for the
  `α`-scalar product of the `P_λ` with different `α`-content sums.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, Example 3, pp. 319–320, and §4, Examples 2–3, pp. 326–327, for the Jack
  symmetric functions as eigenfunctions of the Laplace–Beltrami operator; §10, pp. 379–380, for
  their characterization.
* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77 (1989),
  76–115, §3, for the operator `D(α)` and its eigenvalues.

The statements follow those for the Macdonald symmetric functions in
`TauCeti.RepresentationTheory.Symmetric.Stable.Macdonald.Basis`.
-/

public section

open MvPolynomial YoungDiagram TauCeti.SymmetricFunction
open scoped TauCeti.DominanceOrder

-- For partitions, `μ ≤ ν` is by definition `ν.Dominates μ`
-- (`TauCeti.DominanceOrder.partition_le_iff`); both forms are used below.
namespace TauCeti.Jack

variable {n : ℕ} {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- The stable Laplace–Beltrami operator `□(α)` on the symmetric functions of degree `n`. -/
private noncomputable def degreeLaplaceBeltrami (α : R) (n : ℕ) :
    Module.End R (stableSymmetricSubmodule R n) :=
  DirectSum.component R ℕ (fun k ↦ stableSymmetricSubmodule R k) n ∘ₗ stableLaplaceBeltrami α ∘ₗ
    DirectSum.lof R ℕ (fun k ↦ stableSymmetricSubmodule R k) n

private theorem of_degreeLaplaceBeltrami (α : R) (f : stableSymmetricSubmodule R n) :
    DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) n (degreeLaplaceBeltrami α n f) =
      stableLaplaceBeltrami α (DirectSum.of _ n f) := by
  rw [degreeLaplaceBeltrami, LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lof_eq_of,
    ← DirectSum.apply_eq_component, of_stableLaplaceBeltrami_of_apply]

private theorem degreeLaplaceBeltrami_eq_smul_iff {α c : R} {f : stableSymmetricSubmodule R n} :
    degreeLaplaceBeltrami α n f = c • f ↔
      stableLaplaceBeltrami α (DirectSum.of _ n f) = c • DirectSum.of _ n f := by
  rw [← of_degreeLaplaceBeltrami, ← DirectSum.of_smul, (DirectSum.of_injective n).eq_iff]

/-- In `d` variables, `□(α)` acts in degree `n` as `D(α) - (d - 1) n`. -/
private theorem coe_stableSymmetricProj_degreeLaplaceBeltrami (α : R) (d : ℕ)
    (f : stableSymmetricSubmodule R n) :
    (stableSymmetricProj R n d (degreeLaplaceBeltrami α n f) : MvPolynomial (Fin d) R) =
      laplaceBeltrami α (stableSymmetricProj R n d f : MvPolynomial (Fin d) R) -
        (((d : R) - 1) * n) • (stableSymmetricProj R n d f : MvPolynomial (Fin d) R) := by
  rw [← specialization_of, of_degreeLaplaceBeltrami, specialization_stableLaplaceBeltrami_of,
    specialization_of]

private theorem exists_sum_smul_stableMsymmBasis_eq_degreeLaplaceBeltrami (α : R)
    (lam : n.Partition) :
    ∃ c : n.Partition → R, (∀ μ, c μ ≠ 0 → lam.Dominates μ) ∧
      c lam = (ofPartition lam).jackContentSum α ∧
      ∑ μ, c μ • stableMsymmBasis R n μ =
        degreeLaplaceBeltrami α n (stableMsymmBasis R n lam) := by
  have h := exists_sum_smul_of_stableMsymm_eq_stableLaplaceBeltrami_of_stableMsymm α lam
  simpa only [← of_degreeLaplaceBeltrami, ← DirectSum.of_smul, ← map_sum,
    (DirectSum.of_injective n).eq_iff, ← stableMsymmBasis_apply] using h

/-- `□(α)` is triangular on the monomial basis, for the dominance order. -/
private theorem repr_degreeLaplaceBeltrami_eq_zero (α : R) (μ ν : n.Partition) (h : ¬ μ ≤ ν) :
    (stableMsymmBasis R n).repr (degreeLaplaceBeltrami α n (stableMsymmBasis R n ν)) μ = 0 := by
  obtain ⟨c, hc, -, hsum⟩ := exists_sum_smul_stableMsymmBasis_eq_degreeLaplaceBeltrami α ν
  rw [← hsum, Module.Basis.repr_sum_self]
  exact not_imp_comm.1 (hc μ) h

/-- The diagonal coefficients of `□(α)` in the monomial basis are the `α`-content sums. -/
private theorem repr_degreeLaplaceBeltrami_self (α : R) (lam : n.Partition) :
    (stableMsymmBasis R n).repr (degreeLaplaceBeltrami α n (stableMsymmBasis R n lam)) lam =
      (ofPartition lam).jackContentSum α := by
  obtain ⟨c, -, hclam, hsum⟩ := exists_sum_smul_stableMsymmBasis_eq_degreeLaplaceBeltrami α lam
  rw [← hsum, Module.Basis.repr_sum_self, hclam]

/-- **The Jack symmetric function** `P_λ^(α)` of a partition `λ` of `n`: the symmetric function
`m_λ + ∑_{μ ◁ λ} c_{λμ} m_μ` of degree `n` that is an eigenvector of the stable Laplace–Beltrami
operator `□(α)`.

It is characterized by these properties as soon as the `α`-content sums separate `λ` by units from
the partitions that it strictly dominates (`TauCeti.Jack.eq_stableJackP`), for instance when
`a α + b` is a unit for all positive integers `a` and `b`. For special `α` for which no such
eigenvector exists, it is `0`. When such eigenvectors exist but are not unique, it is an unspecified
choice among them (`TauCeti.Jack.stableMsymmBasis_repr_stableJackP_self_of_exists`,
`TauCeti.Jack.stableJackP_eq_zero`). -/
noncomputable def stableJackP (α : R) (lam : n.Partition) : stableSymmetricSubmodule R n :=
  (stableMsymmBasis R n).triangularEigenvector (degreeLaplaceBeltrami α n) lam

/-- **`P_λ` is an eigenvector of the stable Laplace–Beltrami operator**, with eigenvalue the
`α`-content sum `α n(λ') - n(λ)`. This holds for arbitrary `α`, trivially so when `P_λ = 0`. -/
theorem stableLaplaceBeltrami_of_stableJackP (α : R) (lam : n.Partition) :
    stableLaplaceBeltrami α (DirectSum.of _ n (stableJackP α lam)) =
      (ofPartition lam).jackContentSum α • DirectSum.of _ n (stableJackP α lam) := by
  rw [← degreeLaplaceBeltrami_eq_smul_iff, ← repr_degreeLaplaceBeltrami_self α lam]
  exact (stableMsymmBasis R n).apply_triangularEigenvector _
    (repr_degreeLaplaceBeltrami_eq_zero α) lam

/-- **`P_λ` is monic in `m_λ` when some monic triangular eigenvector exists**: that is, when some
symmetric function of degree `n` is monic in `m_λ`, dominance-triangular and an eigenvector of
`□(α)`. By `TauCeti.Jack.stableMsymmBasis_repr_stableJackP_eq_zero` and
`TauCeti.Jack.stableLaplaceBeltrami_of_stableJackP`, `P_λ` then has all these properties, but it
need not be the only such symmetric function. -/
theorem stableMsymmBasis_repr_stableJackP_self_of_exists {α : R} {lam : n.Partition}
    (h : ∃ f : stableSymmetricSubmodule R n, (stableMsymmBasis R n).repr f lam = 1 ∧
      (∀ μ, (stableMsymmBasis R n).repr f μ ≠ 0 → lam.Dominates μ) ∧
      ∃ c : R, stableLaplaceBeltrami α (DirectSum.of _ n f) = c • DirectSum.of _ n f) :
    (stableMsymmBasis R n).repr (stableJackP α lam) lam = 1 := by
  simp_rw [← degreeLaplaceBeltrami_eq_smul_iff] at h
  exact (Module.Basis.triangularEigenvector_spec h).1

/-- **`P_λ` is `0` when no monic triangular eigenvector exists**: if no symmetric function of
degree `n` is monic in `m_λ`, dominance-triangular and an eigenvector of `□(α)`, then `P_λ = 0`. -/
theorem stableJackP_eq_zero {α : R} {lam : n.Partition}
    (h : ¬ ∃ f : stableSymmetricSubmodule R n, (stableMsymmBasis R n).repr f lam = 1 ∧
      (∀ μ, (stableMsymmBasis R n).repr f μ ≠ 0 → lam.Dominates μ) ∧
      ∃ c : R, stableLaplaceBeltrami α (DirectSum.of _ n f) = c • DirectSum.of _ n f) :
    stableJackP α lam = 0 := by
  simp_rw [← degreeLaplaceBeltrami_eq_smul_iff] at h
  exact Module.Basis.triangularEigenvector_eq_zero h

/-- **`P_λ` is dominance-triangular**: its coordinate at `m_μ` vanishes unless `λ` dominates `μ`.
This holds for arbitrary `α`, trivially so when `P_λ = 0`. -/
theorem stableMsymmBasis_repr_stableJackP_eq_zero (α : R) {lam μ : n.Partition}
    (h : ¬ lam.Dominates μ) : (stableMsymmBasis R n).repr (stableJackP α lam) μ = 0 :=
  (stableMsymmBasis R n).repr_triangularEigenvector_of_not_le _ h

/-- **`P_λ` is `0` or monic in `m_λ`**, for arbitrary `α`. -/
theorem stableJackP_eq_zero_or_repr_self_eq_one (α : R) (lam : n.Partition) :
    stableJackP α lam = 0 ∨ (stableMsymmBasis R n).repr (stableJackP α lam) lam = 1 :=
  (stableMsymmBasis R n).triangularEigenvector_eq_zero_or_repr_self_eq_one _ lam

/-- **`P_λ` vanishes in `N` variables when `λ` has more than `N` parts**, for arbitrary `α`. See
`TauCeti.Jack.stableSymmetricProj_stableJackP_eq_zero_iff` for the converse. -/
theorem stableSymmetricProj_stableJackP_eq_zero (α : R) {lam : n.Partition} {N : ℕ}
    (hN : N < lam.parts.card) : stableSymmetricProj R n N (stableJackP α lam) = 0 :=
  stableSymmetricProj_eq_zero_of_dominates
    (fun _ ↦ not_imp_comm.1 (stableMsymmBasis_repr_stableJackP_eq_zero α)) hN

/-- **The members of `P_λ` are eigenvectors of Stanley's operator `D(α)`**: the member of `P_λ` in
`N` variables is an eigenvector of `D(α)` with eigenvalue `α n(λ') - n(λ) + (N - 1) |λ|`. This holds
for arbitrary `α`, trivially so when `P_λ = 0`. -/
theorem laplaceBeltrami_stableSymmetricProj_stableJackP (α : R) (lam : n.Partition) (N : ℕ) :
    laplaceBeltrami α (stableSymmetricProj R n N (stableJackP α lam) : MvPolynomial (Fin N) R) =
      ((ofPartition lam).jackContentSum α + (N - 1) * n) •
        (stableSymmetricProj R n N (stableJackP α lam) : MvPolynomial (Fin N) R) := by
  have h := coe_stableSymmetricProj_degreeLaplaceBeltrami α N (stableJackP α lam)
  rw [degreeLaplaceBeltrami_eq_smul_iff.2 (stableLaplaceBeltrami_of_stableJackP α lam), map_smul,
    Submodule.coe_smul] at h
  rw [add_smul, h, sub_add_cancel]

/-- **Uniqueness of `P_λ`**: when the `α`-content sum of `λ` differs by regular elements from those
of the partitions that it strictly dominates, a symmetric function of degree `n` that is monic in
`m_λ`, dominance-triangular, and an eigenvector of `□(α)` for some eigenvalue, is `P_λ`. -/
theorem eq_stableJackP {α : R} {lam : n.Partition} (hreg : ∀ ν, lam.StrictlyDominates ν →
      IsLeftRegular ((ofPartition lam).jackContentSum α - (ofPartition ν).jackContentSum α))
    {f : stableSymmetricSubmodule R n} {c : R}
    (hf : (stableMsymmBasis R n).repr f lam = 1)
    (hdom : ∀ μ, (stableMsymmBasis R n).repr f μ ≠ 0 → lam.Dominates μ)
    (h : stableLaplaceBeltrami α (DirectSum.of _ n f) = c • DirectSum.of _ n f) :
    f = stableJackP α lam :=
  (stableMsymmBasis R n).eq_triangularEigenvector _ (repr_degreeLaplaceBeltrami_eq_zero α)
    (fun ν hν ↦ by
      rw [repr_degreeLaplaceBeltrami_self α lam, repr_degreeLaplaceBeltrami_self α ν]
      exact hreg ν (Nat.Partition.strictlyDominates_iff.2 ⟨hν.le, hν.ne'⟩))
    hf hdom (degreeLaplaceBeltrami_eq_smul_iff.2 h)

section Separation

variable {α : R} {lam : n.Partition} (hsep : ∀ ν, lam.StrictlyDominates ν →
  IsUnit ((ofPartition lam).jackContentSum α - (ofPartition ν).jackContentSum α))
include hsep

/-- The diagonal coefficients of `□(α)` separate `λ` by units from the partitions that it strictly
dominates when the `α`-content sums do. -/
private theorem isUnit_repr_degreeLaplaceBeltrami_sub (ν : n.Partition) (hν : ν < lam) :
    IsUnit ((stableMsymmBasis R n).repr (degreeLaplaceBeltrami α n (stableMsymmBasis R n lam)) lam -
      (stableMsymmBasis R n).repr (degreeLaplaceBeltrami α n (stableMsymmBasis R n ν)) ν) := by
  rw [repr_degreeLaplaceBeltrami_self α lam, repr_degreeLaplaceBeltrami_self α ν]
  exact hsep ν (Nat.Partition.strictlyDominates_iff.2 ⟨hν.le, hν.ne'⟩)

/-- **`P_λ` is monic in `m_λ`**, when the `α`-content sums separate `λ` by units from the partitions
that it strictly dominates. -/
theorem stableMsymmBasis_repr_stableJackP_self :
    (stableMsymmBasis R n).repr (stableJackP α lam) lam = 1 :=
  (stableMsymmBasis R n).repr_triangularEigenvector_self _
    (repr_degreeLaplaceBeltrami_eq_zero α) (isUnit_repr_degreeLaplaceBeltrami_sub hsep)

/-- **`P_λ` vanishes in `N` variables exactly when `λ` has more than `N` parts**, when the
`α`-content sums separate `λ` by units from the partitions that it strictly dominates. -/
theorem stableSymmetricProj_stableJackP_eq_zero_iff [Nontrivial R] (N : ℕ) :
    stableSymmetricProj R n N (stableJackP α lam) = 0 ↔ N < lam.parts.card :=
  stableSymmetricProj_eq_zero_iff_of_dominates
    (by simp [stableMsymmBasis_repr_stableJackP_self hsep])
    (fun _ ↦ not_imp_comm.1 (stableMsymmBasis_repr_stableJackP_eq_zero α)) N

/-- **Changing the coefficients sends `P_λ^(α)` to `P_λ^(φ α)`**, for a ring homomorphism `φ` that
need not be injective, when the `α`-content sums separate `λ` by units from the partitions that it
strictly dominates. -/
theorem stableSymmetricMap_stableJackP {S : Type*} [CommRing S] [Invertible (2 : S)] (φ : R →+* S) :
    stableSymmetricMap φ n (stableJackP α lam) = stableJackP (φ α) lam := by
  refine eq_stableJackP (fun ν hν ↦ by simpa using ((hsep ν hν).map φ).isRegular.left)
    (by simp [stableMsymmBasis_repr_stableJackP_self hsep]) (fun μ hμ ↦ ?_)
    (c := φ ((ofPartition lam).jackContentSum α)) ?_
  · refine not_imp_comm.1 (stableMsymmBasis_repr_stableJackP_eq_zero α) fun h ↦ hμ ?_
    rw [stableMsymmBasis_repr_stableSymmetricMap, h, map_zero]
  · rw [← SymmetricFunction.map_of, stableLaplaceBeltrami_map, stableLaplaceBeltrami_of_stableJackP,
      ← DirectSum.of_smul, SymmetricFunction.map_of, SymmetricFunction.map_of, map_smulₛₗ,
      DirectSum.of_smul]

/-- **The members of `P_λ` are the Jack polynomials**, when the `α`-content sums separate `λ` by
units from the partitions that it strictly dominates: a polynomial in `N` variables is the member of
`P_λ` in `N` variables exactly when it is of the form `∑_ν c_ν m_ν` with `c_λ = 1` and `c_ν = 0`
unless `λ` dominates `ν`, and is an eigenvector of `D(α)`. -/
theorem eq_stableSymmetricProj_stableJackP_iff {N : ℕ} {P : MvPolynomial (Fin N) R} :
    P = stableSymmetricProj R n N (stableJackP α lam) ↔
      (∃ c : n.Partition → R, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
        P = ∑ ν, c ν • msymm (Fin N) R ν) ∧ ∃ e : R, laplaceBeltrami α P = e • P := by
  have hself := stableMsymmBasis_repr_stableJackP_self hsep
  have hdom (ν : n.Partition) := not_imp_comm.1 (stableMsymmBasis_repr_stableJackP_eq_zero α
    (lam := lam) (μ := ν))
  have hP := coe_stableSymmetricProj_eq_sum_smul_msymm N (stableJackP α lam)
  have hD := laplaceBeltrami_stableSymmetricProj_stableJackP α lam N
  refine ⟨fun h ↦ h ▸ ⟨⟨_, hself, hdom, hP⟩, _, hD⟩, ?_⟩
  rintro ⟨⟨c, hc₁, hc, rfl⟩, e, he⟩
  rw [hP] at hD ⊢
  exact sum_smul_msymm_eq_of_apply_eq_smul
    (d := fun μ ↦ (ofPartition μ).jackContentSum α + (N - 1) * n)
    (fun μ _ ↦ exists_sum_smul_msymm_eq_laplaceBeltrami_msymm α μ)
    (fun μ hμ _ ↦ by simpa using (hsep μ hμ).isRegular.left) hc₁ hc hself hdom he hD

end Separation

/-- **The Jack function of the column `(1ⁿ)` is the elementary symmetric function**:
`P_{(1ⁿ)}^(α) = e_n` for all `α`, since `(1ⁿ)` dominates no other partition. -/
@[simp]
theorem stableJackP_ones (α : R) (n : ℕ) :
    stableJackP α (Nat.Partition.ones n) = stableEsymm R n := by
  rw [stableJackP, (stableMsymmBasis R n).triangularEigenvector_of_isMin _
    (repr_degreeLaplaceBeltrami_eq_zero α) fun _ h ↦ (Nat.Partition.ones_dominates_iff.1 h).ge,
    stableMsymmBasis_apply, stableMsymm_ones]

section Basis

variable {α : R} (hsep : ∀ lam ν : n.Partition, lam.StrictlyDominates ν →
  IsUnit ((ofPartition lam).jackContentSum α - (ofPartition ν).jackContentSum α))

/-- **The Jack basis** of the symmetric functions of degree `n`: the Jack functions `P_λ` for all
partitions `λ` of `n` form a basis when the `α`-content sums separate all comparable partitions by
units. The basis vectors are read off by `TauCeti.Jack.stableJackPBasis_apply`. -/
noncomputable def stableJackPBasis : Module.Basis n.Partition R (stableSymmetricSubmodule R n) :=
  (stableMsymmBasis R n).triangularEigenbasis _
    (repr_degreeLaplaceBeltrami_eq_zero α)
    fun ν lam h ↦ isUnit_repr_degreeLaplaceBeltrami_sub (hsep lam) ν h

/-- **The vectors of the Jack basis are the Jack functions `P_λ`.** -/
@[simp]
theorem stableJackPBasis_apply (lam : n.Partition) :
    stableJackPBasis hsep lam = stableJackP α lam :=
  (stableMsymmBasis R n).triangularEigenbasis_apply ..

end Basis

/-- **Orthogonality of the Jack functions for the `α`-scalar product**: `⟨P_λ, P_μ⟩_α = 0` when the
`α`-content sums of `λ` and `μ` differ by a non-zero-divisor. By
`Nat.Partition.StrictlyDominates.isUnit_jackContentSum_sub` this applies when `λ` strictly dominates
`μ` and `a α + b` is a unit for all positive integers `a` and `b`. -/
theorem jackHallInner_of_stableJackP_of_stableJackP_eq_zero [Algebra ℚ R] {α : R}
    {lam μ : n.Partition} (h : IsLeftRegular
      ((ofPartition lam).jackContentSum α - (ofPartition μ).jackContentSum α)) :
    jackHallInner R α (DirectSum.of _ n (stableJackP α lam))
      (DirectSum.of _ n (stableJackP α μ)) = 0 :=
  LinearMap.IsAdjointPair.apply_eq_zero_of_mem_genEigenspace (isSelfAdjoint_stableLaplaceBeltrami α)
    (isLeftRegular_iff.1 h)
    (Module.End.mem_eigenspace_iff.2 (stableLaplaceBeltrami_of_stableJackP α lam))
    (Module.End.mem_eigenspace_iff.2 (stableLaplaceBeltrami_of_stableJackP α μ))

end TauCeti.Jack
