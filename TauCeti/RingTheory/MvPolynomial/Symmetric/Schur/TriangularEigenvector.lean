/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial
import TauCeti.LinearAlgebra.Eigenspace.TriangularEigenvector
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

/-!
# Eigenvectors of operators triangular on the monomial symmetric polynomials

Let `f` be a linear endomorphism of `MvPolynomial σ R` that is triangular in the dominance order
on the monomial symmetric polynomials of degree `n`:

`f m_μ = d_μ m_μ + ∑_{ν ◁ μ} a_{μν} m_ν`,

with diagonal coefficients `d_μ`. Stanley's operator `D(α)` of the Jack polynomials and
Macdonald's difference operators `D_N^r` are of this form, and their eigenfunctions, the Jack and
Macdonald polynomials, are characterized as the eigenvectors of the form
`m_λ + ∑_{ν ◁ λ} c_ν m_ν`. This file proves the linear algebra behind that characterization.

* The eigenvalue of such an eigenvector is the diagonal coefficient `d_λ`, provided `λ` has at most
  as many parts as the alphabet has letters. This holds over any commutative semiring.
* Over a commutative ring, there is at most one such eigenvector if `d_λ - d_μ` is regular for every
  `μ` strictly dominated by `λ` (with at most as many parts as the alphabet has letters), and
  exactly one if these differences are units.

The monomial symmetric polynomials of partitions with more parts than the alphabet has letters
vanish, so the family `m_ν` is not linearly independent and the coefficients `c_ν` are not
unique; the statements are about the polynomial, not its coefficients. The `m_ν` of the partitions
that fit in the alphabet are a basis of the symmetric polynomials of degree `n`
(`TauCeti.msymmBasis`), and the statements follow from those for the unitriangular eigenvectors
`Module.Basis.triangularEigenvector` of an endomorphism that is triangular on a basis.

## Main results

* `TauCeti.eq_of_apply_sum_smul_msymm_eq_smul`: the eigenvalue of an eigenvector
  `m_λ + ∑_{ν ◁ λ} c_ν m_ν` of a triangular operator is the diagonal coefficient at `λ`.
* `TauCeti.sum_smul_msymm_eq_of_apply_eq_smul`: over a commutative ring, uniqueness of such an
  eigenvector when the diagonal coefficient at `λ` differs by regular elements from those strictly
  below it.
* `TauCeti.existsUnique_eq_sum_smul_msymm_and_apply_eq_smul`: over a commutative ring, existence
  and uniqueness of such an eigenvector when the diagonal coefficient at `λ` differs by units from
  those strictly below it.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §4, (4.7) and its proof, pp. 321–322: a triangular self-adjoint operator with
  distinct eigenvalues determines a triangular basis of eigenvectors.
-/

public section

-- For partitions, `μ ≤ ν` is by definition `ν.Dominates μ`
-- (`TauCeti.DominanceOrder.partition_le_iff`), also for the partitions that fit in the alphabet,
-- which are ordered as a subtype; both forms are used below.
namespace TauCeti

open Finset MvPolynomial
open scoped TauCeti.DominanceOrder

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- An operator `f` that is triangular on the `m_μ` with `μ` dominated by `λ` agrees, on their
combinations, with an endomorphism `F` of the symmetric polynomials of degree `n` that is triangular
on the basis `TauCeti.msymmBasis` below `λ`, with the same diagonal coefficients. -/
private theorem exists_end_symmetricHomogeneousSubmodule {f : Module.End R (MvPolynomial σ R)}
    {d : n.Partition → R} {lam : n.Partition}
    (htri : ∀ μ, lam.Dominates μ → ∃ a : n.Partition → R, (∀ ν, a ν ≠ 0 → μ.Dominates ν) ∧
      a μ = d μ ∧ ∑ ν, a ν • msymm σ R ν = f (msymm σ R μ)) :
    ∃ F : Module.End R (symmetricHomogeneousSubmodule σ R n),
      (∀ μ : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ}, lam.Dominates μ.val →
        (∀ ν, ¬ ν ≤ μ → (msymmBasis σ R n).repr (F (msymmBasis σ R n μ)) ν = 0) ∧
          (msymmBasis σ R n).repr (F (msymmBasis σ R n μ)) μ = d μ) ∧
      ∀ p : symmetricHomogeneousSubmodule σ R n,
        (∀ ν, (msymmBasis σ R n).repr p ν ≠ 0 → lam.Dominates ν.val) →
          (F p : MvPolynomial σ R) = f p := by
  choose! a hadom hadiag ha using htri
  refine ⟨(msymmBasis σ R n).constr ℕ fun μ ↦
    ⟨_, sum_smul_msymm_mem_symmetricHomogeneousSubmodule (a μ)⟩, fun μ hμ ↦ ⟨fun ν hν ↦ ?_, ?_⟩,
    fun p hp ↦ ?_⟩
  · rw [Module.Basis.constr_basis, msymmBasis_repr_sum_smul_msymm]
    exact not_imp_comm.1 (hadom μ hμ ν) hν
  · rw [Module.Basis.constr_basis, msymmBasis_repr_sum_smul_msymm, hadiag μ hμ]
  · conv_lhs => rw [← (msymmBasis σ R n).sum_repr p]
    conv_rhs => rw [← (msymmBasis σ R n).sum_repr p]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul,
      Module.Basis.constr_basis, coe_msymmBasis]
    refine sum_congr rfl fun ν _ ↦ ?_
    by_cases h : (msymmBasis σ R n).repr p ν = 0
    · rw [h, zero_smul, zero_smul]
    · rw [ha ν (hp ν h)]

/-- **The eigenvalue of a triangular eigenvector is the diagonal coefficient.** Over any
commutative semiring, let `f` be triangular on the monomial symmetric polynomials `m_μ` with `μ`
dominated by `λ`, with diagonal coefficients `d_μ`, and let `λ` have at most as many parts as the
alphabet has letters. If `P = m_λ + ∑_{ν ◁ λ} c_ν m_ν` satisfies `f P = e P`, then `e = d_λ`. -/
theorem eq_of_apply_sum_smul_msymm_eq_smul {f : Module.End R (MvPolynomial σ R)}
    {d : n.Partition → R} {lam : n.Partition} (hlam : lam.parts.card ≤ Fintype.card σ)
    (htri : ∀ μ, lam.Dominates μ → ∃ a : n.Partition → R, (∀ ν, a ν ≠ 0 → μ.Dominates ν) ∧
      a μ = d μ ∧ ∑ ν, a ν • msymm σ R ν = f (msymm σ R μ))
    {c : n.Partition → R} (hc₁ : c lam = 1) (hc : ∀ ν, c ν ≠ 0 → lam.Dominates ν) {e : R}
    (he : f (∑ ν, c ν • msymm σ R ν) = e • ∑ ν, c ν • msymm σ R ν) :
    e = d lam := by
  obtain ⟨F, hF, hFf⟩ := exists_end_symmetricHomogeneousSubmodule htri
  obtain ⟨h₁, h⟩ := (exists_eq_sum_smul_msymm_iff hlam
    (p := ⟨_, sum_smul_msymm_mem_symmetricHomogeneousSubmodule c⟩)).1 ⟨c, hc₁, hc, rfl⟩
  rw [← (hF ⟨lam, hlam⟩ lam.dominates_refl).2]
  exact (msymmBasis σ R n).eq_repr_apply_self_of_apply_eq_smul F
    (fun μ hμ ↦ (hF μ hμ.le).1 _ hμ.not_ge) h₁ h (Subtype.ext ((hFf _ h).trans he))

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- **Uniqueness of triangular eigenvectors** over a commutative ring: let `f` be triangular on the
monomial symmetric polynomials `m_μ` with `μ` dominated by `λ`, with diagonal coefficients `d_μ`.
If `d_λ - d_μ` is regular for every `μ` strictly dominated by `λ` with at most as many parts as the
alphabet has letters, then any two eigenvectors of `f` of the form `m_λ + ∑_{ν ◁ λ} c_ν m_ν` agree.
When `λ` has more parts than the alphabet has letters, all these polynomials are `0`. -/
theorem sum_smul_msymm_eq_of_apply_eq_smul {f : Module.End R (MvPolynomial σ R)}
    {d : n.Partition → R} {lam : n.Partition}
    (htri : ∀ μ, lam.Dominates μ → ∃ a : n.Partition → R, (∀ ν, a ν ≠ 0 → μ.Dominates ν) ∧
      a μ = d μ ∧ ∑ ν, a ν • msymm σ R ν = f (msymm σ R μ))
    (hreg : ∀ μ, lam.StrictlyDominates μ → μ.parts.card ≤ Fintype.card σ →
      IsLeftRegular (d lam - d μ))
    {c c' : n.Partition → R} (hc₁ : c lam = 1) (hc : ∀ ν, c ν ≠ 0 → lam.Dominates ν)
    (hc₁' : c' lam = 1) (hc' : ∀ ν, c' ν ≠ 0 → lam.Dominates ν) {e e' : R}
    (he : f (∑ ν, c ν • msymm σ R ν) = e • ∑ ν, c ν • msymm σ R ν)
    (he' : f (∑ ν, c' ν • msymm σ R ν) = e' • ∑ ν, c' ν • msymm σ R ν) :
    ∑ ν, c ν • msymm σ R ν = ∑ ν, c' ν • msymm σ R ν := by
  by_cases hlam : lam.parts.card ≤ Fintype.card σ
  swap
  · rw [sum_smul_msymm_eq_zero_of_dominates (not_le.1 hlam) hc,
      sum_smul_msymm_eq_zero_of_dominates (not_le.1 hlam) hc']
  obtain ⟨F, hF, hFf⟩ := exists_end_symmetricHomogeneousSubmodule htri
  -- Both are the unitriangular eigenvector of `F` at `λ`.
  have key {c : n.Partition → R} {e : R} (hc₁ : c lam = 1) (hc : ∀ ν, c ν ≠ 0 → lam.Dominates ν)
      (he : f (∑ ν, c ν • msymm σ R ν) = e • ∑ ν, c ν • msymm σ R ν) :
      ⟨_, sum_smul_msymm_mem_symmetricHomogeneousSubmodule c⟩ =
        (msymmBasis σ R n).triangularEigenvector F ⟨lam, hlam⟩ := by
    obtain ⟨h₁, h⟩ := (exists_eq_sum_smul_msymm_iff hlam
      (p := ⟨_, sum_smul_msymm_mem_symmetricHomogeneousSubmodule c⟩)).1 ⟨c, hc₁, hc, rfl⟩
    refine (msymmBasis σ R n).eq_triangularEigenvector F (fun μ hμ ↦ (hF μ hμ.le).1)
      (fun μ hμ ↦ ?_) h₁ h (Subtype.ext ((hFf _ h).trans he))
    rw [(hF _ lam.dominates_refl).2, (hF μ hμ.le).2]
    exact hreg μ (Nat.Partition.strictlyDominates_iff_lt.2 hμ) μ.property
  exact congrArg Subtype.val ((key hc₁ hc he).trans (key hc₁' hc' he').symm)

/-- **Existence and uniqueness of triangular eigenvectors** over a commutative ring. Let `f` be
triangular on the monomial symmetric polynomials `m_μ` with `μ` dominated by `λ`, with diagonal
coefficients `d_μ`. If `d_λ - d_μ` is a unit for every `μ` strictly dominated by `λ` with at most as
many parts as the alphabet has letters, then exactly one polynomial `P = m_λ + ∑_{ν ◁ λ} c_ν m_ν` is
an eigenvector of `f`. If `λ` has at most as many parts as the alphabet has letters, then its
eigenvalue is `d_λ` (`TauCeti.eq_of_apply_sum_smul_msymm_eq_smul`); otherwise `P = 0`. -/
theorem existsUnique_eq_sum_smul_msymm_and_apply_eq_smul {f : Module.End R (MvPolynomial σ R)}
    {d : n.Partition → R} {lam : n.Partition}
    (htri : ∀ μ, lam.Dominates μ → ∃ a : n.Partition → R, (∀ ν, a ν ≠ 0 → μ.Dominates ν) ∧
      a μ = d μ ∧ ∑ ν, a ν • msymm σ R ν = f (msymm σ R μ))
    (hsep : ∀ μ, lam.StrictlyDominates μ → μ.parts.card ≤ Fintype.card σ →
      IsUnit (d lam - d μ)) :
    ∃! P : MvPolynomial σ R,
      (∃ c : n.Partition → R, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
        P = ∑ ν, c ν • msymm σ R ν) ∧ ∃ e : R, f P = e • P := by
  by_cases hlam : lam.parts.card ≤ Fintype.card σ
  swap
  · simp only [exists_eq_sum_smul_msymm_iff_eq_zero (not_le.1 hlam)]
    exact ⟨0, ⟨rfl, 0, by simp⟩, fun P hP ↦ hP.1⟩
  obtain ⟨F, hF, hFf⟩ := exists_end_symmetricHomogeneousSubmodule htri
  -- The eigenvector is the unitriangular eigenvector of `F` at `λ`.
  set p := (msymmBasis σ R n).triangularEigenvector F ⟨lam, hlam⟩
  have hp (ν) (hν : (msymmBasis σ R n).repr p ν ≠ 0) : lam.Dominates ν.val :=
    by_contra fun h ↦ hν <|
      (msymmBasis σ R n).repr_triangularEigenvector_of_not_le F (t := ⟨lam, hlam⟩) h
  have hp₁ : (msymmBasis σ R n).repr p ⟨lam, hlam⟩ = 1 := by
    refine (msymmBasis σ R n).repr_triangularEigenvector_self F (fun μ hμ ↦ (hF μ hμ).1)
      fun μ hμ ↦ ?_
    rw [(hF _ lam.dominates_refl).2, (hF μ hμ.le).2]
    exact hsep μ (Nat.Partition.strictlyDominates_iff_lt.2 hμ) μ.property
  have hfp : f p = d lam • (p : MvPolynomial σ R) := by
    rw [← hFf p hp, (msymmBasis σ R n).apply_triangularEigenvector F
      fun μ hμ ↦ (hF μ hμ.le).1 _ hμ.not_ge, (hF _ lam.dominates_refl).2, Submodule.coe_smul]
  obtain ⟨c₀, hc₀₁, hc₀, hpc⟩ := (exists_eq_sum_smul_msymm_iff hlam).2 ⟨hp₁, hp⟩
  refine ⟨p, ⟨⟨c₀, hc₀₁, hc₀, hpc⟩, d lam, hfp⟩, ?_⟩
  rintro P ⟨⟨c, hc₁, hc, rfl⟩, e, he⟩
  rw [hpc] at hfp ⊢
  exact sum_smul_msymm_eq_of_apply_eq_smul htri (fun μ hμ hμσ ↦ (hsep μ hμ hμσ).isRegular.left)
    hc₁ hc hc₀₁ hc₀ he hfp

end CommRing

end TauCeti
