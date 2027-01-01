/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial
import TauCeti.LinearAlgebra.Basis.MaxSupport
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
`m_λ + ∑_{ν ◁ λ} c_ν m_ν`. This file proves the linear algebra behind that characterization. Except
for the existence statement, the results are about eigenvectors `c_λ m_λ + ∑_{ν ◁ λ} c_ν m_ν` with
more general leading coefficients `c_λ`, such as the integral form of the Jack polynomials.

* The eigenvalue of an eigenvector `c_λ m_λ + ∑_{ν ◁ λ} c_ν m_ν` with `c_λ` regular is the diagonal
  coefficient `d_λ`, provided `λ` has at most as many parts as the alphabet has letters. This holds
  over any commutative semiring.
* Every linear operator `g` that is also triangular and commutes with `f` at such an eigenvector has
  it as an eigenvector, if `d_λ - d_μ` is regular for every `μ` strictly dominated by `λ` (with at
  most as many parts as the alphabet has letters). This holds over any commutative ring.
* Under the same condition on the `d_μ`, an eigenvector `c_λ m_λ + ∑_{ν ◁ λ} c_ν m_ν` with
  eigenvalue `d_λ` is determined by `c_λ`.
* Over a commutative ring, if these differences are units, then there is exactly one eigenvector
  `m_λ + ∑_{ν ◁ λ} c_ν m_ν`.

The monomial symmetric polynomials of partitions with more parts than the alphabet has letters
vanish, so the family `m_ν` is not linearly independent and the coefficients `c_ν` are not
unique; the statements are about the polynomial, not its coefficients. The `m_ν` of the partitions
that fit in the alphabet are a basis of the symmetric polynomials of degree `n`
(`TauCeti.msymmBasis`), and the statements follow from those for the eigenvectors of an endomorphism
that is triangular on a basis, such as `Module.Basis.triangularEigenvector`.

## Main results

* `TauCeti.eq_of_apply_sum_smul_msymm_eq_smul`: the eigenvalue of an eigenvector
  `c_λ m_λ + ∑_{ν ◁ λ} c_ν m_ν` of a triangular operator, with `c_λ` regular, is the diagonal
  coefficient at `λ`, if `λ` has at most as many parts as the alphabet has letters.
* `TauCeti.apply_sum_smul_msymm_eq_smul_of_comm`: over a commutative ring, such an eigenvector is an
  eigenvector of every triangular operator commuting with the given one at it, when the diagonal
  coefficient of the given operator at `λ` differs by regular elements from those strictly below it.
* `TauCeti.sum_smul_msymm_eq_of_apply_eq_smul`: over a commutative ring, uniqueness of such an
  eigenvector with a given leading coefficient, when the diagonal coefficient at `λ` differs by
  regular elements from those strictly below it.
* `TauCeti.existsUnique_eq_sum_smul_msymm_and_apply_eq_smul`: over a commutative ring, existence
  and uniqueness of the eigenvector with leading coefficient `1`, when the diagonal coefficient at
  `λ` differs by units from those strictly below it.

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

/-- If `c_ν = 0` unless `λ` dominates `ν`, then the same holds for the coordinates of
`∑_ν c_ν m_ν` in the basis `TauCeti.msymmBasis`. -/
private theorem dominates_of_msymmBasis_repr_ne_zero {lam : n.Partition} {c : n.Partition → R}
    (hc : ∀ ν, c ν ≠ 0 → lam.Dominates ν)
    (ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ})
    (hν : (msymmBasis σ R n).repr
      ⟨_, sum_smul_msymm_mem_symmetricHomogeneousSubmodule c⟩ ν ≠ 0) : lam.Dominates ν.val :=
  hc ν (by rwa [msymmBasis_repr_sum_smul_msymm] at hν)

/-- **The eigenvalue of a triangular eigenvector is the diagonal coefficient.** Over any
commutative semiring, let `f` be triangular on the monomial symmetric polynomials `m_μ` with `μ`
dominated by `λ`, with diagonal coefficients `d_μ`, and let `λ` have at most as many parts as the
alphabet has letters. If `P = c_λ m_λ + ∑_{ν ◁ λ} c_ν m_ν`, with `c_λ` regular, satisfies
`f P = e P`, then `e = d_λ`. -/
theorem eq_of_apply_sum_smul_msymm_eq_smul {f : Module.End R (MvPolynomial σ R)}
    {d : n.Partition → R} {lam : n.Partition} (hlam : lam.parts.card ≤ Fintype.card σ)
    (htri : ∀ μ, lam.Dominates μ → ∃ a : n.Partition → R, (∀ ν, a ν ≠ 0 → μ.Dominates ν) ∧
      a μ = d μ ∧ ∑ ν, a ν • msymm σ R ν = f (msymm σ R μ))
    {c : n.Partition → R} (hclam : IsLeftRegular (c lam))
    (hc : ∀ ν, c ν ≠ 0 → lam.Dominates ν) {e : R}
    (he : f (∑ ν, c ν • msymm σ R ν) = e • ∑ ν, c ν • msymm σ R ν) :
    e = d lam := by
  obtain ⟨F, hF, hFf⟩ := exists_end_symmetricHomogeneousSubmodule htri
  have hle := dominates_of_msymmBasis_repr_ne_zero (σ := σ) hc
  rw [← (hF ⟨lam, hlam⟩ lam.dominates_refl).2]
  exact (msymmBasis σ R n).eq_repr_apply_self_of_apply_eq_smul F
    (fun μ hμ ↦ (hF μ hμ.le).1 _ hμ.not_ge) (by rwa [msymmBasis_repr_sum_smul_msymm])
    (Commute.all _ _) hle (Subtype.ext ((hFf _ hle).trans he))

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- **A triangular eigenvector is an eigenvector of every commuting triangular operator.** Let `f`
and `g` be triangular on the monomial symmetric polynomials `m_μ` with `μ` dominated by `λ`, with
diagonal coefficients `d_μ` and `d'_μ`. Suppose that `d_λ - d_μ` is regular for every `μ` strictly
dominated by `λ` with at most as many parts as the alphabet has letters. If
`P = c_λ m_λ + ∑_{ν ◁ λ} c_ν m_ν`, with `c_λ` regular, is an eigenvector of `f`, and
`f (g P) = g (f P)`, then `g P = d'_λ P`. -/
theorem apply_sum_smul_msymm_eq_smul_of_comm {f g : Module.End R (MvPolynomial σ R)}
    {d d' : n.Partition → R} {lam : n.Partition}
    (hf : ∀ μ, lam.Dominates μ → ∃ a : n.Partition → R, (∀ ν, a ν ≠ 0 → μ.Dominates ν) ∧
      a μ = d μ ∧ ∑ ν, a ν • msymm σ R ν = f (msymm σ R μ))
    (hg : ∀ μ, lam.Dominates μ → ∃ a : n.Partition → R, (∀ ν, a ν ≠ 0 → μ.Dominates ν) ∧
      a μ = d' μ ∧ ∑ ν, a ν • msymm σ R ν = g (msymm σ R μ))
    (hreg : ∀ μ, lam.StrictlyDominates μ → μ.parts.card ≤ Fintype.card σ →
      IsLeftRegular (d lam - d μ))
    {c : n.Partition → R} (hclam : IsLeftRegular (c lam))
    (hc : ∀ ν, c ν ≠ 0 → lam.Dominates ν) {e : R}
    (he : f (∑ ν, c ν • msymm σ R ν) = e • ∑ ν, c ν • msymm σ R ν)
    (hcomm : f (g (∑ ν, c ν • msymm σ R ν)) = g (f (∑ ν, c ν • msymm σ R ν))) :
    g (∑ ν, c ν • msymm σ R ν) = d' lam • ∑ ν, c ν • msymm σ R ν := by
  -- If `λ` does not fit in the alphabet, then `P = 0`.
  obtain hlam | hlam := lt_or_ge (Fintype.card σ) lam.parts.card
  · rw [sum_smul_msymm_eq_zero_of_dominates hlam hc, map_zero, smul_zero]
  obtain rfl := eq_of_apply_sum_smul_msymm_eq_smul hlam hf hclam hc he
  obtain ⟨F, hF, hFf⟩ := exists_end_symmetricHomogeneousSubmodule hf
  obtain ⟨G, hG, hGg⟩ := exists_end_symmetricHomogeneousSubmodule hg
  set p : symmetricHomogeneousSubmodule σ R n :=
    ⟨_, sum_smul_msymm_mem_symmetricHomogeneousSubmodule c⟩
  have hp := dominates_of_msymmBasis_repr_ne_zero (σ := σ) hc
  have hFp : F p = d lam • p := Subtype.ext ((hFf p hp).trans he)
  have hGp (ν) (hν : (msymmBasis σ R n).repr (G p) ν ≠ 0) : lam.Dominates ν.val := by
    refine by_contra fun h ↦ hν ?_
    have h' := (msymmBasis σ R n).apply_eq_repr_smul_of_forall_lt (i := ⟨lam, hlam⟩)
      ((msymmBasis σ R n).coord ν ∘ₗ G)
      (fun μ hμ ↦ (hG μ hμ.le).1 ν fun hνμ ↦ h (hνμ.trans hμ.le)) hp
    exact h'.trans (by simp [(hG ⟨lam, hlam⟩ lam.dominates_refl).1 ν h])
  have key := (msymmBasis σ R n).apply_eq_repr_smul_of_comm (t := ⟨lam, hlam⟩) F
    (fun μ hμ ↦ (hF μ hμ.le).1) (fun μ hμ ↦ (hG μ hμ).1)
    (fun μ hμ ↦ by
      rw [(hF μ hμ.le).2]
      exact hreg μ (Nat.Partition.strictlyDominates_iff_lt.2 hμ) μ.property)
    hp hFp (Subtype.ext (by
      rw [hFf _ hGp, hGg p hp, hFp, map_smul, Submodule.coe_smul, hGg p hp, hcomm, he, map_smul]))
  rw [(hG ⟨lam, hlam⟩ lam.dominates_refl).2] at key
  exact (hGg p hp).symm.trans (congrArg Subtype.val key)

/-- **Uniqueness of triangular eigenvectors**, over any commutative ring. Let `f` be triangular on
the monomial symmetric polynomials `m_μ` with `μ` dominated by `λ`, with diagonal coefficients
`d_μ`. Suppose that `d_λ - d_μ` is regular for every `μ` strictly dominated by `λ` with at most as
many parts as the alphabet has letters. Then two eigenvectors `c_λ m_λ + ∑_{ν ◁ λ} c_ν m_ν` of `f`
with eigenvalue `d_λ` and the same leading coefficient `c_λ` agree. When `c_λ` is regular and `λ`
has at most as many parts as the alphabet has letters, `d_λ` is the only possible eigenvalue
(`TauCeti.eq_of_apply_sum_smul_msymm_eq_smul`). -/
theorem sum_smul_msymm_eq_of_apply_eq_smul {f : Module.End R (MvPolynomial σ R)}
    {d : n.Partition → R} {lam : n.Partition}
    (htri : ∀ μ, lam.Dominates μ → ∃ a : n.Partition → R, (∀ ν, a ν ≠ 0 → μ.Dominates ν) ∧
      a μ = d μ ∧ ∑ ν, a ν • msymm σ R ν = f (msymm σ R μ))
    (hreg : ∀ μ, lam.StrictlyDominates μ → μ.parts.card ≤ Fintype.card σ →
      IsLeftRegular (d lam - d μ))
    {c c' : n.Partition → R} (hclam : c lam = c' lam) (hc : ∀ ν, c ν ≠ 0 → lam.Dominates ν)
    (hc' : ∀ ν, c' ν ≠ 0 → lam.Dominates ν)
    (he : f (∑ ν, c ν • msymm σ R ν) = d lam • ∑ ν, c ν • msymm σ R ν)
    (he' : f (∑ ν, c' ν • msymm σ R ν) = d lam • ∑ ν, c' ν • msymm σ R ν) :
    ∑ ν, c ν • msymm σ R ν = ∑ ν, c' ν • msymm σ R ν := by
  obtain hlam | hlam := lt_or_ge (Fintype.card σ) lam.parts.card
  · rw [sum_smul_msymm_eq_zero_of_dominates hlam hc, sum_smul_msymm_eq_zero_of_dominates hlam hc']
  obtain ⟨F, hF, hFf⟩ := exists_end_symmetricHomogeneousSubmodule htri
  have hle := dominates_of_msymmBasis_repr_ne_zero (σ := σ) hc
  have hle' := dominates_of_msymmBasis_repr_ne_zero (σ := σ) hc'
  refine congrArg Subtype.val ((msymmBasis σ R n).eq_of_apply_eq_smul (t := ⟨lam, hlam⟩) F
    (fun μ hμ ↦ (hF μ hμ.le).1) (fun μ hμ ↦ ?_)
    (by simpa only [msymmBasis_repr_sum_smul_msymm] using hclam) hle hle'
    (Subtype.ext ((hFf _ hle).trans he)) (Subtype.ext ((hFf _ hle').trans he')))
  rw [(hF μ hμ.le).2]
  exact hreg μ (Nat.Partition.strictlyDominates_iff_lt.2 hμ) μ.property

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
  obtain rfl := eq_of_apply_sum_smul_msymm_eq_smul hlam htri (hc₁ ▸ isRegular_one.left) hc he
  exact sum_smul_msymm_eq_of_apply_eq_smul htri (fun μ hμ hμσ ↦ (hsep μ hμ hμσ).isRegular.left)
    (hc₁.trans hc₀₁.symm) hc hc₀ he hfp

end CommRing

end TauCeti
