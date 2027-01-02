/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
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
any regular leading coefficient `c_λ`, such as the integral form of the Jack polynomials.

* The eigenvalue of an eigenvector `c_λ m_λ + ∑_{ν ◁ λ} c_ν m_ν` with `c_λ` regular is the diagonal
  coefficient `d_λ`, provided `λ` has at most as many parts as the alphabet has letters. This holds
  over any commutative semiring.
* Every linear operator `g` that is also triangular and commutes with `f` at such an eigenvector has
  it as an eigenvector, if `d_λ - d_μ` is regular for every `μ` strictly dominated by `λ` (with at
  most as many parts as the alphabet has letters). This holds over any commutative ring.
* Under the same condition on the `d_μ`, an eigenvector `c_λ m_λ + ∑_{ν ◁ λ} c_ν m_ν` with
  eigenvalue `d_λ` is determined by `c_λ`.
* Over a field, if `d_μ ≠ d_λ` for every `μ` strictly dominated by `λ` (with at most as many parts
  as the alphabet has letters), then there is exactly one eigenvector `m_λ + ∑_{ν ◁ λ} c_ν m_ν`.

The monomial symmetric polynomials of partitions with more parts than the alphabet has letters
vanish, so the family `m_ν` is not linearly independent and the coefficients `c_ν` are not
unique; the statements are about the polynomial, not its coefficients. The coefficient of a
combination `∑_ν c_ν m_ν` at the sorted monomial of a partition `ν` that fits in the alphabet is
`c_ν` (`TauCeti.coeff_partWeight_sum_smul_msymm`), and the lexicographic order, which refines
dominance (`Nat.Partition.lex_lt_of_strictlyDominates`), picks the term to compare.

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
* `TauCeti.existsUnique_eq_sum_smul_msymm_and_apply_eq_smul`: over a field, existence and
  uniqueness of the eigenvector with leading coefficient `1`, when the diagonal coefficient at `λ`
  differs from those strictly below it.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §4, (4.7) and its proof, pp. 321–322: a triangular self-adjoint operator with
  distinct eigenvalues determines a triangular basis of eigenvectors.
-/

public section

namespace TauCeti

open Finset MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Comparing the coefficients at the sorted monomial of a partition `ν` that fits in the alphabet
in `f (∑_μ c_μ m_μ) = e ∑_μ c_μ m_μ` gives `∑_μ c_μ a_{μν} = e c_ν`, given expansions
`f m_μ = ∑_ξ a_{μξ} m_ξ` for the `μ` with `c_μ ≠ 0`. -/
private theorem sum_mul_eq_mul_of_apply_sum_smul_msymm_eq_smul
    {f : Module.End R (MvPolynomial σ R)} {c : n.Partition → R}
    {a : n.Partition → n.Partition → R}
    (ha : ∀ μ, c μ ≠ 0 → ∑ ξ, a μ ξ • msymm σ R ξ = f (msymm σ R μ)) {e : R}
    (he : f (∑ μ, c μ • msymm σ R μ) = e • ∑ μ, c μ • msymm σ R μ)
    {ν : n.Partition} (hν : ν.parts.card ≤ Fintype.card σ) :
    ∑ μ, c μ * a μ ν = e * c ν := by
  have h := congrArg (fun p ↦ p.coeff (partWeight σ ν)) he
  rwa [f.map_sum_smul_eq_sum_sum_mul_smul fun μ _ hμ ↦ (ha μ hμ).symm,
    coeff_partWeight_sum_smul_msymm _ hν, AddMonoidAlgebra.coeff_smul_apply,
    coeff_partWeight_sum_smul_msymm c hν, smul_eq_mul] at h

/-- The coefficient at `λ` of the image of `∑_μ c_μ m_μ`, supported on partitions dominated by `λ`,
under an operator with triangular coefficients `a_{μν}` is `c_λ a_{λλ}`: any other term
`c_μ a_{μλ}` vanishes, since otherwise `μ` and `λ` dominate each other. -/
private theorem sum_mul_apply_self_eq {lam : n.Partition} {c : n.Partition → R}
    {a : n.Partition → n.Partition → R} (hc : ∀ μ, c μ ≠ 0 → lam.Dominates μ)
    (ha : ∀ μ, lam.Dominates μ → ∀ ν, a μ ν ≠ 0 → μ.Dominates ν) :
    ∑ μ, c μ * a μ lam = c lam * a lam lam := by
  refine sum_eq_single_of_mem lam (mem_univ lam) fun μ _ hμ ↦ by_contra fun h ↦ hμ ?_
  have hlamμ := hc μ (left_ne_zero_of_mul h)
  exact (ha μ hlamμ lam (right_ne_zero_of_mul h)).antisymm hlamμ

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
  choose! a hadom hadiag ha using htri
  have h := sum_mul_eq_mul_of_apply_sum_smul_msymm_eq_smul (fun μ hμ ↦ ha μ (hc μ hμ)) he hlam
  rw [sum_mul_apply_self_eq hc hadom, hadiag lam lam.dominates_refl, mul_comm e] at h
  exact (hclam h).symm

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

open scoped TauCeti.PartitionLex in
/-- An eigenvector `∑_ν b_ν m_ν` with eigenvalue `d_λ` of an operator triangular below `λ` vanishes
when `b` is supported strictly below `λ` and `d_λ - d_ν` is regular for the `ν` strictly below `λ`:
the coefficient `b_ν` of its lexicographically largest surviving term would satisfy
`(d_λ - d_ν) b_ν = 0`. -/
private theorem sum_smul_msymm_eq_zero_of_apply_eq_smul {f : Module.End R (MvPolynomial σ R)}
    {d : n.Partition → R} {lam : n.Partition}
    (htri : ∀ μ, lam.Dominates μ → ∃ a : n.Partition → R, (∀ ν, a ν ≠ 0 → μ.Dominates ν) ∧
      a μ = d μ ∧ ∑ ν, a ν • msymm σ R ν = f (msymm σ R μ))
    (hreg : ∀ μ, lam.StrictlyDominates μ → μ.parts.card ≤ Fintype.card σ →
      IsLeftRegular (d lam - d μ))
    {b : n.Partition → R} (hb : ∀ ν, b ν ≠ 0 → lam.StrictlyDominates ν)
    (h : f (∑ ν, b ν • msymm σ R ν) = d lam • ∑ ν, b ν • msymm σ R ν) :
    ∑ ν, b ν • msymm σ R ν = 0 := by
  classical
  choose! a hadom hadiag ha using htri
  have hlb {μ : n.Partition} (hμ : b μ ≠ 0) : lam.Dominates μ :=
    (Nat.Partition.strictlyDominates_iff.1 (hb μ hμ)).1
  -- The terms that survive in `σ`: nonzero coefficient and at most `|σ|` parts.
  set T := univ.filter fun ν : n.Partition ↦ b ν ≠ 0 ∧ ν.parts.card ≤ Fintype.card σ
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · rw [sum_smul_msymm_congr (c' := 0) fun ν hν ↦ by_contra fun hbν ↦
      eq_empty_iff_forall_notMem.1 hTe ν (mem_filter.2 ⟨mem_univ ν, hbν, hν⟩)]
    simp
  exfalso
  set ν := T.max' hTne
  obtain ⟨hbν, hν⟩ := (mem_filter.1 (T.max'_mem hTne)).2
  have hc := sum_mul_eq_mul_of_apply_sum_smul_msymm_eq_smul (fun μ hμ ↦ ha μ (hlb hμ)) h hν
  rw [sum_eq_single ν, hadiag ν (hlb hbν), mul_comm] at hc
  · exact hbν ((hreg ν (hb ν hbν) hν).mul_left_eq_zero_iff.1 (by linear_combination -hc))
  · -- Any other term `b_μ a_{μν}` with `a_{μν} ≠ 0` would come from a `μ` dominating `ν`, hence
    -- lexicographically larger, and surviving in `σ`, since it has at most as many parts as `ν`.
    -- This contradicts the maximality of `ν`.
    intro μ _ hμν
    by_cases hbμ : b μ = 0
    · rw [hbμ, zero_mul]
    by_cases haμ : a μ ν = 0
    · rw [haμ, mul_zero]
    exfalso
    have hdom := hadom μ (hlb hbμ) ν haμ
    exact not_le.2 (Nat.Partition.lex_lt_of_strictlyDominates
      (Nat.Partition.strictlyDominates_iff.2 ⟨hdom, hμν⟩))
      (T.le_max' μ (mem_filter.2 ⟨mem_univ μ, hbμ, hdom.card_parts_le.trans hν⟩))
  · exact fun h ↦ absurd (mem_univ ν) h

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
  choose! a hadom hadiag ha using hg
  -- The coefficients of `g P - d'_λ P`, which are supported strictly below `λ`.
  have hsub : ∑ ν, (∑ μ, c μ * a μ ν - d' lam * c ν) • msymm σ R ν =
      g (∑ ν, c ν • msymm σ R ν) - d' lam • ∑ ν, c ν • msymm σ R ν := by
    rw [g.map_sum_smul_eq_sum_sum_mul_smul fun μ _ hμ ↦ (ha μ (hc μ hμ)).symm]
    simp only [RingHom.id_apply, sub_smul, sum_sub_distrib, mul_smul (d' lam), ← smul_sum]
  rw [← sub_eq_zero, ← hsub]
  refine sum_smul_msymm_eq_zero_of_apply_eq_smul hf hreg (fun ν hν ↦ ?_) ?_
  · refine Nat.Partition.strictlyDominates_iff.2 ⟨by_contra fun hdom ↦ hν ?_, ?_⟩
    · rw [not_imp_comm.1 (hc ν) hdom, mul_zero, sub_zero]
      refine sum_eq_zero fun μ _ ↦ by_contra fun h ↦ hdom ?_
      have hμ := hc μ (left_ne_zero_of_mul h)
      exact hμ.trans (hadom μ hμ ν (right_ne_zero_of_mul h))
    · rintro rfl
      exact hν (by
        rw [sum_mul_apply_self_eq hc hadom, hadiag lam lam.dominates_refl, mul_comm, sub_self])
  · rw [hsub, map_sub, hcomm, he, map_smul, map_smul, he, smul_sub, smul_comm]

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
  have hsub : ∑ ν, (c - c') ν • msymm σ R ν =
      ∑ ν, c ν • msymm σ R ν - ∑ ν, c' ν • msymm σ R ν := by
    simp only [Pi.sub_apply, sub_smul, sum_sub_distrib]
  -- The difference is an eigenvector with eigenvalue `d_λ` supported strictly below `λ`.
  rw [← sub_eq_zero, ← hsub]
  refine sum_smul_msymm_eq_zero_of_apply_eq_smul htri hreg (fun ν hν ↦ ?_)
    (by rw [hsub, map_sub, he, he', smul_sub])
  have hνl : ν ≠ lam := fun h ↦ hν (by rw [h, Pi.sub_apply, hclam, sub_self])
  have hdom : lam.Dominates ν := by
    by_cases hcν : c ν = 0
    · exact hc' ν fun h ↦ hν (by rw [Pi.sub_apply, hcν, h, sub_self])
    · exact hc ν hcν
  exact Nat.Partition.strictlyDominates_iff.2 ⟨hdom, Ne.symm hνl⟩

end CommRing

section Field

variable {K : Type*} [Field K]

/-- For `μ` dominated by `λ`, `f m_μ - d_μ m_μ` lies in the span of the `m_ν` with `ν` strictly
dominated by `λ`. -/
private theorem apply_msymm_sub_smul_mem_span {f : Module.End K (MvPolynomial σ K)}
    {d : n.Partition → K} {lam : n.Partition}
    (htri : ∀ μ, lam.Dominates μ → ∃ a : n.Partition → K, (∀ ν, a ν ≠ 0 → μ.Dominates ν) ∧
      a μ = d μ ∧ ∑ ν, a ν • msymm σ K ν = f (msymm σ K μ))
    {μ : n.Partition} (hμ : lam.Dominates μ) :
    f (msymm σ K μ) - d μ • msymm σ K μ ∈
      Submodule.span K (msymm σ K '' {ν | lam.StrictlyDominates ν}) := by
  obtain ⟨a, hadom, hadiag, ha⟩ := htri μ hμ
  refine Fintype.mem_span_image_iff_exists_fun_support.2
    ⟨Function.update a μ 0, fun ν hν ↦ ?_, ?_⟩
  · have hνμ : ν ≠ μ := fun h ↦ hν (by rw [h, Function.update_self])
    rw [Function.update_of_ne hνμ] at hν
    have hμν := hadom ν hν
    exact Nat.Partition.strictlyDominates_iff.2 ⟨hμ.trans hμν, fun h ↦
      hνμ (hμν.antisymm (h ▸ hμ)).symm⟩
  · rw [← ha, ← hadiag, ← Finset.sum_erase_add _ _ (mem_univ μ),
      ← Finset.sum_erase_add _ _ (mem_univ μ), Function.update_self, zero_smul, add_zero,
      add_sub_cancel_right]
    exact sum_congr rfl fun ν hν ↦ by rw [Function.update_of_ne (ne_of_mem_erase hν)]

/-- Existence of an eigenvector `m_λ + ∑_{ν ◁ λ} c_ν m_ν` with eigenvalue `d_λ`. On the span `W`
of the `m_ν` with `ν ◁ λ`, which `f` preserves, `f - d_λ` is injective, hence surjective; so
`(f - d_λ) m_λ`, which lies in `W`, is `(f - d_λ) w` for some `w ∈ W`, and `m_λ - w` is the
eigenvector. -/
private theorem exists_sum_smul_msymm_apply_eq_smul {f : Module.End K (MvPolynomial σ K)}
    {d : n.Partition → K} {lam : n.Partition}
    (htri : ∀ μ, lam.Dominates μ → ∃ a : n.Partition → K, (∀ ν, a ν ≠ 0 → μ.Dominates ν) ∧
      a μ = d μ ∧ ∑ ν, a ν • msymm σ K ν = f (msymm σ K μ))
    (hreg : ∀ μ, lam.StrictlyDominates μ → μ.parts.card ≤ Fintype.card σ →
      IsLeftRegular (d lam - d μ)) :
    ∃ c : n.Partition → K, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
      f (∑ ν, c ν • msymm σ K ν) = d lam • ∑ ν, c ν • msymm σ K ν := by
  classical
  set W := Submodule.span K (msymm σ K '' {ν | lam.StrictlyDominates ν})
  set T : Module.End K (MvPolynomial σ K) := f - d lam • LinearMap.id
  have hT (p : MvPolynomial σ K) : T p = f p - d lam • p := by simp [T]
  have hfW {μ : n.Partition} (hμ : lam.Dominates μ) : f (msymm σ K μ) - d μ • msymm σ K μ ∈ W :=
    apply_msymm_sub_smul_mem_span htri hμ
  have hmaps : Set.MapsTo T W W := by
    intro p hp
    refine Submodule.span_induction (p := fun p _ ↦ T p ∈ W) ?_ (by simp) (fun x y _ _ hx hy ↦ by
      simpa using add_mem hx hy) (fun r x _ hx ↦ by simpa using Submodule.smul_mem _ r hx) hp
    rintro _ ⟨μ, hμ, rfl⟩
    have := add_mem (hfW (Nat.Partition.strictlyDominates_iff.1 hμ).1)
      (Submodule.smul_mem _ (d μ - d lam) (Submodule.subset_span ⟨μ, hμ, rfl⟩))
    rwa [sub_smul, ← add_sub_assoc, sub_add_cancel, ← hT] at this
  -- `T` is injective on `W`, hence surjective, since `W` is finite-dimensional.
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.toFinite _)
  have hinj : Function.Injective (T.restrict hmaps) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp ↦ Subtype.ext ?_
    obtain ⟨b, hb, hbp⟩ := Fintype.mem_span_image_iff_exists_fun_support.1 p.property
    have hp' : T p = 0 := congrArg Subtype.val hp
    rw [Submodule.coe_zero, ← hbp]
    rw [← hbp, hT, sub_eq_zero] at hp'
    exact sum_smul_msymm_eq_zero_of_apply_eq_smul htri hreg hb hp'
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hinj
    ⟨T (msymm σ K lam), by simpa [hT] using hfW lam.dominates_refl⟩
  have hw' : T w = T (msymm σ K lam) := congrArg Subtype.val hw
  obtain ⟨b, hb, hbw⟩ := Fintype.mem_span_image_iff_exists_fun_support.1 w.property
  -- The eigenvector is `m_λ - w`.
  refine ⟨Pi.single lam 1 - b, ?_, fun ν hν ↦ ?_, ?_⟩
  · rw [Pi.sub_apply, Pi.single_eq_same, sub_eq_self]
    exact by_contra fun h ↦ (Nat.Partition.strictlyDominates_iff.1 (hb lam h)).2 rfl
  · by_cases hνl : ν = lam
    · exact hνl ▸ lam.dominates_refl
    rw [Pi.sub_apply, Pi.single_eq_of_ne hνl, zero_sub, neg_ne_zero] at hν
    exact (Nat.Partition.strictlyDominates_iff.1 (hb ν hν)).1
  · have hP : ∑ ν, (Pi.single lam 1 - b : n.Partition → K) ν • msymm σ K ν =
        msymm σ K lam - w := by
      simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, hbw, Pi.single_apply, ite_smul,
        one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
    rw [hT, hT] at hw'
    rw [hP, map_sub, smul_sub]
    exact sub_eq_sub_iff_sub_eq_sub.1 hw'.symm

/-- **Existence and uniqueness of triangular eigenvectors.** Let `f` be triangular on the
monomial symmetric polynomials `m_μ` with `μ` dominated by `λ`, with diagonal coefficients `d_μ`,
and let `λ` have at most as many parts as the alphabet has letters. If `d_μ ≠ d_λ` for every `μ`
strictly dominated by `λ` with at most as many parts as the alphabet has letters, then exactly one
polynomial `P = m_λ + ∑_{ν ◁ λ} c_ν m_ν` is an eigenvector of `f`. Its eigenvalue is `d_λ`
(`TauCeti.eq_of_apply_sum_smul_msymm_eq_smul`). -/
theorem existsUnique_eq_sum_smul_msymm_and_apply_eq_smul {f : Module.End K (MvPolynomial σ K)}
    {d : n.Partition → K} {lam : n.Partition} (hlam : lam.parts.card ≤ Fintype.card σ)
    (htri : ∀ μ, lam.Dominates μ → ∃ a : n.Partition → K, (∀ ν, a ν ≠ 0 → μ.Dominates ν) ∧
      a μ = d μ ∧ ∑ ν, a ν • msymm σ K ν = f (msymm σ K μ))
    (hsep : ∀ μ, lam.StrictlyDominates μ → μ.parts.card ≤ Fintype.card σ → d μ ≠ d lam) :
    ∃! P : MvPolynomial σ K,
      (∃ c : n.Partition → K, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
        P = ∑ ν, c ν • msymm σ K ν) ∧ ∃ e : K, f P = e • P := by
  have hreg (μ : n.Partition) (hμ : lam.StrictlyDominates μ)
      (hμσ : μ.parts.card ≤ Fintype.card σ) : IsLeftRegular (d lam - d μ) :=
    (IsRegular.of_ne_zero (sub_ne_zero.2 (hsep μ hμ hμσ).symm)).left
  obtain ⟨c₀, hc₀₁, hc₀, heig⟩ := exists_sum_smul_msymm_apply_eq_smul htri hreg
  refine ⟨_, ⟨⟨c₀, hc₀₁, hc₀, rfl⟩, d lam, heig⟩, ?_⟩
  rintro P ⟨⟨c, hc₁, hc, rfl⟩, e, he⟩
  obtain rfl := eq_of_apply_sum_smul_msymm_eq_smul hlam htri (hc₁ ▸ isRegular_one.left) hc he
  exact sum_smul_msymm_eq_of_apply_eq_smul htri hreg (hc₁.trans hc₀₁.symm) hc hc₀ he heig

end Field

end TauCeti
