/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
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
`m_λ + ∑_{ν ◁ λ} c_ν m_ν`. This file proves the linear algebra behind that characterization.

* The eigenvalue of such an eigenvector is the diagonal coefficient `d_λ`, provided `λ` has at most
  as many parts as the alphabet has letters. This holds over any commutative semiring.
* Over a commutative ring, there is at most one such eigenvector if `d_λ - d_μ` is regular for every
  `μ` strictly dominated by `λ` (with at most as many parts as the alphabet has letters).
* Over a field, if `d_μ ≠ d_λ` for every `μ` strictly dominated by `λ` (with at most as many parts
  as the alphabet has letters), then there is exactly one such eigenvector.

The monomial symmetric polynomials of partitions with more parts than the alphabet has letters
vanish, so the family `m_ν` is not linearly independent and the coefficients `c_ν` are not
unique; the statements are about the polynomial, not its coefficients. The coefficient of a
combination `∑_ν c_ν m_ν` at the sorted monomial of a partition `ν` that fits in the alphabet is
`c_ν` (`TauCeti.coeff_partWeight_sum_smul_msymm`), and the lexicographic order, which refines
dominance (`Nat.Partition.lex_lt_of_strictlyDominates`), picks the term to compare.

## Main results

* `TauCeti.eq_of_apply_sum_smul_msymm_eq_smul`: the eigenvalue of an eigenvector
  `m_λ + ∑_{ν ◁ λ} c_ν m_ν` of a triangular operator is the diagonal coefficient at `λ`.
* `TauCeti.sum_smul_msymm_eq_of_apply_eq_smul`: over a commutative ring, uniqueness of such an
  eigenvector when the diagonal coefficient at `λ` differs by regular elements from those strictly
  below it.
* `TauCeti.existsUnique_eq_sum_smul_msymm_and_apply_eq_smul`: over a field, existence and
  uniqueness of such an eigenvector when the diagonal coefficient at `λ` differs from those
  strictly below it.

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

/-- The coefficient of a sorted monomial of a partition `ν` that fits in the alphabet in
`f (∑_μ c_μ m_μ)` is `∑_μ c_μ a_{μν}`, given expansions `f m_μ = ∑_ξ a_{μξ} m_ξ` for the `μ` with
`c_μ ≠ 0`. -/
private theorem coeff_partWeight_apply_sum_smul_msymm {f : Module.End R (MvPolynomial σ R)}
    {c : n.Partition → R} {a : n.Partition → n.Partition → R}
    (ha : ∀ μ, c μ ≠ 0 → ∑ ξ, a μ ξ • msymm σ R ξ = f (msymm σ R μ))
    {ν : n.Partition} (hν : ν.parts.card ≤ Fintype.card σ) :
    (f (∑ μ, c μ • msymm σ R μ)).coeff (partWeight σ ν) = ∑ μ, c μ * a μ ν := by
  rw [map_sum, coeff_sum]
  refine sum_congr rfl fun μ _ ↦ ?_
  by_cases hcμ : c μ = 0
  · simp [hcμ]
  rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, ← ha μ hcμ,
    coeff_partWeight_sum_smul_msymm _ hν, smul_eq_mul]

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
  rwa [coeff_partWeight_apply_sum_smul_msymm ha hν, AddMonoidAlgebra.coeff_smul_apply,
    coeff_partWeight_sum_smul_msymm c hν, smul_eq_mul] at h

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
  choose! a hadom hadiag ha using htri
  have h := sum_mul_eq_mul_of_apply_sum_smul_msymm_eq_smul (fun μ hμ ↦ ha μ (hc μ hμ)) he hlam
  rw [sum_eq_single lam, hc₁, one_mul, mul_one, hadiag lam lam.dominates_refl] at h
  · exact h.symm
  · -- A term `c_μ a_{μλ}` with `μ ≠ λ` vanishes: otherwise `μ` and `λ` dominate each other.
    intro μ _ hμ
    by_cases hcμ : c μ = 0
    · rw [hcμ, zero_mul]
    by_cases haμ : a μ lam = 0
    · rw [haμ, mul_zero]
    · exact absurd ((hc μ hcμ).antisymm (hadom μ (hc μ hcμ) lam haμ)).symm hμ
  · exact fun h ↦ absurd (mem_univ lam) h

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

open scoped TauCeti.PartitionLex in
/-- An eigenvector `∑_ν b_ν m_ν` with eigenvalue `d_λ` of an operator triangular below `λ` vanishes
when `b` is supported strictly below `λ` and the diagonal coefficients strictly below `λ` differ
from `d_λ` by regular elements: its lexicographically largest surviving coefficient `b_ν` satisfies
`(d_λ - d_ν) b_ν = 0`. -/
private theorem sum_smul_msymm_eq_zero_of_apply_eq_smul {f : Module.End R (MvPolynomial σ R)}
    {d : n.Partition → R} {lam : n.Partition}
    (htri : ∀ μ, lam.Dominates μ → ∃ a : n.Partition → R, (∀ ν, a ν ≠ 0 → μ.Dominates ν) ∧
      a μ = d μ ∧ ∑ ν, a ν • msymm σ R ν = f (msymm σ R μ))
    (hsep : ∀ μ, lam.StrictlyDominates μ → μ.parts.card ≤ Fintype.card σ →
      IsLeftRegular (d lam - d μ))
    {b : n.Partition → R} (hb : ∀ ν, b ν ≠ 0 → lam.StrictlyDominates ν)
    (h : f (∑ ν, b ν • msymm σ R ν) = d lam • ∑ ν, b ν • msymm σ R ν) :
    ∑ ν, b ν • msymm σ R ν = 0 := by
  classical
  choose! a hadom hadiag ha using htri
  have hlb {μ : n.Partition} (hμ : b μ ≠ 0) : lam.Dominates μ :=
    (Nat.Partition.strictlyDominates_iff.1 (hb μ hμ)).1
  -- The terms that survive in `σ`: nonzero coefficient and at most `|σ|` parts.
  set T := univ.filter fun ν : n.Partition ↦ b ν ≠ 0 ∧ ν.parts.card ≤ Fintype.card σ with hT
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · refine sum_eq_zero fun ν _ ↦ ?_
    by_cases hbν : b ν = 0
    · rw [hbν, zero_smul]
    have hν : ¬ ν.parts.card ≤ Fintype.card σ := fun hν ↦
      (eq_empty_iff_forall_notMem.1 hTe) ν (by simp [hT, hbν, hν])
    rw [msymm_eq_zero_of_card_lt R ν (not_le.1 hν), smul_zero]
  exfalso
  set ν := T.max' hTne
  obtain ⟨hbν, hν⟩ := (mem_filter.1 (T.max'_mem hTne)).2
  have hc := sum_mul_eq_mul_of_apply_sum_smul_msymm_eq_smul (fun μ hμ ↦ ha μ (hlb hμ)) h hν
  rw [sum_eq_single ν, hadiag ν (hlb hbν), mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at hc
  · exact hbν ((hsep ν (hb ν hbν) hν).mul_left_eq_zero_iff.1 hc)
  · -- Any other term `b_μ a_{μν}` with `a_{μν} ≠ 0` would come from a `μ` dominating `ν`, hence
    -- lexicographically larger, and surviving in `σ`, contradicting the maximality of `ν`.
    intro μ _ hμν
    by_cases hbμ : b μ = 0
    · rw [hbμ, zero_mul]
    by_cases haμ : a μ ν = 0
    · rw [haμ, mul_zero]
    exfalso
    have hlt : ν < μ := Nat.Partition.lex_lt_of_strictlyDominates
      (Nat.Partition.strictlyDominates_iff.2 ⟨hadom μ (hlb hbμ) ν haμ, hμν⟩)
    by_cases hμ : μ.parts.card ≤ Fintype.card σ
    · exact not_le.2 hlt (T.le_max' μ (by simp [hT, hbμ, hμ]))
    · -- With too many parts `m_μ = 0`, so every coefficient of `f m_μ` vanishes.
      apply haμ
      rw [← coeff_partWeight_sum_smul_msymm (a μ) hν, ha μ (hlb hbμ),
        msymm_eq_zero_of_card_lt R μ (not_le.1 hμ), map_zero]
      simp
  · exact fun h ↦ absurd (mem_univ ν) h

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
  obtain rfl := eq_of_apply_sum_smul_msymm_eq_smul hlam htri hc₁ hc he
  obtain rfl := eq_of_apply_sum_smul_msymm_eq_smul hlam htri hc₁' hc' he'
  have hsub : ∑ ν, (c - c') ν • msymm σ R ν =
      ∑ ν, c ν • msymm σ R ν - ∑ ν, c' ν • msymm σ R ν := by
    simp only [Pi.sub_apply, sub_smul, sum_sub_distrib]
  rw [← sub_eq_zero, ← hsub]
  refine sum_smul_msymm_eq_zero_of_apply_eq_smul htri hreg (fun ν hν ↦ ?_)
    (by rw [hsub, map_sub, he, he', smul_sub])
  have hνl : ν ≠ lam := fun h ↦ hν (by rw [h, Pi.sub_apply, hc₁, hc₁', sub_self])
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
    (hsep : ∀ μ, lam.StrictlyDominates μ → μ.parts.card ≤ Fintype.card σ → d μ ≠ d lam) :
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
    exact sum_smul_msymm_eq_zero_of_apply_eq_smul htri
      (fun μ hμ hμσ ↦ (IsRegular.of_ne_zero (sub_ne_zero.2 (hsep μ hμ hμσ).symm)).left) hb hp'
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
monomial symmetric polynomials `m_μ` with `μ` dominated by `λ`, with diagonal coefficients `d_μ`. If
`d_μ ≠ d_λ` for every `μ` strictly dominated by `λ` with at most as many parts as the alphabet has
letters, then exactly one polynomial `P = m_λ + ∑_{ν ◁ λ} c_ν m_ν` is an eigenvector of `f`. If `λ`
has at most as many parts as the alphabet has letters, then its eigenvalue is `d_λ`
(`TauCeti.eq_of_apply_sum_smul_msymm_eq_smul`); otherwise `P = 0`. -/
theorem existsUnique_eq_sum_smul_msymm_and_apply_eq_smul {f : Module.End K (MvPolynomial σ K)}
    {d : n.Partition → K} {lam : n.Partition}
    (htri : ∀ μ, lam.Dominates μ → ∃ a : n.Partition → K, (∀ ν, a ν ≠ 0 → μ.Dominates ν) ∧
      a μ = d μ ∧ ∑ ν, a ν • msymm σ K ν = f (msymm σ K μ))
    (hsep : ∀ μ, lam.StrictlyDominates μ → μ.parts.card ≤ Fintype.card σ → d μ ≠ d lam) :
    ∃! P : MvPolynomial σ K,
      (∃ c : n.Partition → K, c lam = 1 ∧ (∀ ν, c ν ≠ 0 → lam.Dominates ν) ∧
        P = ∑ ν, c ν • msymm σ K ν) ∧ ∃ e : K, f P = e • P := by
  obtain ⟨c₀, hc₀₁, hc₀, heig⟩ := exists_sum_smul_msymm_apply_eq_smul htri hsep
  refine ⟨_, ⟨⟨c₀, hc₀₁, hc₀, rfl⟩, d lam, heig⟩, ?_⟩
  rintro P ⟨⟨c, hc₁, hc, rfl⟩, e, he⟩
  exact sum_smul_msymm_eq_of_apply_eq_smul htri
    (fun μ hμ hμσ ↦ (IsRegular.of_ne_zero (sub_ne_zero.2 (hsep μ hμ hμσ).symm)).left)
    hc₁ hc hc₀₁ hc₀ he heig

end Field

end TauCeti
