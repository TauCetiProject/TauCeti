/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial

/-!
# The product rule for the monomial symmetric polynomials

The product of two monomial symmetric polynomials is again symmetric, so it is a combination of
monomial symmetric polynomials,

`m_μ m_ν = ∑_κ a^κ_{μν} m_κ`,

and the coefficients are counts. A monomial `x^e` of `m_μ m_ν` arises once for each way of writing
`e = α + β` with `x^α` a monomial of `m_μ` and `x^β` a monomial of `m_ν`, that is with the nonzero
exponents of `α` the parts of `μ` and those of `β` the parts of `ν`
(`MvPolynomial.coeff_msymm_mul_msymm`). This count depends only on the partition of the exponents
of `e`: renaming the letters injectively, in particular sorting the exponents, does not change it.
For a partition `κ` it is the structure constant `Nat.Partition.msymmMulCoeff μ ν κ`, the number of
pairs `(α, β)` of exponent vectors with `α + β = (κ₀, κ₁, …)`, `α` of shape `μ` and `β` of shape
`ν`. Since the shape determines the degree, it vanishes unless `κ` is a partition of `m + n`
(`Nat.Partition.msymmMulCoeff_eq_zero_of_ne`).

The expansion `MvPolynomial.msymm_mul_msymm` holds in every alphabet over every commutative
semiring, the sum running over all partitions of `m + n`; the partitions with more parts than the
alphabet has letters contribute nothing there. It is the finite form of the product rule for the
monomial symmetric functions, `TauCeti.stableSymmetricMul_stableMsymm_stableMsymm`.

## Main definitions

* `Nat.Partition.msymmMulCoeff μ ν κ`: the structure constant `a^κ_{μν}` of the monomial symmetric
  functions.

## Main results

* `Nat.Partition.msymmMulCoeff_eq_card_of_coe_eq`: `a^κ_{μν}` counts the pairs `(α, β)` of finitely
  supported functions `ℕ → ℕ` with `α + β = (i ↦ κ_i)`, `α` of shape `μ` and `β` of shape `ν`.
* `Nat.Partition.msymmMulCoeff_eq_card`: the same count at any exponent vector, in any finite
  alphabet, whose exponents form the partition `κ`.
* `Nat.Partition.msymmMulCoeff_comm`: `a^κ_{μν} = a^κ_{νμ}`.
* `MvPolynomial.coeff_msymm_mul_msymm`: the coefficient of `m_μ m_ν` at a monomial of degree
  `m + n` is the structure constant at the partition of its exponents.
* `MvPolynomial.msymm_mul_msymm`: **the product rule** `m_μ m_ν = ∑_κ a^κ_{μν} m_κ`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2: the monomial symmetric functions and their products.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.3.
-/

public section

open Finset

namespace Nat.Partition

variable {m n k : ℕ}

/-- **The structure constants of the monomial symmetric functions**: for partitions `μ` of `m`,
`ν` of `n` and `κ` of `k`, the number `a^κ_{μν}` of pairs `(α, β)` of exponent vectors with
`α + β = (κ₀, κ₁, …)`, the nonzero exponents of `α` being the parts of `μ` and those of `β` the
parts of `ν`, as multisets. It is the coefficient of `m_κ` in `m_μ m_ν`
(`MvPolynomial.msymm_mul_msymm`). The exponent vectors are read in the alphabet `Fin ℓ(κ)`;
`Nat.Partition.msymmMulCoeff_eq_card_of_coe_eq` reads them on `ℕ` and
`Nat.Partition.msymmMulCoeff_eq_card` in any finite alphabet. -/
noncomputable def msymmMulCoeff (μ : m.Partition) (ν : n.Partition) (κ : k.Partition) : ℕ :=
  #{p ∈ antidiagonal (TauCeti.rowLenWeight κ.parts.card (YoungDiagram.ofPartition κ)) |
    p.1.support.val.map p.1 = μ.parts ∧ p.2.support.val.map p.2 = ν.parts}

/-- An exponent vector whose nonzero exponents are the parts of a partition of `m` has degree
`m`. -/
private theorem degree_eq_of_map_support_eq {σ : Type*} {α : σ →₀ ℕ} (μ : m.Partition)
    (h : α.support.val.map α = μ.parts) : α.degree = m := by
  rw [Finsupp.degree_apply, Finset.sum_eq_multiset_sum, h, μ.parts_sum]

/-- **Counting the splittings of an exponent vector by shape is invariant under injective
renaming of the letters.** -/
private theorem card_filter_antidiagonal_embDomain {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (f : σ ↪ τ) (μ : m.Partition) (ν : n.Partition) (e : σ →₀ ℕ) :
    #{p ∈ antidiagonal (e.embDomain f) |
        p.1.support.val.map p.1 = μ.parts ∧ p.2.support.val.map p.2 = ν.parts} =
      #{p ∈ antidiagonal e |
        p.1.support.val.map p.1 = μ.parts ∧ p.2.support.val.map p.2 = ν.parts} := by
  have hshape (α : σ →₀ ℕ) :
      (α.embDomain f).support.val.map (α.embDomain f) = α.support.val.map α := by
    rw [Finsupp.support_embDomain, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun a _ => Finsupp.embDomain_apply_self f α a
  rw [← Finsupp.image_prodMap_embDomain_antidiagonal, Finset.filter_image,
    Finset.card_image_of_injective _
      ((Finsupp.embDomain_injective f).prodMap (Finsupp.embDomain_injective f))]
  simp only [Prod.map_fst, Prod.map_snd, hshape]

/-- Extending the row lengths `x₀^{κ₀} x₁^{κ₁} ⋯` of `κ`, in any alphabet `Fin N` with at least as
many letters as `κ` has parts, by zero to `ℕ` gives the function `i ↦ κ_i`. -/
private theorem coe_embDomain_rowLenWeight (κ : k.Partition) {N : ℕ} (hN : κ.parts.card ≤ N) :
    ⇑((TauCeti.rowLenWeight N (YoungDiagram.ofPartition κ)).embDomain Fin.valEmbedding) =
      (YoungDiagram.ofPartition κ).rowLen := by
  rw [Finsupp.embDomain_eq_mapDomain, Fin.valEmbedding_apply]
  exact TauCeti.mapDomain_rowLenWeight (by rwa [YoungDiagram.colLen_zero_ofPartition])

/-- **The structure constant `a^κ_{μν}` counts pairs of finitely supported functions on `ℕ`**: for
any `e : ℕ →₀ ℕ` with `e i = κ_i` for every `i`, it is the number of pairs `(α, β)` with
`α + β = e`, the nonzero values of `α` being the parts of `μ` and those of `β` the parts of `ν`, as
multisets. -/
theorem msymmMulCoeff_eq_card_of_coe_eq (μ : m.Partition) (ν : n.Partition) (κ : k.Partition)
    {e : ℕ →₀ ℕ} (he : ⇑e = (YoungDiagram.ofPartition κ).rowLen) :
    msymmMulCoeff μ ν κ =
      #{p ∈ antidiagonal e |
        p.1.support.val.map p.1 = μ.parts ∧ p.2.support.val.map p.2 = ν.parts} := by
  rw [DFunLike.coe_injective (he.trans (coe_embDomain_rowLenWeight κ le_rfl).symm),
    card_filter_antidiagonal_embDomain, msymmMulCoeff]

/-- Counting the splittings by shape at the row lengths `x₀^{κ₀} x₁^{κ₁} ⋯` of `κ`, in any
alphabet `Fin N` with at least as many letters as `κ` has parts, gives `a^κ_{μν}`. -/
private theorem card_filter_antidiagonal_rowLenWeight (μ : m.Partition) (ν : n.Partition)
    (κ : k.Partition) {N : ℕ} (hN : κ.parts.card ≤ N) :
    #{p ∈ antidiagonal (TauCeti.rowLenWeight N (YoungDiagram.ofPartition κ)) |
        p.1.support.val.map p.1 = μ.parts ∧ p.2.support.val.map p.2 = ν.parts} =
      msymmMulCoeff μ ν κ := by
  rw [← card_filter_antidiagonal_embDomain Fin.valEmbedding,
    msymmMulCoeff_eq_card_of_coe_eq μ ν κ (coe_embDomain_rowLenWeight κ hN)]

/-- **The structure constant `a^κ_{μν}` counts the splittings of any exponent vector of shape
`κ`**: in any finite alphabet, for an exponent vector `e` whose nonzero exponents form the
partition `κ`, it is the number of ways of writing `e = α + β` with the nonzero exponents of `α` the
parts of `μ` and those of `β` the parts of `ν`. -/
theorem msymmMulCoeff_eq_card {σ : Type*} [Finite σ] [DecidableEq σ] (μ : m.Partition)
    (ν : n.Partition) (e : σ →₀ ℕ) (h : e.degree = k) :
    msymmMulCoeff μ ν (TauCeti.weightPartition e h) =
      #{p ∈ antidiagonal e |
        p.1.support.val.map p.1 = μ.parts ∧ p.2.support.val.map p.2 = ν.parts} := by
  have := Fintype.ofFinite σ
  obtain ⟨π, hπ⟩ := TauCeti.exists_perm_mapDomain_eq_partWeight e h
  have hperm : e.embDomain (π : σ ≃ σ).toEmbedding =
      (TauCeti.rowLenWeight (Fintype.card σ)
        (YoungDiagram.ofPartition (TauCeti.weightPartition e h))).embDomain
          (Fintype.equivFin σ).symm.toEmbedding := by
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain, Equiv.coe_toEmbedding,
      Equiv.coe_toEmbedding, hπ, TauCeti.partWeight_eq_mapDomain]
  rw [← card_filter_antidiagonal_embDomain (π : σ ≃ σ).toEmbedding, hperm,
    card_filter_antidiagonal_embDomain, card_filter_antidiagonal_rowLenWeight]
  exact TauCeti.card_parts_weightPartition_le e h

/-- **The structure constants are symmetric**: `a^κ_{μν} = a^κ_{νμ}`, by exchanging the two
factors of each splitting. -/
theorem msymmMulCoeff_comm (μ : m.Partition) (ν : n.Partition) (κ : k.Partition) :
    msymmMulCoeff μ ν κ = msymmMulCoeff ν μ κ := by
  rw [msymmMulCoeff, msymmMulCoeff]
  refine Finset.card_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_)
    (fun _ _ => rfl) (fun _ _ => rfl)
  all_goals
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_antidiagonal, Prod.fst_swap,
      Prod.snd_swap] at hp ⊢
    exact ⟨by rw [add_comm, hp.1], hp.2.2, hp.2.1⟩

/-- **The structure constant `a^κ_{μν}` vanishes unless `κ` is a partition of `m + n`**: the shapes
of the two factors determine their degrees. -/
theorem msymmMulCoeff_eq_zero_of_ne (μ : m.Partition) (ν : n.Partition) (κ : k.Partition)
    (h : k ≠ m + n) : msymmMulCoeff μ ν κ = 0 := by
  rw [msymmMulCoeff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p hp ⟨hμ, hν⟩
  refine h ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [← TauCeti.degree_rowLenWeight_ofPartition κ le_rfl, ← hp, map_add,
    degree_eq_of_map_support_eq μ hμ, degree_eq_of_map_support_eq ν hν]

end Nat.Partition

namespace MvPolynomial

variable {σ R : Type*} [Fintype σ] [CommSemiring R] {m n : ℕ}

/-- **The coefficients of a monomial symmetric polynomial**, with no hypothesis on the degree: the
coefficient of `m_μ` at `x^α` is `1` when the nonzero exponents of `α` are the parts of `μ`, and
`0` otherwise. -/
theorem coeff_msymm_eq_ite [DecidableEq σ] (μ : m.Partition) (α : σ →₀ ℕ) :
    (msymm σ R μ).coeff α = if α.support.val.map α = μ.parts then 1 else 0 := by
  by_cases hα : α.degree = m
  · rw [TauCeti.coeff_msymm R μ hα, ← TauCeti.weightPartition_parts α hα]
    exact if_congr Nat.Partition.ext_iff rfl rfl
  · rw [TauCeti.coeff_msymm_eq_zero_of_degree_ne R μ hα, eq_comm, ite_eq_right_iff]
    exact fun h => absurd (Nat.Partition.degree_eq_of_map_support_eq μ h) hα

/-- **The coefficients of a product of two monomial symmetric polynomials are structure
constants**: the coefficient of `m_μ m_ν` at a monomial `x^e` of degree `m + n` is `a^κ_{μν}`, for
`κ` the partition of the exponents of `e`. -/
theorem coeff_msymm_mul_msymm [DecidableEq σ] (μ : m.Partition) (ν : n.Partition)
    {e : σ →₀ ℕ} (h : e.degree = m + n) :
    (msymm σ R μ * msymm σ R ν).coeff e =
      (μ.msymmMulCoeff ν (TauCeti.weightPartition e h) : R) := by
  rw [Nat.Partition.msymmMulCoeff_eq_card, coeff_mul, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_msymm_eq_ite, coeff_msymm_eq_ite, ite_zero_mul_ite_zero, mul_one, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

/-- **The product rule for the monomial symmetric polynomials**: `m_μ m_ν = ∑_κ a^κ_{μν} m_κ`, the
sum running over all partitions `κ` of `m + n`, with the structure constants
`Nat.Partition.msymmMulCoeff`. Those `κ` with more parts than the alphabet has letters contribute
nothing, their monomial symmetric polynomial vanishing there. -/
theorem msymm_mul_msymm [DecidableEq σ] (μ : m.Partition) (ν : n.Partition) :
    msymm σ R μ * msymm σ R ν =
      ∑ κ : (m + n).Partition, (μ.msymmMulCoeff ν κ : R) • msymm σ R κ := by
  ext e
  rw [coeff_sum]
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  by_cases he : e.degree = m + n
  · rw [coeff_msymm_mul_msymm μ ν he, Finset.sum_eq_single (TauCeti.weightPartition e he)]
    · rw [TauCeti.coeff_msymm R _ he, ite_eq_left rfl, mul_one]
    · exact fun κ _ hne => by
        rw [TauCeti.coeff_msymm R κ he, ite_eq_right fun hw => hne hw.symm, mul_zero]
    · exact fun hmem => absurd (Finset.mem_univ _) hmem
  · rw [((TauCeti.isHomogeneous_msymm R μ).mul (TauCeti.isHomogeneous_msymm R ν)).coeff_eq_zero he]
    exact (Finset.sum_eq_zero fun κ _ => by
      rw [TauCeti.coeff_msymm_eq_zero_of_degree_ne R κ he, mul_zero]).symm

end MvPolynomial
