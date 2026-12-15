/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.Valuation.Ramification.Idx
public import TauCeti.RingTheory.Valuation.ValuationIndependent
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.RingTheory.Valuation.LinearIndependent

/-!
# The fundamental inequality for an extension of valued fields

Let `vL` be a valuation on a field `L` extending a valuation `vK` on a subfield `K`, with valuation
rings `K₀` and `L₀`. Elements of `L₀` whose residues are linearly independent over the residue
field of `K` behave like an orthonormal family: a combination `∑ cᵢ yᵢ` with `cᵢ ∈ K` has the
value of its largest coefficient (`Valuation.HasExtension.map_sum_smul_eq_sup`). Hence such elements
are linearly independent over `K`, and the residue degree `[k_L : k_K]` is at most the degree
`[L : K]`.

Multiplying them by elements whose values lie in distinct cosets of the value group of `K` keeps
the products valuation independent, hence linearly independent: in a combination, group the terms
by the first factor; each group has the largest value of its terms, which is the value of an
element of `K` times the value of its first factor, so the nonzero groups have pairwise distinct
values and the combination has the largest of them. This gives the **fundamental inequality**
`[Γ_L : Γ_K] · [k_L : k_K] ≤ [L : K]` for a finite extension, where `Γ_K` is the subgroup of values
of elements of `K` in the value group `Γ_L` of `vL`.

## Main results

* `Valuation.HasExtension.rank_residueField_le_rank`: `rank_{k_K} k_L ≤ rank_K L`, and
  `Valuation.HasExtension.finrank_residueField_le_finrank`: `[k_L : k_K] ≤ [L : K]` when `L / K`
  is finite.
* `Valuation.HasExtension.valuationIndependent_mul_of_linearIndependent_residue`: products of
  elements with values in distinct cosets of `Γ_K` with elements of `L₀` whose residues are
  linearly independent over the residue field of `K` are valuation independent.
* `Valuation.HasExtension.linearIndependent_mul_of_linearIndependent_residue`: products of
  elements with values in distinct cosets of `Γ_K` with elements of `L₀` whose residues are
  linearly independent over the residue field of `K` are linearly independent.
* `Valuation.HasExtension.ramificationIdx_mul_finrank_residueField_le_finrank`: the fundamental
  inequality `[Γ_L : Γ_K] · [k_L : k_K] ≤ [L : K]`.

## References

* L. van den Dries, *Lectures on the model theory of valued fields*, in *Model Theory in Algebra,
  Analysis and Arithmetic*, Lecture Notes in Mathematics 2111, Springer, 2014, Proposition 3.19.
* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005,
  Corollary 3.2.3.
-/

public section

open IsLocalRing Module

namespace Valuation.HasExtension

variable {K L Γ₀ Γ₁ : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
  (vK : Valuation K Γ₀) (vL : Valuation L Γ₁) [vK.HasExtension vL]

local notation "K₀" => vK.valuationSubring
local notation "L₀" => vL.valuationSubring

/-- **The residue degree is at most the degree**, as cardinals:
`rank_{k_K} k_L ≤ rank_K L`. -/
theorem rank_residueField_le_rank :
    Module.rank (ResidueField K₀) (ResidueField L₀) ≤ Module.rank K L := by
  let b := Module.Free.chooseBasis (ResidueField K₀) (ResidueField L₀)
  choose y hy using fun i ↦ residue_surjective (b i)
  rw [← b.mk_eq_rank'']
  refine (linearIndependent_of_linearIndependent_residue vK vL (y := y) ?_).cardinal_le_rank
  simpa only [hy] using b.linearIndependent

/-- The residue field extension of a finite extension of valued fields is finite. -/
instance finite_residueField [Module.Finite K L] :
    Module.Finite (ResidueField K₀) (ResidueField L₀) :=
  rank_lt_aleph0_iff.1 ((rank_residueField_le_rank vK vL).trans_lt (rank_lt_aleph0 K L))

/-- **The residue degree is at most the degree**: `[k_L : k_K] ≤ [L : K]`. -/
theorem finrank_residueField_le_finrank [Module.Finite K L] :
    finrank (ResidueField K₀) (ResidueField L₀) ≤ finrank K L := by
  have h := rank_residueField_le_rank vK vL
  rw [← finrank_eq_rank, ← finrank_eq_rank] at h
  exact_mod_cast h

/-- Elements of `L₀` whose residues are linearly independent over the residue field of `K` have
value `1`. -/
private theorem map_eq_one_of_linearIndependent_residue {ι : Type*} {y : ι → L₀}
    (hy : LinearIndependent (ResidueField K₀) fun i ↦ residue L₀ (y i)) (i : ι) :
    vL (y i : L) = 1 :=
  le_antisymm ((vL.mem_valuationSubring_iff _).1 (y i).property) <| not_lt.1 fun hlt ↦
    hy.ne_zero i ((residue_eq_zero_iff _).2 ((vL.mem_maximalIdeal_iff (a := y i)).2 hlt))

/-- **Value-coset representatives times residually independent elements are valuation
independent.** Let `x k ∈ L` have nonzero values `g k` whose classes modulo the value group of `K`
are pairwise distinct, and let the residues of `y i ∈ L₀` be linearly independent over the
residue field of `K`. Then the products `x k * y i` are valuation independent over `K`: a
combination of them has the largest value of its terms. -/
theorem valuationIndependent_mul_of_linearIndependent_residue {κ ι : Type*} {x : κ → L}
    {g : κ → vL.valueGroup} (hx : ∀ k, vL (x k) = ((g k : Γ₁ˣ) : Γ₁))
    (hg : Function.Injective fun k ↦
      QuotientGroup.mk
        (s := ((vL.comap (algebraMap K L)).valueGroup).subgroupOf vL.valueGroup) (g k))
    {y : ι → L₀} (hy : LinearIndependent (ResidueField K₀) fun i ↦ residue L₀ (y i)) :
    vL.ValuationIndependent K fun p : κ × ι ↦ x p.1 * (y p.2 : L) := by
  classical
  -- It suffices to consider combinations indexed by products `T ×ˢ I`.
  refine valuationIndependent_of_exists_superset fun s ↦
    ⟨s.image Prod.fst ×ˢ s.image Prod.snd, fun p hp ↦ Finset.mem_product.2
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩, fun c' ↦ ?_⟩
  set T := s.image Prod.fst
  set I := s.image Prod.snd
  -- Group the terms by their first factor: the group of `k` is `x k * S k`.
  set S : κ → L := fun k ↦ ∑ i ∈ I, c' (k, i) • (y i : L)
  have hgroup : ∑ p ∈ T ×ˢ I, c' p • (x p.1 * (y p.2 : L)) = ∑ k ∈ T, x k * S k := by
    simp only [S, Finset.sum_product, Finset.mul_sum, mul_smul_comm]
  -- Each group has the largest value of its terms.
  have hy1 := map_eq_one_of_linearIndependent_residue vK vL hy
  have hS (k : κ) : vL (x k * S k) = I.sup fun i ↦ vL (c' (k, i) • (x k * (y i : L))) := by
    rw [map_mul, map_sum_smul_eq_sup vK vL (hy.linearIndepOn _),
      Finset.apply_sup_eq_sup_comp_of_linearOrder (vL (x k) * ·)
        (fun _ _ h ↦ mul_le_mul_right h (vL (x k))) (by simp [bot_eq_zero])]
    refine Finset.sup_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, Algebra.smul_def, map_mul, hy1, mul_one]
    exact mul_comm _ _
  -- The value of each group is that of a scalar multiple of its first factor.
  have hc₀ (k : κ) : ∃ a : K, vL (x k * S k) = vL (a • x k) := by
    rcases I.eq_empty_or_nonempty with hI | hI
    · exact ⟨0, by simp [S, hI]⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup I hI fun i ↦ vL (c' (k, i) • (x k * (y i : L)))
    exact ⟨c' (k, i), by rw [hS, hi, ← smul_mul_assoc, map_mul, hy1, mul_one]⟩
  choose a ha using hc₀
  -- Nonzero groups have pairwise distinct values, so the sum has the largest of them.
  rw [hgroup, vL.map_sum_eq_sup_of_ne fun k _ k' _ hne h0 ↦ ?_, Finset.sup_product_left]
  · simp only [hS]
  have hak : a k ≠ 0 := fun h ↦ h0 (by rw [ha, h, zero_smul, map_zero])
  rw [ha, ha]
  by_cases hak' : a k' = 0
  · rwa [hak', zero_smul, map_zero, ← ha]
  exact vL.map_smul_ne_of_quotient_valueGroup hx hg hne hak hak'

/-- **Value-coset representatives times residually independent elements are linearly
independent.** Let `x k ∈ L` have nonzero values `g k` whose classes modulo the value group of
`K` are pairwise distinct, and let the residues of `y i ∈ L₀` be linearly independent over the
residue field of `K`. Then the products `x k * y i` are linearly independent over `K`. -/
theorem linearIndependent_mul_of_linearIndependent_residue {κ ι : Type*} {x : κ → L}
    {g : κ → vL.valueGroup} (hx : ∀ k, vL (x k) = ((g k : Γ₁ˣ) : Γ₁))
    (hg : Function.Injective fun k ↦
      QuotientGroup.mk
        (s := ((vL.comap (algebraMap K L)).valueGroup).subgroupOf vL.valueGroup) (g k))
    {y : ι → L₀} (hy : LinearIndependent (ResidueField K₀) fun i ↦ residue L₀ (y i)) :
    LinearIndependent K fun p : κ × ι ↦ x p.1 * (y p.2 : L) := by
  refine (valuationIndependent_mul_of_linearIndependent_residue vK vL hx hg hy).linearIndependent
    fun p ↦ ?_
  rw [← vL.ne_zero_iff, map_mul, hx, map_eq_one_of_linearIndependent_residue vK vL hy, mul_one]
  exact Units.ne_zero _

/-- **The fundamental inequality**: for a finite extension of valued fields,
`[Γ_L : Γ_K] · [k_L : k_K] ≤ [L : K]`, where `[Γ_L : Γ_K]` is `vL.ramificationIdx K`. -/
theorem ramificationIdx_mul_finrank_residueField_le_finrank [Module.Finite K L] :
    vL.ramificationIdx K * finrank (ResidueField K₀) (ResidueField L₀) ≤ finrank K L := by
  obtain ⟨e, -, he⟩ := vL.exists_linearIndependent_quotient_valueGroup (K := K)
  choose g hg hgq using he
  let b := Module.finBasis (ResidueField K₀) (ResidueField L₀)
  choose y hy using fun i ↦ residue_surjective (b i)
  have hli := linearIndependent_mul_of_linearIndependent_residue vK vL hg
    (fun q₁ q₂ h ↦ by simpa only [hgq] using h) (y := y)
    (by simpa only [hy] using b.linearIndependent)
  have := hli.finite
  let _ := Fintype.ofFinite (vL.valueGroup ⧸
    ((vL.comap (algebraMap K L)).valueGroup).subgroupOf vL.valueGroup)
  rw [ramificationIdx_def, Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card,
    ← Fintype.card_fin (finrank _ _), ← Fintype.card_prod]
  exact hli.fintype_card_le_finrank

end Valuation.HasExtension
