/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.Valuation.Ramification.Idx
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.RingTheory.Valuation.LinearIndependent

/-!
# The fundamental inequality for an extension of valued fields

Let `vL` be a valuation on a field `L` extending a valuation `vK` on a subfield `K`, with valuation
rings `K₀` and `L₀`. Elements of `L₀` whose residues are linearly independent over the residue
field of `K` behave like an orthonormal family: a combination `∑ cᵢ yᵢ` with `cᵢ ∈ K` has the
value of its largest coefficient. Hence such elements are linearly independent over `K`, and the
residue degree `[k_L : k_K]` is at most the degree `[L : K]`.

Multiplying them by elements whose values lie in distinct cosets of the value group of `K` keeps
the products linearly independent: in a relation, group the terms by the first factor; each group
has the value of an element of `K` times the value of its first factor, so the nonzero groups have
pairwise distinct values and cannot cancel. This gives the **fundamental inequality**
`[Γ_L : Γ_K] · [k_L : k_K] ≤ [L : K]` for a finite extension, where `Γ_K` is the subgroup of values
of elements of `K` in the value group `Γ_L` of `vL`.

## Main results

* `Valuation.HasExtension.map_sum_smul_eq_sup`: if the residues of the `y i ∈ L₀` with `i ∈ s`
  are linearly independent over the residue field of `K`, then `vL (∑ i ∈ s, c i • y i)` is the
  largest of the values `vL (c i)`.
* `Valuation.HasExtension.linearIndependent_of_linearIndependent_residue`: such `y i` are linearly
  independent over `K`.
* `Valuation.HasExtension.rank_residueField_le_rank`: `rank_{k_K} k_L ≤ rank_K L`, and
  `Valuation.HasExtension.finrank_residueField_le_finrank`: `[k_L : k_K] ≤ [L : K]` when `L / K`
  is finite.
* `Valuation.HasExtension.linearIndependent_mul_of_linearIndependent_residue`: products of
  elements with values in distinct cosets of `Γ_K` with such `y i` are linearly independent.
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

/-- **Residually independent elements are orthonormal.** If the residues of the `y i ∈ L₀` with
`i ∈ s` are linearly independent over the residue field of `K`, then a combination
`∑ i ∈ s, c i • y i` with coefficients in `K` has the largest of the values `vL (c i)`. -/
theorem map_sum_smul_eq_sup {ι : Type*} {y : ι → L₀} {s : Finset ι}
    (hy : LinearIndepOn (ResidueField K₀) (fun i ↦ residue L₀ (y i)) (s : Set ι)) (c : ι → K) :
    vL (∑ i ∈ s, c i • (y i : L)) = s.sup fun i ↦ vL (algebraMap K L (c i)) := by
  classical
  refine le_antisymm (vL.map_sum_le fun i hi ↦ ?_) ?_
  · rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_right' ((vL.mem_valuationSubring_iff _).1 (y i).property)).trans
      (Finset.le_sup (f := fun i ↦ vL (algebraMap K L (c i))) hi)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [bot_eq_zero]
  obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup s hs fun i ↦ vL (algebraMap K L (c i))
  rw [hsup]
  rcases eq_or_ne (c j) 0 with hcj | hcj
  · simp [hcj]
  -- Divided by `c j`, the coefficients lie in `K₀` and the one at `j` is `1`.
  have hle (i) (hi : i ∈ s) : vK (c i / c j) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((vK.pos_iff).2 hcj), ← val_map_le_iff vK vL, ← hsup]
    exact Finset.le_sup (f := fun i ↦ vL (algebraMap K L (c i))) hi
  let a : ι → K₀ := fun i ↦
    if h : vK (c i / c j) ≤ 1 then ⟨c i / c j, (vK.mem_valuationSubring_iff _).2 h⟩ else 0
  have ha (i) (hi : i ∈ s) : (a i : K) = c i / c j := by simp only [a, hle i hi, ↓reduceDIte]
  let r : L₀ := ∑ i ∈ s, algebraMap K₀ L₀ (a i) * y i
  have hr : ∑ i ∈ s, c i • (y i : L) = algebraMap K L (c j) * r := by
    push_cast [r, coe_algebraMap_valuationSubring_eq, Finset.mul_sum, Algebra.smul_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ha i hi, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hcj]
  -- The residue of `r` is a combination of the residues of the `y i` with coefficient `1` at `j`.
  have hres : residue L₀ r = ∑ i ∈ s, residue K₀ (a i) • residue L₀ (y i) := by
    simp only [r, map_sum, map_mul, Algebra.smul_def, ResidueField.algebraMap_residue]
  have hr1 : vL (r : L) = 1 := by
    refine le_antisymm ((vL.mem_valuationSubring_iff _).1 r.property) (not_lt.1 fun hlt ↦ ?_)
    have h0 : residue L₀ r = 0 := (residue_eq_zero_iff r).2 (vL.mem_maximalIdeal_iff.2 hlt)
    have haj : residue K₀ (a j) = 0 := linearIndepOn_finset_iff.1 hy _ (hres ▸ h0) j hj
    rw [show a j = 1 from Subtype.ext ((ha j hj).trans (div_self hcj)), map_one] at haj
    exact one_ne_zero haj
  rw [hr, map_mul, hr1, mul_one]

/-- **Residually independent elements are linearly independent.** If the residues of `y i ∈ L₀`
are linearly independent over the residue field of `K`, then the `y i` are linearly independent
over `K`. -/
theorem linearIndependent_of_linearIndependent_residue {ι : Type*} {y : ι → L₀}
    (hy : LinearIndependent (ResidueField K₀) fun i ↦ residue L₀ (y i)) :
    LinearIndependent K fun i ↦ (y i : L) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have h := map_sum_smul_eq_sup vK vL (hy.linearIndepOn s) c
  rw [hc, map_zero] at h
  have hci := (Finset.le_sup (f := fun i ↦ vL (algebraMap K L (c i))) hi).trans h.ge
  simpa using hci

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
  classical
  rw [linearIndependent_iff]
  intro l hl
  set T := l.support.image Prod.fst
  set I := l.support.image Prod.snd
  have hsupp : l.support ⊆ T ×ˢ I := fun p hp ↦
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  -- Group the terms of the relation by their first factor.
  set S : κ → L := fun k ↦ ∑ i ∈ I, l (k, i) • (y i : L)
  have hsum : ∑ k ∈ T, x k * S k = 0 := by
    rw [← hl, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset l hsupp (fun p a ↦ a • (x p.1 * (y p.2 : L))) (by simp),
      Finset.sum_product]
    simp only [S, Finset.mul_sum, mul_smul_comm]
  -- Each group has the value of a scalar multiple of its first factor.
  have hS (k : κ) : ∃ c : K, vL (x k * S k) = vL (c • x k) := by
    rcases I.eq_empty_or_nonempty with hI | hI
    · exact ⟨0, by simp [S, hI]⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup I hI fun i ↦ vL (algebraMap K L (l (k, i)))
    refine ⟨l (k, i), ?_⟩
    rw [map_mul, map_sum_smul_eq_sup vK vL (hy.linearIndepOn _), hi, Algebra.smul_def, map_mul,
      mul_comm]
  choose c hc using hS
  -- Nonzero groups have distinct values, so they cannot cancel: every group vanishes.
  have hzero (k : κ) (hk : k ∈ T) : vL (x k * S k) = 0 := by
    by_contra hk0
    obtain ⟨k₁, -, k₂, -, hne, h₁, h₂, heq⟩ :=
      vL.exists_map_eq_of_map_sum_eq_zero hk hk0 (by rw [hsum, map_zero])
    simp only [hc] at h₁ h₂ heq
    refine vL.map_smul_ne_of_quotient_valueGroup hx hg hne (fun h ↦ h₁ ?_) (fun h ↦ h₂ ?_) heq
      <;> simp [h]
  ext ⟨k, i⟩
  by_contra hki
  have hp : (k, i) ∈ l.support := Finsupp.mem_support_iff.2 hki
  have hk := hzero k (Finset.mem_image_of_mem _ hp)
  rw [map_mul, hx, mul_eq_zero, or_iff_right (Units.ne_zero _),
    map_sum_smul_eq_sup vK vL (hy.linearIndepOn _)] at hk
  have hle := (Finset.le_sup (f := fun i ↦ vL (algebraMap K L (l (k, i))))
    (Finset.mem_image_of_mem Prod.snd hp)).trans hk.le
  exact hki (by simpa using hle)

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
