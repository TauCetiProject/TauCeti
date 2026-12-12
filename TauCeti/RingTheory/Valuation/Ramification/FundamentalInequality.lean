/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.Valuation.Ramification.Idx
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.RingTheory.Algebraic.LinearIndependent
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
the products linearly independent: in a relation, group the terms by the first factor; each group
has the value of an element of `K` times the value of its first factor, so the nonzero groups have
pairwise distinct values and cannot cancel. This gives the **fundamental inequality**
`[Γ_L : Γ_K] · [k_L : k_K] ≤ [L : K]` for a finite extension, where `Γ_K` is the subgroup of values
of elements of `K` in the value group `Γ_L` of `vL`.

The same independence statements show that for an algebraic extension `L / K` the quotient
`Γ_L / Γ_K` is a torsion group and `k_L / k_K` is algebraic: if the value of `x ∈ L` had infinite
order modulo `Γ_K`, or the residue of `y ∈ L₀` were transcendental over `k_K`, then arbitrarily
many powers of `x`, respectively `y`, would be linearly independent over `K`.

## Main results

* `Valuation.HasExtension.rank_residueField_le_rank`: `rank_{k_K} k_L ≤ rank_K L`, and
  `Valuation.HasExtension.finrank_residueField_le_finrank`: `[k_L : k_K] ≤ [L : K]` when `L / K`
  is finite.
* `Valuation.HasExtension.linearIndependent_mul_of_linearIndependent_residue`: products of
  elements with values in distinct cosets of `Γ_K` with elements of `L₀` whose residues are
  linearly independent over the residue field of `K` are linearly independent.
* `Valuation.HasExtension.ramificationIdx_mul_finrank_residueField_le_finrank`: the fundamental
  inequality `[Γ_L : Γ_K] · [k_L : k_K] ≤ [L : K]`.
* `Valuation.isMulTorsion_quotient_valueGroup`, with the pointwise
  `Valuation.isOfFinOrder_mk_valueGroup_of_isAlgebraic`: for `L / K` algebraic, `Γ_L / Γ_K` is a
  torsion group.
* `Valuation.HasExtension.isAlgebraic_residue` and the instance
  `Valuation.HasExtension.isAlgebraic_residueField`: for `L / K` algebraic, `k_L / k_K` is
  algebraic.

## References

* L. van den Dries, *Lectures on the model theory of valued fields*, in *Model Theory in Algebra,
  Analysis and Arithmetic*, Lecture Notes in Mathematics 2111, Springer, 2014, Proposition 3.19.
* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005,
  Corollary 3.2.3.
* N. Bourbaki, *Commutative Algebra*, Chapter VI, §8, no. 1.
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

/-- **Residues of algebraic elements are algebraic.** If `y ∈ L₀` is algebraic over `K`, its
residue is algebraic over the residue field of `K`. -/
theorem isAlgebraic_residue {y : L₀} (hy : IsAlgebraic K (y : L)) :
    IsAlgebraic (ResidueField K₀) (residue L₀ y) := by
  by_contra h
  -- The powers of the residue are independent, hence so are the powers `y ^ i`, `i ≤ d`.
  obtain ⟨d, hd⟩ := hy.exists_card_le_of_linearIndependent_pow
  have hli : LinearIndependent K fun i : Fin (d + 1) ↦ ((y ^ (i : ℕ) : L₀) : L) :=
    linearIndependent_of_linearIndependent_residue vK vL (by
      simpa only [map_pow, Function.comp_def] using
        (Transcendental.linearIndependent_pow h).comp _ Fin.val_injective)
  simpa using hd (fun i : Fin (d + 1) ↦ (i : ℕ)) (by simpa using hli)

/-- The residue field extension of an algebraic extension of valued fields is algebraic. -/
instance isAlgebraic_residueField [Algebra.IsAlgebraic K L] :
    Algebra.IsAlgebraic (ResidueField K₀) (ResidueField L₀) where
  isAlgebraic a := by
    obtain ⟨y, rfl⟩ := residue_surjective a
    exact isAlgebraic_residue vK vL (Algebra.IsAlgebraic.isAlgebraic _)

end Valuation.HasExtension

namespace Valuation

variable {K L Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- **Values of algebraic elements are torsion modulo the base value group.** If `x ∈ L` is
algebraic over `K` with `w x = g`, then the class of `g` in `Γ_w / Γ_{w|_K}` has finite order. -/
theorem isOfFinOrder_mk_valueGroup_of_isAlgebraic [Ring L] [Algebra K L] (w : Valuation L Γ)
    {x : L} (hx : IsAlgebraic K x) {g : w.valueGroup} (hg : w x = ((g : Γˣ) : Γ)) :
    IsOfFinOrder (QuotientGroup.mk
      (s := ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) g) := by
  by_contra h
  rw [← injective_pow_iff_not_isOfFinOrder] at h
  -- The powers `x ^ i`, `i ≤ d`, have values in distinct cosets, so they are independent.
  obtain ⟨d, hd⟩ := hx.exists_card_le_of_linearIndependent_pow
  have hli : LinearIndependent K fun i : Fin (d + 1) ↦ x ^ (i : ℕ) :=
    w.linearIndependent_of_quotient_valueGroup (g := fun i : Fin (d + 1) ↦ g ^ (i : ℕ))
      (fun i ↦ by simp [hg]) fun i j hij ↦ Fin.ext (h (by simpa using hij))
  simpa using hd (fun i : Fin (d + 1) ↦ (i : ℕ)) hli

/-- **In an algebraic extension the value-group quotient is torsion**: `Γ_w / Γ_{w|_K}` is a
torsion group. -/
theorem isMulTorsion_quotient_valueGroup [DivisionRing L] [Algebra K L] (w : Valuation L Γ)
    [Algebra.IsAlgebraic K L] :
    IsMulTorsion
      (w.valueGroup ⧸ ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) := by
  intro q
  induction q using QuotientGroup.induction_on with | H g => ?_
  obtain ⟨x, hx⟩ : ∃ x : L, w x = ((g : Γˣ) : Γ) := by
    simpa only [coe_toMonoidWithZeroHom] using MonoidWithZeroHom.mem_valueGroup_iff.mp g.property
  exact w.isOfFinOrder_mk_valueGroup_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x) hx

end Valuation
