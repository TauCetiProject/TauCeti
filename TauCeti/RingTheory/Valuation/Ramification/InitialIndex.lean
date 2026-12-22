/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Ramification.Idx
public import TauCeti.Algebra.Order.Group.InitialIndex
public import Mathlib.Algebra.Group.Subgroup.Order
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Valuation.Extension
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import TauCeti.RingTheory.Valuation.Ideal.Map
import TauCeti.RingTheory.Valuation.Ideal.Length
import TauCeti.RingTheory.Valuation.ValueGroupTransport

/-!
# The initial index of a valuation on an algebra

Let `w` be a valuation on a `K`-algebra `L`, with value group `Γ_L` and with `Γ_K ≤ Γ_L` the value
group of its restriction to `K`. The *initial index* `ε(Γ_L | Γ_K)` of `w` is the initial index
(`Subgroup.initialIndex`) of `Γ_K` in `Γ_L`: in additive notation, the number of `γ ∈ Γ_L` with
`0 ≤ γ < α` for every positive `α ∈ Γ_K`. This file specialises the theory of
`TauCeti.Algebra.Order.Group.InitialIndex` to valuations, comparing `ε` with the ramification index
`e = [Γ_L : Γ_K]` (`Valuation.ramificationIdx`).

The two indices differ in general: for `Γ_K = ℤ ×ₗ ℤ` and `Γ_L = ½ℤ ×ₗ ℤ`, `e = 2` and `ε = 1`.
For an extension of valued fields with valuation rings `V ⊆ W`, it is the initial index, not the
ramification index, that is Mathlib's ramification index `Ideal.ramificationIdx` of the maximal
ideal of `W` over `V`. When there are finitely many initial values, both are the length of
`W / 𝔪_V W`; otherwise that length is `⊤` and both indices are `0`. The ideals of `W` containing
`𝔪_V W` form a chain, separated by the initial values.

## Main definitions

* `Valuation.initialIndex`: the initial index `ε(Γ_L | Γ_K)`, `0` when infinite.

## Main results

* `Valuation.initialIndex_pos` and `Valuation.initialIndex_le_ramificationIdx`: `1 ≤ ε ≤ e` when
  `e` is finite.
* `Valuation.initialIndex_eq_ramificationIdx_iff`: when `e` is finite, `ε = e` exactly when every
  class of `Γ_L / Γ_K` contains an initial value.
* `Valuation.initialIndex_eq_ramificationIdx_iff_exists_finset`: when `e` is finite, `ε = e`
  exactly when the values `≤ 1` of `w` are covered by finitely many translates
  `γᵢ · (Γ_K)_{≤ 1}` with `γᵢ ≤ 1`.
* `Valuation.initialIndex_eq_one_of_denselyOrdered`: if `Γ_K` is densely ordered (it has no
  largest element below `1`) and `Γ_L / Γ_K` is torsion, then `ε = 1`.
* `Valuation.initialIndex_eq_ramificationIdx_of_isCyclic`: if `Γ_K` is cyclic (for instance
  discrete of rank one) and `Γ_L / Γ_K` is torsion, then `ε = e`.
* `Valuation.length_quotient_map_maximalIdeal`: for valuations `vK` on a field `K` and `vL` on a
  field `L` extending it, with valuation rings `𝒪_K ⊆ 𝒪_L`, the length of `𝒪_L ⧸ 𝔪_K 𝒪_L` is the
  number of initial values, `⊤` when there are infinitely many.
* `Valuation.initialIndex_eq_ideal_ramificationIdx`: Mathlib's ramification index
  `(maximalIdeal 𝒪_L).ramificationIdx 𝒪_K` is the initial index `ε`, not the ramification index
  `e`.

## References

* S. D. Cutkosky and J. Novacoski, *Essentially finite generation of valuation rings in terms of
  classical invariants*, Math. Nachr. 294 (2021), §1 and Proposition 3.3.
* O. Endler, *Valuation theory*, Springer, 1972, §18.
-/

public section

namespace Valuation

variable {K L Γ : Type*} [CommRing K] [Ring L] [Algebra K L] [LinearOrderedCommMonoidWithZero Γ]
  (w : Valuation L Γ)

variable (K) in
/-- The **initial index** `ε(Γ_L | Γ_K)` of a valuation `w` on a `K`-algebra `L`: the initial index
(`Subgroup.initialIndex`) of the value group `Γ_K` of the restriction of `w` to `K` inside the value
group `Γ_L` of `w`. It counts the values `γ ≤ 1` of `w` with `α < γ` for every value `α < 1` of
`K`, and is `0` when there are infinitely many. -/
noncomputable def initialIndex : ℕ :=
  (((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup).initialIndex

/-- The defining formula of `Valuation.initialIndex`. -/
theorem initialIndex_def :
    w.initialIndex K =
      (((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup).initialIndex :=
  (rfl)

section FiniteRelIndex

variable [((w.comap (algebraMap K L)).valueGroup).IsFiniteRelIndex w.valueGroup]

variable (K) in
/-- **The initial index is positive** when `[Γ_L : Γ_K]` is finite: `1 ≤ ε(Γ_L | Γ_K)`. -/
theorem initialIndex_pos : 0 < w.initialIndex K :=
  Subgroup.initialIndex_pos _

variable (K) in
/-- **The initial index is at most the ramification index**: `ε(Γ_L | Γ_K) ≤ [Γ_L : Γ_K]` when
the latter is finite. -/
theorem initialIndex_le_ramificationIdx : w.initialIndex K ≤ w.ramificationIdx K := by
  rw [initialIndex_def, ramificationIdx_def, Subgroup.relIndex]
  exact Subgroup.initialIndex_le_index _

/-- **When the initial index is the ramification index** (Cutkosky–Novacoski, Proposition 3.3).
If `[Γ_L : Γ_K]` is finite, then `ε(Γ_L | Γ_K) = [Γ_L : Γ_K]` exactly when every class of
`Γ_L / Γ_K` contains an initial value. -/
theorem initialIndex_eq_ramificationIdx_iff :
    w.initialIndex K = w.ramificationIdx K ↔ ∀ g : w.valueGroup,
      ∃ γ ∈ (((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup).initialValues,
        (QuotientGroup.mk γ : w.valueGroup ⧸
          ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) =
            QuotientGroup.mk g := by
  rw [initialIndex_def, ramificationIdx_def, Subgroup.relIndex]
  exact Subgroup.initialIndex_eq_index_iff

/-- **When the initial index is the ramification index, by covering** (Cutkosky–Novacoski,
Proposition 3.3(ii)). If `[Γ_L : Γ_K]` is finite, then `ε(Γ_L | Γ_K) = [Γ_L : Γ_K]` exactly when
there are finitely many values `γᵢ ≤ 1` of `w` such that every value `γ ≤ 1` of `w` is
`γᵢ * α` for some `i` and some value `α ≤ 1` of `K`. In additive notation,
`(Γ_L)_{≥ 0} = ⋃ᵢ (γᵢ + (Γ_K)_{≥ 0})`. -/
theorem initialIndex_eq_ramificationIdx_iff_exists_finset :
    w.initialIndex K = w.ramificationIdx K ↔
      ∃ s : Finset w.valueGroup, (∀ g ∈ s, g ≤ 1) ∧ ∀ γ : w.valueGroup, γ ≤ 1 → ∃ g ∈ s,
        ∃ α ∈ ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup,
          α ≤ 1 ∧ γ = g * α := by
  rw [initialIndex_def, ramificationIdx_def, Subgroup.relIndex]
  exact Subgroup.initialIndex_eq_index_iff_exists_finset

end FiniteRelIndex

section Torsion

variable {w}

/-- **The initial index of a densely ordered value group is `1`.** If `Γ_K` is densely ordered,
that is, has no largest element below `1` (in additive notation, no least positive element), and
`Γ_L / Γ_K` is torsion, as for an algebraic extension
(`Valuation.isMulTorsion_quotient_valueGroup`), then `ε(Γ_L | Γ_K) = 1`. -/
theorem initialIndex_eq_one_of_denselyOrdered
    [DenselyOrdered (w.comap (algebraMap K L)).valueGroup]
    (ht : IsMulTorsion (w.valueGroup ⧸
      ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup)) :
    w.initialIndex K = 1 := by
  -- `Γ_K` and `Γ_K` viewed inside `Γ_L` carry the same order.
  have : DenselyOrdered (((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) :=
    ⟨fun a b hab ↦ by
      obtain ⟨c, hac, hcb⟩ := exists_between (α := (w.comap (algebraMap K L)).valueGroup)
        (a₁ := ⟨(a : Γˣ), a.property⟩) (a₂ := ⟨(b : Γˣ), b.property⟩) hab
      exact ⟨⟨⟨c, w.valueGroup_comap_le (algebraMap K L) c.property⟩, c.property⟩, hac, hcb⟩⟩
  exact Subgroup.initialIndex_eq_one_of_denselyOrdered ht

/-- **The initial index of a cyclic value group is the ramification index.** If `Γ_K` is cyclic,
as for a discrete valuation of rank one, and `Γ_L / Γ_K` is torsion, as for an algebraic extension
(`Valuation.isMulTorsion_quotient_valueGroup`), then `ε(Γ_L | Γ_K) = [Γ_L : Γ_K]`. -/
theorem initialIndex_eq_ramificationIdx_of_isCyclic
    [IsCyclic (w.comap (algebraMap K L)).valueGroup]
    (ht : IsMulTorsion (w.valueGroup ⧸
      ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup)) :
    w.initialIndex K = w.ramificationIdx K := by
  have := isCyclic_of_surjective _
    (Subgroup.subgroupOfEquivOfLe (w.valueGroup_comap_le (algebraMap K L))).symm.surjective
  rw [initialIndex_def, ramificationIdx_def, Subgroup.relIndex]
  exact Subgroup.initialIndex_eq_index_of_isCyclic ht

end Torsion

section ValuationSubring

open IsLocalRing MonoidWithZeroHom

variable {K L Γ₀ Γ₁ : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
  (vK : Valuation K Γ₀) (vL : Valuation L Γ₁) [vK.HasExtension vL]

/-- A value `γ` of `L` lies above every element of `𝔪_K 𝒪_L` exactly when it lies above every
value `< 1` of an element of `K`. -/
private theorem forall_mem_map_maximalIdeal_lt_iff (γ : Γ₁) :
    (∀ x ∈ (maximalIdeal vK.valuationSubring).map
        (algebraMap vK.valuationSubring vL.valuationSubring), vL (x : L) < γ) ↔
      ∀ a : K, vL (algebraMap K L a) < 1 → vL (algebraMap K L a) < γ := by
  refine ⟨fun h a ha ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [HasExtension.val_map_lt_one_iff vK] at ha
    exact h _ (Ideal.mem_map_of_mem _ ((mem_maximalIdeal_iff (v := vK) (a := ⟨a, ha.le⟩)).2 ha))
  · -- `𝒪_L` is a valuation ring, so `x` is a multiple of `algebraMap a` for some `a ∈ 𝔪_K`.
    obtain ⟨a, ha, r, rfl⟩ := (Ideal.mem_map_iff_exists_dvd _).1 hx
    rw [Subring.coe_mul, map_mul, HasExtension.coe_algebraMap_valuationSubring_eq]
    exact mul_lt_of_lt_of_le_one (h a ((HasExtension.val_map_lt_one_iff vK vL a).2
      ((mem_maximalIdeal_iff (v := vK)).1 ha))) r.property

/-- **The colength of `𝔪_K 𝒪_L` counts the initial values.** For a valuation `vL` on a field `L`
extending a valuation `vK` on a field `K`, with valuation rings `𝒪_K ⊆ 𝒪_L`, the length of the
`𝒪_L`-module `𝒪_L ⧸ 𝔪_K 𝒪_L` is the number of initial values of `Γ_K` in `Γ_L`, and `⊤` when there
are infinitely many. -/
theorem length_quotient_map_maximalIdeal :
    Module.length vL.valuationSubring (vL.valuationSubring ⧸ (maximalIdeal vK.valuationSubring).map
        (algebraMap vK.valuationSubring vL.valuationSubring)) =
      (((vL.comap (algebraMap K L)).valueGroup).subgroupOf vL.valueGroup).initialValues.encard := by
  rw [length_quotient_eq_encard]
  congr 1
  ext γ
  rw [Set.mem_ofPred_eq, forall_mem_map_maximalIdeal_lt_iff, Subgroup.mem_initialValues_iff]
  refine and_congr_right fun _ ↦ ⟨fun h α hα hα1 ↦ ?_, fun h a ha ↦ ?_⟩
  · obtain ⟨a, ha⟩ := mem_valueGroup_iff.1 (Subgroup.mem_subgroupOf.1 hα)
    rw [← Subtype.coe_lt_coe, ← Units.val_lt_val] at hα1 ⊢
    have ha' : vL (algebraMap K L a) = ((α : Γ₁ˣ) : Γ₁) := by simpa using ha
    rw [← ha'] at hα1 ⊢
    exact h a (by simpa using hα1)
  · rcases eq_or_ne a 0 with rfl | ha0
    · simp
    have hv0 : vL (algebraMap K L a) ≠ 0 := by simpa using ha0
    let α : vL.valueGroup := ⟨Units.mk0 _ hv0, mem_valueGroup _ ⟨_, rfl⟩⟩
    have hαv : ((α : Γ₁ˣ) : Γ₁) = vL (algebraMap K L a) := Units.val_mk0 hv0
    have hα : α ∈ ((vL.comap (algebraMap K L)).valueGroup).subgroupOf vL.valueGroup :=
      Subgroup.mem_subgroupOf.2 (mem_valueGroup _ ⟨a, rfl⟩)
    have hα1 : α < 1 := by
      rw [← Subtype.coe_lt_coe, OneMemClass.coe_one, ← Units.val_lt_val, Units.val_one, hαv]
      exact ha
    have hαγ := h α hα hα1
    rwa [← Subtype.coe_lt_coe, ← Units.val_lt_val, hαv] at hαγ

/-- **Mathlib's ramification index at a valuation ring is the initial index.** For a valuation
`vL` on a field `L` extending a valuation `vK` on a field `K`, the ramification index
`(maximalIdeal 𝒪_L).ramificationIdx 𝒪_K` of the valuation rings, the length of `𝒪_L ⧸ 𝔪_K 𝒪_L`, is
the initial index `ε(Γ_L | Γ_K)`. It is not the ramification index `e = [Γ_L : Γ_K]` in general:
for `Γ_K = ℤ ×ₗ ℤ` and `Γ_L = ½ℤ ×ₗ ℤ`, `ε = 1 < 2 = e`. Both sides are `0` when there are
infinitely many initial values. -/
theorem initialIndex_eq_ideal_ramificationIdx :
    vL.initialIndex K =
      (maximalIdeal vL.valuationSubring).ramificationIdx vK.valuationSubring := by
  rw [TauCeti.IsLocalRing.ramificationIdx_maximalIdeal, length_quotient_map_maximalIdeal,
    initialIndex_def, Subgroup.initialIndex_def, Set.ncard_def]

end ValuationSubring

end Valuation
