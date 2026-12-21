/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Ramification.Idx
public import TauCeti.Algebra.Order.Group.InitialIndex
public import Mathlib.Algebra.Group.Subgroup.Order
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
For a finite extension of valued fields with valuation rings `V ⊆ W`, it is the initial index, not
the ramification index, that Cutkosky and Novacoski identify with the length of `W / 𝔪_V W`.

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

end Valuation
