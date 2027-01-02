/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Data.Real.Supremum
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# Infima of a lower semicontinuous function over a compact factor

A lower semicontinuous function on a nonempty compact space attains its infimum, and the partial
infimum `y ↦ ⨅ x, f (x, y)` of a jointly lower semicontinuous function over a compact first factor
is again lower semicontinuous.

The first statement is recorded as an equation for the infimum rather than as `IsMinOn`, the form
in which an infimum is rewritten to a value of `f`; attainment is also what turns a strict lower
bound valid at every point of the compact factor into a strict lower bound for the infimum itself.
Only lower semicontinuity of `f` is used, so no continuity, metrizability or countability
hypothesis appears. The order `β` carries no topology of its own and need only be conditionally
complete, so real-valued functions are covered as well as extended-real ones.

Mathlib has `LowerSemicontinuousOn.exists_isMinOn`, the extreme value theorem for lower
semicontinuous functions, but nothing about infima over a compact factor of a product: its
semicontinuity operations combine functions on a fixed domain, and the corresponding
`lowerSemicontinuous_iInf` is false without compactness: arbitrary infima do not preserve lower
semicontinuity. What an infimum does preserve is upper semicontinuity, of upper semicontinuous
and in particular of continuous functions, which is `upperSemicontinuous_iInf`.

## Main results

* `LowerSemicontinuous.exists_iInf_eq`: on a nonempty compact space, a lower
  semicontinuous function attains its infimum.
* `LowerSemicontinuous.lt_ciInf_iff`: on a nonempty compact space, a strict lower bound holds for
  the infimum of a lower semicontinuous function if and only if it holds pointwise.
* `UpperSemicontinuousOn.le_iSup_of_mem`, `UpperSemicontinuousOn.exists_mem_eq_iSup`: the values
  of an upper semicontinuous function on a compact set `K` are at most its supremum `⨆ t : K, g t`,
  which is attained if `K` is nonempty.
* `LowerSemicontinuous.iInf_of_compactSpace`: the partial infimum of a jointly lower
  semicontinuous function over a compact first factor is lower semicontinuous.
* `Continuous.iInf_of_compactSpace`, `Continuous.iSup_of_compactSpace`: the partial infimum and
  supremum of a jointly continuous function over a compact first factor are continuous.
* `Continuous.iInf_apply_of_compactSpace`, `Continuous.iSup_apply_of_compactSpace`: the same for a
  curried function `f : Y → X → β`, as `y ↦ ⨅ x, f y x` and `y ↦ ⨆ x, f y x`.
* `Continuous.iInf_sub_of_compactSpace`: for a jointly continuous real function `c` with a compact
  first factor, `y ↦ ⨅ x, (c (x, y) - φ x)` is continuous for every real function `φ`, continuous
  or not.
* `Continuous.bddAbove_range_of_compactSpace`, `Continuous.le_ciSup_of_compactSpace`: a continuous
  function `g` on a compact space is bounded above, so `g x ≤ ⨆ x', g x'`.
* `TauCeti.exists_continuous_pos_le_smul_eq`: for a continuous action of a compact group, a
  positive continuous real function bounds a positive continuous function constant on the orbits;
  the witness constructed is its infimum `y ↦ ⨅ k, r (k • y)` over each orbit.
-/

public section

open Set

variable {X Y β : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ConditionallyCompleteLinearOrder β]

namespace UpperSemicontinuousOn

variable {K : Set X} {g : X → β}

/-- The values of an upper semicontinuous function on a compact set are at most its supremum. -/
theorem le_iSup_of_mem (hg : UpperSemicontinuousOn g K) (hK : IsCompact K) {t : X} (ht : t ∈ K) :
    g t ≤ ⨆ s : K, g s :=
  have : Nonempty β := ⟨g t⟩
  le_ciSup_set (hg.bddAbove_of_isCompact hK) ht

/-- An upper semicontinuous function on a nonempty compact set attains its supremum. -/
theorem exists_mem_eq_iSup (hg : UpperSemicontinuousOn g K) (hK : IsCompact K)
    (hne : K.Nonempty) : ∃ t ∈ K, g t = ⨆ s : K, g s := by
  obtain ⟨t, ht, hmax⟩ := hg.exists_isMaxOn hne hK
  exact ⟨t, ht, (hmax.iSup_eq ht).symm⟩

end UpperSemicontinuousOn

namespace LowerSemicontinuous

/-- A lower semicontinuous function on a nonempty compact space attains its infimum. -/
theorem exists_iInf_eq [CompactSpace X] [Nonempty X] {f : X → β}
    (hf : LowerSemicontinuous f) : ∃ x₀, ⨅ x, f x = f x₀ := by
  obtain ⟨x₀, -, hx₀⟩ :=
    (hf.lowerSemicontinuousOn univ).exists_isMinOn univ_nonempty isCompact_univ
  exact ⟨x₀, (Equiv.Set.univ X).iInf_comp.symm.trans (hx₀.iInf_eq (mem_univ x₀))⟩

/-- On a nonempty compact space, a strict lower bound holds for the infimum of a lower
semicontinuous function if and only if it holds at every point. -/
theorem lt_ciInf_iff [CompactSpace X] [Nonempty X] {f : X → β}
    (hf : LowerSemicontinuous f) {b : β} :
    b < ⨅ x, f x ↔ ∀ x, b < f x := by
  have : Nonempty β := ⟨b⟩
  have hbdd : BddBelow (range f) :=
    image_univ ▸ (hf.lowerSemicontinuousOn univ).bddBelow_of_isCompact isCompact_univ
  refine ⟨fun hb x => hb.trans_le (ciInf_le hbdd x), fun hb => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hf.exists_iInf_eq
  exact hx₀.symm ▸ hb x₀

/-- The infimum of a jointly lower semicontinuous function over a compact first factor is a lower
semicontinuous function of the second variable.

Compactness is what makes this true: an arbitrary infimum of lower semicontinuous functions need
not be lower semicontinuous. -/
theorem iInf_of_compactSpace [CompactSpace X] {f : X × Y → β}
    (hf : LowerSemicontinuous f) : LowerSemicontinuous fun y => ⨅ x, f (x, y) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simpa only [iInf_of_isEmpty] using lowerSemicontinuous_const
  intro y₀ b hb
  -- `f` is bounded below on the compact slice `X × {y₀}`, so its infimum there bounds it.
  have : Nonempty β := ⟨b⟩
  have hbdd : BddBelow (range fun x => f (x, y₀)) :=
    image_univ ▸ ((hf.comp (Continuous.prodMk_left y₀)).lowerSemicontinuousOn
      univ).bddBelow_of_isCompact isCompact_univ
  -- Hence the strict lower bound `b` holds on the whole compact slice.
  have hsub : (univ : Set X) ×ˢ ({y₀} : Set Y) ⊆ f ⁻¹' Ioi b := by
    rintro ⟨x, y⟩ ⟨-, rfl : y = y₀⟩
    exact hb.trans_le (ciInf_le hbdd x)
  obtain ⟨u, v, -, hv, hu, hy₀v, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hf.isOpen_preimage b) hsub
  refine Filter.eventually_of_mem (hv.mem_nhds (hy₀v rfl)) fun y hy => ?_
  -- The bound holds at every point of the slice over `y`, and the infimum there is attained.
  obtain ⟨x₀, hx₀⟩ := (hf.comp (Continuous.prodMk_left y)).exists_iInf_eq
  exact (huv ⟨hu (mem_univ x₀), hy⟩).trans_le hx₀.ge

end LowerSemicontinuous

/-- The infimum of a jointly continuous function over a compact first factor is a continuous
function of the second variable. -/
theorem Continuous.iInf_of_compactSpace [CompactSpace X] [TopologicalSpace β] [OrderTopology β]
    {f : X × Y → β} (hf : Continuous f) :
    Continuous fun y => ⨅ x, f (x, y) := by
  simpa only [image_univ, sInf_range] using
    isCompact_univ.continuous_sInf (f := fun y x => f (x, y)) (hf.comp continuous_swap)

/-- The supremum of a jointly continuous function over a compact first factor is a continuous
function of the second variable. -/
theorem Continuous.iSup_of_compactSpace [CompactSpace X] [TopologicalSpace β] [OrderTopology β]
    {f : X × Y → β} (hf : Continuous f) :
    Continuous fun y => ⨆ x, f (x, y) :=
  Continuous.iInf_of_compactSpace (β := βᵒᵈ) hf

namespace Continuous

variable [CompactSpace X] [TopologicalSpace β] [OrderTopology β] {f : Y → X → β}

/-- The infimum `y ↦ ⨅ x, f y x` of a jointly continuous curried function over a compact factor is
continuous; this is `Continuous.iInf_of_compactSpace` for `f : Y → X → β`. -/
theorem iInf_apply_of_compactSpace (hf : Continuous (Function.uncurry f)) :
    Continuous fun y => ⨅ x, f y x :=
  Continuous.iInf_of_compactSpace (hf.comp continuous_swap)

/-- The supremum `y ↦ ⨆ x, f y x` of a jointly continuous curried function over a compact factor is
continuous; this is `Continuous.iSup_of_compactSpace` for `f : Y → X → β`. -/
theorem iSup_apply_of_compactSpace (hf : Continuous (Function.uncurry f)) :
    Continuous fun y => ⨆ x, f y x :=
  Continuous.iSup_of_compactSpace (hf.comp continuous_swap)

/-- If a real function `c` on a product with compact first factor is jointly continuous, then
`y ↦ ⨅ x, (c (x, y) - φ x)` is continuous for every `φ`. No continuity of `φ` is needed: the
sections `c (·, y)` and `c (·, y')` are uniformly close for `y'` near `y`, and subtracting `φ` from
both does not change their distance.

The infima are taken in `ℝ`, where an unbounded infimum takes the junk value `0`. -/
theorem iInf_sub_of_compactSpace {c : X × Y → ℝ} {φ : X → ℝ} (hc : Continuous c) :
    Continuous fun y ↦ ⨅ x, (c (x, y) - φ x) :=
  (Metric.equicontinuous_of_forall_dist_le (L := 1) (hc.comp continuous_swap)
    (F := fun (_ : Unit) y ↦ ⨅ x, (c (x, y) - φ x)) fun y y' δ hδ h _ ↦ by
      simp only [Real.dist_eq, Function.comp_apply, Prod.swap_prod_mk] at h
      rw [Real.dist_eq, one_mul]
      exact Real.abs_iInf_sub_iInf_le_of_abs_le hδ fun x ↦ by
        simpa only [sub_sub_sub_cancel_right] using h x).continuous ()

end Continuous

/-- A continuous function on a compact space, with values in a nonempty linear order whose closed
intervals `Ici a` are closed, is bounded above. -/
theorem Continuous.bddAbove_range_of_compactSpace [CompactSpace X] {γ : Type*} [LinearOrder γ]
    [TopologicalSpace γ] [ClosedIciTopology γ] [Nonempty γ] {g : X → γ} (hg : Continuous g) :
    BddAbove (range g) :=
  (isCompact_range hg).bddAbove

/-- A continuous function `g` on a compact space satisfies `g x ≤ ⨆ x', g x'`. -/
theorem Continuous.le_ciSup_of_compactSpace [CompactSpace X] [TopologicalSpace β]
    [ClosedIciTopology β] {g : X → β} (hg : Continuous g) (x : X) : g x ≤ ⨆ x', g x' :=
  le_ciSup hg.bddAbove_range_of_compactSpace x

namespace TauCeti

variable (K : Type*) [Group K] [TopologicalSpace K] [CompactSpace K] [MulAction K Y]
  [ContinuousSMul K Y]

/-- **Orbit infima.** For a continuous action of a compact group `K` on `Y`, every positive
continuous function `r` on `Y` bounds from above a positive continuous function constant on the
orbits of `K`. The witness constructed is the infimum over each orbit, `y ↦ ⨅ k, r (k • y)`. -/
theorem exists_continuous_pos_le_smul_eq {r : Y → ℝ} (hr : Continuous r) (hpos : ∀ y, 0 < r y) :
    ∃ r' : Y → ℝ, Continuous r' ∧ (∀ y, 0 < r' y) ∧ (∀ y, r' y ≤ r y) ∧
      ∀ (k : K) y, r' (k • y) = r' y := by
  have hc (y : Y) : Continuous fun k : K ↦ r (k • y) :=
    hr.comp (continuous_id.smul continuous_const)
  refine ⟨fun y ↦ ⨅ k : K, r (k • y), Continuous.iInf_apply_of_compactSpace
    (f := fun y (k : K) ↦ r (k • y)) (hr.comp (continuous_snd.smul continuous_fst)),
    fun y ↦ ?_, fun y ↦ ?_, fun k y ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (hc y).lowerSemicontinuous.exists_iInf_eq
    exact (hpos _).trans_eq hk.symm
  · simpa only [one_smul] using ciInf_le (isCompact_range (hc y)).bddBelow 1
  · -- Translating by `k` permutes the orbit.
    simp only [smul_smul]
    exact (Equiv.mulRight k).iInf_comp (g := fun k' ↦ r (k' • y))

end TauCeti
