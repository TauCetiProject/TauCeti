/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Field
import TauCeti.Order.Interval.Set.Inclusion
import TauCeti.Topology.Order.Interval.Basic

/-!
# Basic constructions on the unit interval

Elementary maps and membership lemmas for the unit interval `I = Set.Icc (0 : ℝ) 1` and its
open and half-open subintervals `(0, 1)` and `(0, 1]`:

* The normalized height `(r - a) / (b - a)` of a point `r ∈ [a, b]` lies in the unit interval,
  including in the degenerate case `a = b`, where Lean's convention `x / 0 = 0` makes it `0`
  (`TauCeti.sub_div_sub_mem_unitInterval`).
* The tent map `TauCeti.tent : I → I`, `t ↦ min (2 t) (2 - 2 t)`, which rises linearly from `0`
  to `1` on `[0, 1 / 2]` and falls back to `0` on `[1 / 2, 1]`, together with its real-value
  formula, continuity, and endpoint values.
* The endpoint `1` of `(0, 1]` maps to the endpoint `1` of `[0, 1]`.
* The inclusions `(0, 1] → [0, 1]` and `(0, 1) → (0, 1]` are open embeddings omitting exactly
  the endpoints `0` and `1` respectively, and a continuous map on `[0, 1]` is determined by its
  endpoint values and its values on `(0, 1)`.
* The orientation-reversing involution `t ↦ 1 - t` on `(0, 1)`, counterpart to
  `unitInterval.symmHomeomorph`.

## Main declarations

* `TauCeti.sub_div_sub_mem_unitInterval`: the normalized height `(r - a) / (b - a)` of `r ∈ [a, b]`
  lies in `unitInterval`, including when `a = b`.
* `TauCeti.tent`: the tent map `t ↦ min (2 t) (2 - 2 t)` on the unit interval.
* `TauCeti.coe_tent`, `TauCeti.continuous_tent`, `TauCeti.tent_zero`, `TauCeti.tent_one`: the
  coercion formula, continuity, and vanishing at `0` and `1` of `TauCeti.tent`.
* `TauCeti.inclusion_Ioc_Icc_one`: the endpoint `1` of `(0, 1]` maps to `1 : unitInterval`.
* `TauCeti.isOpenEmbedding_inclusion_Ioc_Icc_unitInterval`,
  `TauCeti.notMem_range_inclusion_Ioc_Icc_unitInterval_iff`: the open embedding `(0, 1] → [0, 1]`
  omits exactly `0`.
* `TauCeti.isOpenEmbedding_inclusion_Ioo_Ioc_zero_one`,
  `TauCeti.notMem_range_inclusion_Ioo_Ioc_zero_one_iff`: the open embedding `(0, 1) → (0, 1]`
  omits exactly `1`.
* `TauCeti.unitInterval_continuousMap_ext_of_eqOn_Ioo`: maps in `C(unitInterval, X)` agreeing at
  `0`, at `1` and on `(0, 1)` are equal.
* `TauCeti.iooSymmHomeomorph`, `TauCeti.coe_iooSymmHomeomorph`,
  `TauCeti.iooSymmHomeomorph_iooSymmHomeomorph`, `TauCeti.iooSymmHomeomorph_symm`,
  `TauCeti.inclusion_Ioo_Icc_iooSymmHomeomorph`: orientation-reversing involutive homeomorphism
  `t ↦ 1 - t` on `Set.Ioo (0 : ℝ) 1` and its compatibility with `unitInterval.symm`.
-/

public section

open Set Topology
open scoped unitInterval

namespace TauCeti

/-- The normalized height of `r ∈ [a, b]` lies in `[0, 1]`, also when `a = b`. -/
theorem sub_div_sub_mem_unitInterval {a b r : ℝ} (har : a ≤ r) (hrb : r ≤ b) :
    (r - a) / (b - a) ∈ unitInterval :=
  unitInterval.div_mem (sub_nonneg.mpr har) (sub_nonneg.mpr (har.trans hrb))
    (sub_le_sub_right hrb a)

/-- The tent map `t ↦ min (2 t) (2 - 2 t)` on the unit interval, which rises from `0` to `1` on
`[0, 1/2]` and falls back to `0` on `[1/2, 1]`. -/
noncomputable def tent (t : I) : I :=
  ⟨min (2 * t) (2 - 2 * t), le_min (by linarith [t.property.1]) (by linarith [t.property.2]),
    min_le_iff.2 <| (le_total (t : ℝ) (1 / 2)).imp (fun h ↦ by linarith) fun h ↦ by linarith⟩

/-- The real value of `TauCeti.tent t` is `min (2 t) (2 - 2 t)`. -/
@[simp]
theorem coe_tent (t : I) : (tent t : ℝ) = min (2 * (t : ℝ)) (2 - 2 * t) := (rfl)

/-- The tent map on the unit interval is continuous. -/
@[fun_prop]
theorem continuous_tent : Continuous tent := by
  unfold tent
  fun_prop

/-- The tent map vanishes at `0`. -/
@[simp]
theorem tent_zero : tent 0 = 0 := by
  ext
  simp

/-- The tent map vanishes at `1`. -/
@[simp]
theorem tent_one : tent 1 = 0 := by
  ext
  norm_num

/-- The endpoint `1` of `(0, 1]` maps to `1` under the canonical inclusion `(0, 1] ↪ [0, 1]`. -/
@[simp]
theorem inclusion_Ioc_Icc_one : Set.inclusion Ioc_subset_Icc_self (1 : Ioc (0 : ℝ) 1) = (1 : I) :=
  Subtype.ext Set.Ioc.coe_one

/-- The open embedding `(0, 1] → [0, 1]`. -/
theorem isOpenEmbedding_inclusion_Ioc_Icc_unitInterval :
    IsOpenEmbedding (Set.inclusion (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ I)) :=
  isOpenEmbedding_inclusion_Ioc_Icc isOpen_Ioi

/-- The open embedding `(0, 1] → [0, 1]` omits exactly the endpoint `0`. -/
theorem notMem_range_inclusion_Ioc_Icc_unitInterval_iff (t : I) :
    t ∉ range (Set.inclusion (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ I)) ↔ t = 0 := by
  rw [notMem_range_inclusion_Ioc_Icc_iff, ← Subtype.coe_inj, Icc.coe_zero]

/-- The open embedding `(0, 1) → (0, 1]`. -/
theorem isOpenEmbedding_inclusion_Ioo_Ioc_zero_one :
    IsOpenEmbedding (Set.inclusion (Ioo_subset_Ioc_self : Ioo (0 : ℝ) 1 ⊆ Ioc 0 1)) :=
  isOpenEmbedding_inclusion_Ioo_Ioc isOpen_Iio

/-- The open embedding `(0, 1) → (0, 1]` omits exactly the endpoint `1`. -/
theorem notMem_range_inclusion_Ioo_Ioc_zero_one_iff (t : Ioc (0 : ℝ) 1) :
    t ∉ range (Set.inclusion (Ioo_subset_Ioc_self : Ioo (0 : ℝ) 1 ⊆ Ioc 0 1)) ↔ t = 1 := by
  rw [notMem_range_inclusion_Ioo_Ioc_iff, ← Subtype.coe_inj, Ioc.coe_one]

/-- Two maps in `C(unitInterval, X)` are equal if they agree at `0`, at `1` and at every point of
`(0, 1)`. -/
theorem unitInterval_continuousMap_ext_of_eqOn_Ioo {X : Type*} [TopologicalSpace X]
    {g₁ g₂ : C(I, X)} (h₀ : g₁ 0 = g₂ 0) (h₁ : g₁ 1 = g₂ 1)
    (h : ∀ x : Ioo (0 : ℝ) 1, g₁ (Set.inclusion Ioo_subset_Icc_self x) =
      g₂ (Set.inclusion Ioo_subset_Icc_self x)) : g₁ = g₂ := by
  ext t
  rcases eq_or_ne t 0 with rfl | ht0
  · exact h₀
  rcases eq_or_ne t 1 with rfl | ht1
  · exact h₁
  exact h ⟨t, lt_of_le_of_ne t.property.1 (fun h => ht0 (Subtype.ext h.symm)),
    lt_of_le_of_ne t.property.2 (fun h => ht1 (Subtype.ext h))⟩

/-- Orientation-reversing homeomorphism `t ↦ 1 - t` on `(0, 1)`. -/
noncomputable def iooSymmHomeomorph : Ioo (0 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1 :=
  (affineHomeomorph (-1 : ℝ) 1 (by norm_num)).subtype fun x => by
    convert Set.Ioo.mem_iff_one_sub_mem (t := x) using 2
    simp [sub_eq_neg_add]

/-- The real value of `TauCeti.iooSymmHomeomorph x` is `1 - x`. -/
@[simp]
theorem coe_iooSymmHomeomorph (x : Ioo (0 : ℝ) 1) :
    (iooSymmHomeomorph x : ℝ) = 1 - (x : ℝ) := by
  simp [iooSymmHomeomorph, sub_eq_neg_add]

/-- `iooSymmHomeomorph` is an involution. -/
@[simp]
theorem iooSymmHomeomorph_iooSymmHomeomorph (x : Ioo (0 : ℝ) 1) :
    iooSymmHomeomorph (iooSymmHomeomorph x) = x := by
  ext
  simp

/-- `iooSymmHomeomorph` is its own inverse. -/
@[simp]
theorem iooSymmHomeomorph_symm : iooSymmHomeomorph.symm = iooSymmHomeomorph :=
  Homeomorph.ext fun x =>
    iooSymmHomeomorph.symm_apply_eq.2 (iooSymmHomeomorph_iooSymmHomeomorph x).symm

/-- `iooSymmHomeomorph` agrees with `unitInterval.symm` (`σ`) under the canonical inclusion
`(0, 1) ↪ [0, 1]`. -/
@[simp]
theorem inclusion_Ioo_Icc_iooSymmHomeomorph (x : Ioo (0 : ℝ) 1) :
    Set.inclusion Ioo_subset_Icc_self (iooSymmHomeomorph x) =
      σ (Set.inclusion Ioo_subset_Icc_self x) := by
  ext
  simp [unitInterval.coe_symm_eq]

end TauCeti
