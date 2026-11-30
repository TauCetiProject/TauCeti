/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Field
import TauCeti.Data.Set.Function

/-!
# Basic constructions on the unit interval

Elementary maps, membership lemmas, and open inclusions for `I = Set.Icc (0 : ℝ) 1`:

* The normalized height `(r - a) / (b - a)` of a point `r ∈ [a, b]` lies in the unit interval,
  including in the degenerate case `a = b`, where Lean's convention `x / 0 = 0` makes it `0`
  (`TauCeti.sub_div_sub_mem_unitInterval`).
* The tent map `TauCeti.tent : I → I`, `t ↦ min (2 t) (2 - 2 t)`, which rises linearly from `0`
  to `1` on `[0, 1 / 2]` and falls back to `0` on `[1 / 2, 1]`, together with its real-value
  formula, continuity, and endpoint values.
* `TauCeti.iocOne`, `TauCeti.inclusion_Ioc_Icc_iocOne`: endpoint `1` of `(0, 1]` and its image in
  `[0, 1]`.
* `TauCeti.iooSymmHomeomorph`, `TauCeti.coe_iooSymmHomeomorph`,
  `TauCeti.iooSymmHomeomorph_symm`, and `TauCeti.inclusion_Ioo_Icc_iooSymmHomeomorph`: the
  orientation-reversing involution `t ↦ 1 - t` on `(0, 1)`, counterpart to
  `unitInterval.symmHomeomorph`.
* `TauCeti.notMem_range_inclusion_Ioc_Icc_iff`, `TauCeti.notMem_range_inclusion_Ioo_Ioc_iff`,
  `TauCeti.isOpenEmbedding_inclusion_Ioc_Icc`, `TauCeti.isOpenEmbedding_inclusion_Ioo_Ioc`,
  `TauCeti.eq_of_eq_at_left_endpoint_of_eq_on_Ioc`, and
  `TauCeti.eq_of_eq_at_right_endpoint_of_eq_on_Ioo`: open embeddings (when `(a, ∞)` or `(-∞, b)`
  is open), omitted-endpoint characterizations, and extensionality for the canonical `Set.inclusion`
  maps `Ioo a b ↪ Ioc a b ↪ Icc a b`.

## Main declarations

* `TauCeti.sub_div_sub_mem_unitInterval`: the normalized height `(r - a) / (b - a)` of `r ∈ [a, b]`
  lies in `unitInterval`, including when `a = b`.
* `TauCeti.tent`: the tent map `t ↦ min (2 t) (2 - 2 t)` on the unit interval.
* `TauCeti.coe_tent`, `TauCeti.continuous_tent`, `TauCeti.tent_zero`, `TauCeti.tent_one`: the
  coercion formula, continuity, and vanishing at `0` and `1` of `TauCeti.tent`.
* `TauCeti.iocOne`, `TauCeti.inclusion_Ioc_Icc_iocOne`: endpoint `1` of `(0, 1]` and its image in
  `unitInterval`.
* `TauCeti.iooSymmHomeomorph`, `TauCeti.coe_iooSymmHomeomorph`,
  `TauCeti.iooSymmHomeomorph_symm`, `TauCeti.inclusion_Ioo_Icc_iooSymmHomeomorph`:
  orientation-reversing homeomorphism `t ↦ 1 - t` on `Set.Ioo (0 : ℝ) 1` and its compatibility
  with `unitInterval.symm`.
* `TauCeti.notMem_range_inclusion_Ioc_Icc_iff`, `TauCeti.notMem_range_inclusion_Ioo_Ioc_iff`,
  `TauCeti.isOpenEmbedding_inclusion_Ioc_Icc`, `TauCeti.isOpenEmbedding_inclusion_Ioo_Ioc`,
  `TauCeti.eq_of_eq_at_left_endpoint_of_eq_on_Ioc`,
  `TauCeti.eq_of_eq_at_right_endpoint_of_eq_on_Ioo`: open embeddings, omitted-endpoint
  characterizations, and extensionality for `Set.inclusion Ioc_subset_Icc_self` and
  `Set.inclusion Ioo_subset_Ioc_self`.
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

/-- The endpoint `1` of `Set.Ioc (0 : ℝ) 1`. -/
def iocOne : Ioc (0 : ℝ) 1 := ⟨1, right_mem_Ioc.mpr zero_lt_one⟩

@[simp]
theorem coe_iocOne : (iocOne : ℝ) = 1 := (rfl)

@[simp]
theorem inclusion_Ioc_Icc_iocOne : Set.inclusion Ioc_subset_Icc_self iocOne = (1 : I) :=
  Subtype.ext (by simp)

/-- Orientation-reversing homeomorphism `t ↦ 1 - t` on `(0, 1)`. -/
noncomputable def iooSymmHomeomorph : Ioo (0 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1 :=
  (affineHomeomorph (-1 : ℝ) 1 (by norm_num)).subtype fun x => by
    simp only [affineHomeomorph_apply, neg_one_mul, mem_Ioo]
    constructor <;> intro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The real value of `TauCeti.iooSymmHomeomorph x` is `1 - x`. -/
@[simp]
theorem coe_iooSymmHomeomorph (x : Ioo (0 : ℝ) 1) :
    (iooSymmHomeomorph x : ℝ) = 1 - (x : ℝ) := by
  simp [iooSymmHomeomorph, affineHomeomorph_apply]
  ring

/-- `iooSymmHomeomorph` is its own inverse. -/
@[simp]
theorem iooSymmHomeomorph_symm : iooSymmHomeomorph.symm = iooSymmHomeomorph := by
  ext x
  simp [iooSymmHomeomorph, affineHomeomorph_apply]
  ring

/-- `iooSymmHomeomorph` agrees with `unitInterval.symm` (`σ`) under the canonical inclusion
`(0, 1) ↪ [0, 1]`. -/
@[simp]
theorem inclusion_Ioo_Icc_iooSymmHomeomorph (x : Ioo (0 : ℝ) 1) :
    Set.inclusion Ioo_subset_Icc_self (iooSymmHomeomorph x) =
      σ (Set.inclusion Ioo_subset_Icc_self x) := by
  ext
  simp [unitInterval.coe_symm_eq]

/-- The canonical inclusion `Ioc a b → Icc a b` omits only points with underlying value `a`. -/
theorem notMem_range_inclusion_Ioc_Icc_iff {α : Type*} [PartialOrder α] {a b : α} (t : Icc a b) :
    t ∉ range (Set.inclusion (Ioc_subset_Icc_self : Ioc a b ⊆ Icc a b)) ↔ (t : α) = a := by
  simp only [Set.range_inclusion, mem_ofPred_eq, mem_Ioc, t.property.2, and_true]
  exact ⟨fun h => (eq_of_le_of_not_lt t.property.1 h).symm,
    fun h => by rw [h]; exact lt_irrefl a⟩

/-- The canonical inclusion `Ioo a b → Ioc a b` omits only points with underlying value `b`. -/
theorem notMem_range_inclusion_Ioo_Ioc_iff {α : Type*} [PartialOrder α] {a b : α} (t : Ioc a b) :
    t ∉ range (Set.inclusion (Ioo_subset_Ioc_self : Ioo a b ⊆ Ioc a b)) ↔ (t : α) = b := by
  simp only [Set.range_inclusion, mem_ofPred_eq, mem_Ioo, t.property.1, true_and]
  exact ⟨fun h => eq_of_le_of_not_lt t.property.2 h,
    fun h => by rw [h]; exact lt_irrefl b⟩

/-- The canonical inclusion `Ioc a b → Icc a b` is an open embedding whenever `Set.Ioi a` is
open. -/
theorem isOpenEmbedding_inclusion_Ioc_Icc {α : Type*} [TopologicalSpace α] [Preorder α]
    {a b : α} (ha : IsOpen (Ioi a)) :
    IsOpenEmbedding (Set.inclusion (Ioc_subset_Icc_self : Ioc a b ⊆ Icc a b)) :=
  Topology.IsOpenEmbedding.inclusion Ioc_subset_Icc_self <| by
    convert ha.preimage continuous_subtypeVal using 1
    ext x
    exact and_iff_left x.property.2

/-- The canonical inclusion `Ioo a b → Ioc a b` is an open embedding whenever `Set.Iio b` is
open. -/
theorem isOpenEmbedding_inclusion_Ioo_Ioc {α : Type*} [TopologicalSpace α] [Preorder α]
    {a b : α} (hb : IsOpen (Iio b)) :
    IsOpenEmbedding (Set.inclusion (Ioo_subset_Ioc_self : Ioo a b ⊆ Ioc a b)) :=
  Topology.IsOpenEmbedding.inclusion Ioo_subset_Ioc_self <| by
    convert hb.preimage continuous_subtypeVal using 1
    ext x
    exact and_iff_right x.property.1

/-- Two functions on `Icc a b` agreeing at the left endpoint `a` and on `Ioc a b` are equal. -/
theorem eq_of_eq_at_left_endpoint_of_eq_on_Ioc {α β : Type*} [PartialOrder α] {a b : α}
    {g₁ g₂ : Icc a b → β} (ha : ∀ t : Icc a b, (t : α) = a → g₁ t = g₂ t)
    (h : ∀ x : Ioc a b,
      g₁ (Set.inclusion Ioc_subset_Icc_self x) = g₂ (Set.inclusion Ioc_subset_Icc_self x)) :
    g₁ = g₂ :=
  Function.eq_of_comp_eq_of_eqOn_compl (Set.inclusion Ioc_subset_Icc_self) (funext h)
    fun t ht => ha t ((notMem_range_inclusion_Ioc_Icc_iff t).mp ht)

/-- Two functions on `Ioc a b` agreeing at the right endpoint `b` and on `Ioo a b` are equal. -/
theorem eq_of_eq_at_right_endpoint_of_eq_on_Ioo {α β : Type*} [PartialOrder α] {a b : α}
    {g₁ g₂ : Ioc a b → β} (hb : ∀ t : Ioc a b, (t : α) = b → g₁ t = g₂ t)
    (h : ∀ x : Ioo a b,
      g₁ (Set.inclusion Ioo_subset_Ioc_self x) = g₂ (Set.inclusion Ioo_subset_Ioc_self x)) :
    g₁ = g₂ :=
  Function.eq_of_comp_eq_of_eqOn_compl (Set.inclusion Ioo_subset_Ioc_self) (funext h)
    fun t ht => hb t ((notMem_range_inclusion_Ioo_Ioc_iff t).mp ht)

end TauCeti
