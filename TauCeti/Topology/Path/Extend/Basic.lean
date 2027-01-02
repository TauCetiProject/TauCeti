/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Path
import TauCeti.Algebra.Order.Floor.Ring

/-!
# Properties along extended paths

Pointwise properties can be transferred between a path on `unitInterval` and its constant
endpoint extension on all of `ℝ`. This lets statements about the extended curve use properties
established on the original path. For the corresponding range equality, see `Path.extend_range`;
on the open interval `Ioo 0 1` the extended path has the same image as the path
(`Path.image_extend_Ioo`). Away from the joining parameter, a concatenation locally agrees with its
rescaled component, and at the rescaled parameters `t / 2` and `(1 + t) / 2` it takes the values of
its two components.
A loop read at the fractional part of the time agrees with the loop on `[0, 1]`, which identifies
the limits of a family that is `1`-periodic in the time with the loop it converges to on `[0, 1]`.
-/

public section

open Set
open scoped Topology

/-- A property holds everywhere along an extended path exactly when it holds along the path. -/
theorem Path.forall_extend_iff {E : Type*} [TopologicalSpace E] {p q : E} (γ : Path p q)
    {P : E → Prop} : (∀ t : ℝ, P (γ.extend t)) ↔ ∀ t, P (γ t) := by
  rw [← Set.forall_mem_range, γ.extend_range, Set.forall_mem_range]

/-- On the open interval `Ioo 0 1`, an extended path has the same image as the path. -/
theorem Path.image_extend_Ioo {E : Type*} [TopologicalSpace E] {p q : E} (γ : Path p q) :
    γ.extend '' Ioo 0 1 = γ '' Ioo 0 1 := by
  conv_rhs => rw [← γ.extend_comp_subtype_val]
  rw [image_comp, Set.image_subtypeVal_Ioo]
  rfl

/-- Below the joining parameter, an extended concatenation locally equals its first piece. -/
theorem Path.eventuallyEq_extend_trans_of_lt_half {E : Type*} [TopologicalSpace E] {p q r : E}
    (γ : Path p q) (δ : Path q r) {t : ℝ} (ht : t < 1 / 2) :
    (γ.trans δ).extend =ᶠ[𝓝 t] fun x ↦ γ.extend (2 * x) := by
  filter_upwards [Iic_mem_nhds ht] with x hx
  exact γ.extend_trans_of_le_half δ hx

/-- Above the joining parameter, an extended concatenation locally equals its second piece. -/
theorem Path.eventuallyEq_extend_trans_of_half_lt {E : Type*} [TopologicalSpace E] {p q r : E}
    (γ : Path p q) (δ : Path q r) {t : ℝ} (ht : 1 / 2 < t) :
    (γ.trans δ).extend =ᶠ[𝓝 t] fun x ↦ δ.extend (2 * x - 1) := by
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact γ.extend_trans_of_half_le δ hx.le

/-- At the parameter `t / 2`, an extended concatenation takes the value of its first piece at
`t`. -/
theorem Path.extend_trans_div_two {E : Type*} [TopologicalSpace E] {p q r : E} (γ : Path p q)
    (δ : Path q r) (t : unitInterval) : (γ.trans δ).extend ((t : ℝ) / 2) = γ t := by
  rw [γ.extend_trans_of_le_half δ (by linarith [t.property.2]), mul_div_cancel₀ _ two_ne_zero,
    γ.extend_extends']

/-- At the parameter `(1 + t) / 2`, an extended concatenation takes the value of its second piece
at `t`. -/
theorem Path.extend_trans_one_add_div_two {E : Type*} [TopologicalSpace E] {p q r : E}
    (γ : Path p q) (δ : Path q r) (t : unitInterval) :
    (γ.trans δ).extend ((1 + t : ℝ) / 2) = δ t := by
  rw [γ.extend_trans_of_half_le δ (by linarith [t.property.1]), mul_div_cancel₀ _ two_ne_zero,
    add_sub_cancel_left, δ.extend_extends']

/-- A loop read at the fractional part of the time agrees with the loop on `[0, 1]`: the two
readings agree on `[0, 1)`, and at `1` both are the base point. -/
theorem Path.extend_fract {E : Type*} [TopologicalSpace E] {x : E} (γ : Path x x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : γ.extend (Int.fract t) = γ.extend t := by
  rcases ht.2.lt_or_eq with h | rfl
  · rw [Int.fract_eq_self.2 ⟨ht.1, h⟩]
  · simp

/-- **Limits of a periodic family at the fractional part of the time.** Let `f` be a map of the
plane, `1`-periodic in its second variable, whose values converge to `γ t`, for a loop `γ`, as its
first variable tends along a filter `l` and its second to `t`, for each `t ∈ [0, 1]`. Then along
every `g` tending to `l`, the values `f (g a, t)` converge for every real `t`, to the loop at the
fractional part of `t`. -/
theorem Path.tendsto_apply_extend_fract {E α : Type*} [TopologicalSpace E] {x : E}
    (γ : Path x x) {f : ℝ × ℝ → E} (hf : ∀ s t, f (s, t + 1) = f (s, t)) {l : Filter ℝ}
    (hγ : ∀ t : unitInterval, Filter.Tendsto f (l ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) {l' : Filter α}
    {g : α → ℝ} (hg : Filter.Tendsto g l' l) (t : ℝ) :
    Filter.Tendsto (fun a ↦ f (g a, t)) l' (𝓝 (γ.extend (Int.fract t))) := by
  have h : (fun a ↦ f (g a, t)) = fun a ↦ f (g a, Int.fract t) := funext fun a ↦
    (Function.Periodic.apply_fract (f := fun t ↦ f (g a, t)) (fun t ↦ hf (g a) t) t).symm
  rw [h, γ.extend_apply (unitInterval.fract_mem t)]
  exact (hγ ⟨_, unitInterval.fract_mem t⟩).comp (hg.prodMk tendsto_const_nhds)
