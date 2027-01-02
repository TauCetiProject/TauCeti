/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.GroupTheory.Index.Sup.Basic
public import TauCeti.Topology.Algebra.Group.Filtration.Equiv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue

/-!
# Herbrand functions of a subgroup of a filtered group

Let `F` be a filtration of a group `G` and `H` a subgroup such that every `G(t)·H` has finite
index. This holds when `H` has finite index, for instance for an open subgroup of a compact group,
but also for the closed subgroup `G_L` of `G_K` attached to an infinite arithmetically profinite
extension `L/K` of local fields. The subgroup `G(t)·H` is `F t ⊔ H`, because the step is normal.
Its index `[G : G(t)·H]` increases with `t`, from `f_H = [G : G(0)·H]` at `t = 0`, and is at most
`[G : H]` when that is finite. The **Herbrand function** of `H` is

`ψ_H(u) = u` for `u ≤ 0`, and `ψ_H(u) = (1/f_H) ∫_0^u [G : G(t)·H] dt` for `u ≥ 0`.

On the absolute Galois group of a local field `K` with its upper filtration, and `H = G_L` for a
finite separable extension `L/K`, the index `f_H` is the residue degree of `L/K` and `ψ_H` is
Serre's function `ψ_{L/K}`, which converts the upper numbering of `G_K` into that of `G_L`. For
`L/K` infinite arithmetically profinite, `ψ_{G_L}` is Wintenberger's `ψ_{L/K}`. Here `ψ_H` is
attached to an abstract filtered group, which is what the restriction of a filtration to an open
subgroup and its compatibility with filtered isomorphisms need.

The integrand is at least `f_H` on `[0, ∞)`, so `ψ_H` has slope at least `1`, and since
`ψ_H(u) = u` for `u ≤ 0` and `ψ_H(u) ≥ u` for `u ≥ 0`, it is a strictly increasing bijection of
`ℝ`, an order automorphism whose inverse is `φ_H`. On `(-∞, u]` the function `ψ_H` sees `H` only
through `G(u)·H`: it agrees there with `ψ_{H'}` for every `H ≤ H' ≤ G(u)·H`, for instance with
`ψ_{G(u)·H}`, of finite index. So `ψ_H` is Lipschitz on `(-∞, u]` with constant
`[G : G(u)·H] / f_H`, and globally with constant `[G : H] / f_H` when `H` has finite index. On an
interval where the index `[G : G(t)·H]` is constant, `ψ_H` is affine. The function `ψ_H` depends
only on the indices `[G : G(t)·H]` for `t ≥ 0`, so a continuous isomorphism that preserves the
steps of index `t ≥ 0` and carries `H` onto `H'` identifies `ψ_H` with `ψ_{H'}`.

## Main definitions

* `TauCeti.GroupFiltration.herbrandPsi`: the Herbrand function `ψ_H` of a subgroup `H`.
* `TauCeti.GroupFiltration.herbrandPsiOrderIso`: `ψ_H` as an order automorphism of `ℝ` when every
  `G(t)·H` has finite index; its inverse is `φ_H`.

## Main results

* `TauCeti.GroupFiltration.eqOn_herbrandPsi_of_index_eq`,
  `TauCeti.GroupFiltration.eqOn_herbrandPsi_of_le_of_le_sup`: `ψ_H` on `(-∞, u]` depends only on
  the indices `[G : G(t)·H]` for `0 ≤ t ≤ u`, so it is unchanged by enlarging `H` inside `G(u)·H`.
* `TauCeti.GroupFiltration.sub_le_herbrandPsi_sub`,
  `TauCeti.GroupFiltration.herbrandPsi_sub_le`: the slope of `ψ_H` is at least `1`, and at most
  `[G : H] / f_H` when `H` has finite index.
* `TauCeti.GroupFiltration.strictMono_herbrandPsi`,
  `TauCeti.GroupFiltration.continuous_herbrandPsi`,
  `TauCeti.GroupFiltration.surjective_herbrandPsi`: `ψ_H` is a strictly increasing continuous
  bijection of `ℝ` when every `G(t)·H` has finite index; it maps `[0, ∞)` onto itself
  (`TauCeti.GroupFiltration.image_herbrandPsi_Ici_zero`).
* `TauCeti.GroupFiltration.lipschitzOnWith_herbrandPsi`,
  `TauCeti.GroupFiltration.lipschitzWith_herbrandPsi`: `ψ_H` is Lipschitz on `(-∞, u]` with
  constant `[G : G(u)·H] / f_H`, and Lipschitz with constant `[G : H] / f_H` for `H` of finite
  index.
* `TauCeti.GroupFiltration.herbrandPsi_sub_herbrandPsi_of_forall_eq`: `ψ_H` is affine where the
  index `[G : G(t)·H]` is constant.
* `TauCeti.GroupFiltration.hasDerivAt_herbrandPsi`: at `t ≥ 0` where the index does not jump,
  `ψ_H` has derivative `[G : G(t)·H] / f_H`.
* `TauCeti.GroupFiltration.herbrandPsi_eq_id`: `ψ_H` is the identity when `[G : G(t)·H] = f_H`
  for every `t ≥ 0`; in particular `ψ_G` is the identity (`herbrandPsi_top`). The same holds for
  the order automorphism (`herbrandPsiOrderIso_eq_refl`, `herbrandPsiOrderIso_top`).
* `TauCeti.GroupFiltration.herbrandPsi_of_forall_lt_sup_eq_top`: `ψ_H(u) = u` when `G(t)·H` is the
  whole group for every `t < u`.
* `TauCeti.GroupFiltration.herbrandPsi_congr`: `ψ_H` depends only on the indices
  `[G : G(t)·H]`, `t ≥ 0`.
* `TauCeti.IsFiltered.herbrandPsi_eq`: an isomorphism filtered on `[0, ∞)` and carrying `H` onto
  `H'` satisfies `ψ_{H'} = ψ_H`, also as order automorphisms (`IsFiltered.herbrandPsiOrderIso_eq`).

## References

* J.-P. Serre, *Local Fields*, GTM 67, Chapter IV, §3.
* J.-P. Wintenberger, *Le corps des normes de certaines extensions infinies de corps locaux;
  applications*, Ann. Sci. ÉNS (4) **16** (1983), 59–89, §1.2.
* S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local fields*,
  J. London Math. Soc. (2) **112** (2025), e70402, §2.
-/

public section

open MeasureTheory intervalIntegral Filter Set

namespace TauCeti

variable {G G' : Type*} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

namespace GroupFiltration

variable (F : GroupFiltration G) (H : Subgroup G)

/-- The **Herbrand function** `ψ_H` of a subgroup `H` for a filtration `F`: `ψ_H(u) = u` for
`u ≤ 0`, and `ψ_H(u) = (1/f_H) ∫_0^u [G : G(t)·H] dt` for `u ≥ 0`, where `f_H = [G : G(0)·H]`.
The step being normal, `F t ⊔ H` is the product `G(t)·H`. When every `G(t)·H` has finite index it
is an order automorphism of `ℝ`, `herbrandPsiOrderIso`. -/
noncomputable def herbrandPsi (u : ℝ) : ℝ :=
  if u ≤ 0 then u else (∫ t in (0 : ℝ)..u, ((F t ⊔ H).index : ℝ)) / (F 0 ⊔ H).index

variable {F H}

/-- The Herbrand function is the identity on `(-∞, 0]`. -/
@[simp]
theorem herbrandPsi_of_nonpos {u : ℝ} (hu : u ≤ 0) : F.herbrandPsi H u = u := by
  simp [herbrandPsi, hu]

/-- The integral formula for the Herbrand function on `[0, ∞)`. -/
theorem herbrandPsi_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    F.herbrandPsi H u = (∫ t in (0 : ℝ)..u, ((F t ⊔ H).index : ℝ)) / (F 0 ⊔ H).index := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [herbrandPsi]
  · simp [herbrandPsi, hu.not_ge]

/-- The Herbrand function vanishes at `0`. -/
theorem herbrandPsi_zero : F.herbrandPsi H 0 = 0 :=
  herbrandPsi_of_nonpos le_rfl

/-- **`ψ_H` on `(-∞, u]` depends only on the indices `[G : G(t)·H]` for `0 ≤ t ≤ u`**: two
filtrations, on possibly different groups, with subgroups of equal indices
`[G : G(t)·H] = [G' : G'(t)·H']` for `0 ≤ t ≤ u` have Herbrand functions agreeing on
`(-∞, u]`. -/
theorem eqOn_herbrandPsi_of_index_eq {F' : GroupFiltration G'} {H' : Subgroup G'} {u : ℝ}
    (h : ∀ t, 0 ≤ t → t ≤ u → (F t ⊔ H).index = (F' t ⊔ H').index) :
    EqOn (F.herbrandPsi H) (F'.herbrandPsi H') (Iic u) := by
  intro v hv
  rw [mem_Iic] at hv
  rcases le_total v 0 with hv0 | hv0
  · rw [herbrandPsi_of_nonpos hv0, herbrandPsi_of_nonpos hv0]
  · rw [herbrandPsi_of_nonneg hv0, herbrandPsi_of_nonneg hv0, h 0 le_rfl (hv0.trans hv)]
    congr 1
    refine integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hv0] at ht
    simp only [h t ht.1 (ht.2.trans hv)]

/-- **`ψ_H` depends only on the indices `[G : G(t)·H]` for `t ≥ 0`**: two filtrations, on possibly
different groups, with subgroups of equal indices `[G : G(t)·H] = [G' : G'(t)·H']` for every
`t ≥ 0` have the same Herbrand function. -/
theorem herbrandPsi_congr {F' : GroupFiltration G'} {H' : Subgroup G'}
    (h : ∀ t, 0 ≤ t → (F t ⊔ H).index = (F' t ⊔ H').index) :
    F.herbrandPsi H = F'.herbrandPsi H' := by
  ext u
  exact eqOn_herbrandPsi_of_index_eq (u := u) (fun t ht _ ↦ h t ht) self_mem_Iic

/-- **`ψ_H` on `(-∞, u]` sees `H` only up to `G(u)`**: if `H ≤ H' ≤ G(u)·H`, then
`G(t)·H' = G(t)·H` for every `t ≤ u`, so `ψ_{H'} = ψ_H` on `(-∞, u]`. In particular `ψ_H` agrees
on `(-∞, u]` with `ψ_{G(u)·H}`, and `G(u)·H` can have finite index when `H` does not. -/
theorem eqOn_herbrandPsi_of_le_of_le_sup {H' : Subgroup G} {u : ℝ} (h₁ : H ≤ H')
    (h₂ : H' ≤ F u ⊔ H) : EqOn (F.herbrandPsi H') (F.herbrandPsi H) (Iic u) :=
  eqOn_herbrandPsi_of_index_eq fun t _ htu ↦ by
    rw [le_antisymm (sup_le le_sup_left (h₂.trans (sup_le_sup_right (F.antitone htu) H)))
      (sup_le_sup_left h₁ _)]

section FiniteIndexSup

/-! ### Subgroups `H` with every `G(t)·H` of finite index

This covers subgroups of finite index, through `Subgroup.finiteIndex_sup_right`, but also closed
subgroups of infinite index, such as `G_L` for an infinite extension `L/K` of local fields all of
whose `G_K(t)·G_L` are open. -/

variable [∀ t, (F t ⊔ H).FiniteIndex]

/-- The index `[G : G(t)·H]` increases with `t`. -/
theorem monotone_index_sup : Monotone fun t ↦ (F t ⊔ H).index := fun _ _ hst ↦
  Subgroup.index_antitone (sup_le_sup_right (F.antitone hst) H)

private theorem intervalIntegrable_index_sup (a b : ℝ) :
    IntervalIntegrable (fun t ↦ ((F t ⊔ H).index : ℝ)) volume a b :=
  (Nat.mono_cast.comp monotone_index_sup).intervalIntegrable

private theorem index_sup_pos (t : ℝ) : (0 : ℝ) < (F t ⊔ H).index := by
  exact_mod_cast Subgroup.index_pos

/-- The increment of `ψ_H` over an interval in `[0, ∞)` is `(1/f_H) ∫ [G : G(t)·H] dt`. -/
theorem herbrandPsi_sub_herbrandPsi {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    F.herbrandPsi H b - F.herbrandPsi H a =
      (∫ t in a..b, ((F t ⊔ H).index : ℝ)) / (F 0 ⊔ H).index := by
  rw [herbrandPsi_of_nonneg hb, herbrandPsi_of_nonneg ha, ← sub_div,
    integral_interval_sub_left (intervalIntegrable_index_sup 0 b)
      (intervalIntegrable_index_sup 0 a)]

/-- **`ψ_H` is affine where the index is constant**: if `[G : G(t)·H] = n` for `a < t ≤ b`, with
`0 ≤ a ≤ b`, then `ψ_H` has slope `n / f_H` on `[a, b]`. -/
theorem herbrandPsi_sub_herbrandPsi_of_forall_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {n : ℕ}
    (h : ∀ t, a < t → t ≤ b → (F t ⊔ H).index = n) :
    F.herbrandPsi H b - F.herbrandPsi H a = (b - a) * (n / (F 0 ⊔ H).index) := by
  have hint : ∫ t in a..b, ((F t ⊔ H).index : ℝ) = ∫ _ in a..b, (n : ℝ) := by
    refine integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le hab] at ht
    simp [h t ht.1 ht.2]
  rw [herbrandPsi_sub_herbrandPsi ha (ha.trans hab), hint, intervalIntegral.integral_const,
    smul_eq_mul, mul_div_assoc]

private theorem sub_le_herbrandPsi_sub_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b - a ≤ F.herbrandPsi H b - F.herbrandPsi H a := by
  have hint : (b - a) * (F 0 ⊔ H).index ≤ ∫ t in a..b, ((F t ⊔ H).index : ℝ) :=
    calc (b - a) * ((F 0 ⊔ H).index : ℝ) = ∫ _ in a..b, ((F 0 ⊔ H).index : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ t in a..b, ((F t ⊔ H).index : ℝ) :=
          integral_mono_on hab intervalIntegrable_const (intervalIntegrable_index_sup a b)
            fun t ht ↦ by exact_mod_cast monotone_index_sup (ha.trans ht.1)
  rw [herbrandPsi_sub_herbrandPsi ha (ha.trans hab), le_div_iff₀ (index_sup_pos 0)]
  exact hint

/-- **The slope of `ψ_H` is at least `1`.** -/
theorem sub_le_herbrandPsi_sub {a b : ℝ} (hab : a ≤ b) :
    b - a ≤ F.herbrandPsi H b - F.herbrandPsi H a := by
  rcases le_total 0 a with ha | ha
  · exact sub_le_herbrandPsi_sub_of_nonneg ha hab
  rcases le_total b 0 with hb | hb
  · rw [herbrandPsi_of_nonpos ha, herbrandPsi_of_nonpos hb]
  · have h := sub_le_herbrandPsi_sub_of_nonneg (F := F) (H := H) le_rfl hb
    rw [herbrandPsi_zero, sub_zero, sub_zero] at h
    rw [herbrandPsi_of_nonpos ha]
    linarith

/-- `ψ_H(u) ≥ u` for `u ≥ 0`. -/
theorem le_herbrandPsi {u : ℝ} (hu : 0 ≤ u) : u ≤ F.herbrandPsi H u := by
  simpa [herbrandPsi_zero] using sub_le_herbrandPsi_sub (F := F) (H := H) hu

/-- **`ψ_H` is strictly increasing** when every `G(t)·H` has finite index. -/
theorem strictMono_herbrandPsi : StrictMono (F.herbrandPsi H) := fun a b hab ↦ by
  linarith [sub_le_herbrandPsi_sub (F := F) (H := H) hab.le]

/-- **`ψ_H` is the identity when the index is constant**: if `[G : G(t)·H] = f_H` for every
`t ≥ 0`, as for an unramified extension of local fields, then `ψ_H = id`. -/
theorem herbrandPsi_eq_id (h : ∀ t, 0 ≤ t → (F t ⊔ H).index = (F 0 ⊔ H).index) :
    F.herbrandPsi H = id := by
  ext u
  rcases le_total u 0 with hu | hu
  · exact herbrandPsi_of_nonpos hu
  · have := herbrandPsi_sub_herbrandPsi_of_forall_eq le_rfl hu fun t ht _ ↦ h t ht.le
    rwa [herbrandPsi_zero, sub_zero, sub_zero, div_self (index_sup_pos 0).ne', mul_one] at this

/-- **The derivative of `ψ_H`**: at a point `t ≥ 0` where the index `[G : G(t)·H]` does not jump,
`ψ_H` is differentiable with derivative `[G : G(t)·H] / f_H`; at `t = 0` this is `1`. The index is
monotone in `t`, so it jumps only on a countable set. -/
theorem hasDerivAt_herbrandPsi {t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousAt (fun s ↦ ((F s ⊔ H).index : ℝ)) t) :
    HasDerivAt (F.herbrandPsi H) ((F t ⊔ H).index / (F 0 ⊔ H).index) t := by
  have hmono : Monotone fun s ↦ ((F s ⊔ H).index : ℝ) := Nat.mono_cast.comp monotone_index_sup
  -- On `[0, ∞)`, `ψ_H` is the integral `(1/f_H) ∫_0^u [G : G(s)·H] ds`.
  have hI := (HasDerivAt.div_const (integral_hasDerivAt_right (intervalIntegrable_index_sup 0 t)
    hmono.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hc)
      ((F 0 ⊔ H).index : ℝ)).hasDerivWithinAt (s := Ici 0)
  have hR := hI.congr (fun u hu ↦ herbrandPsi_of_nonneg hu) (herbrandPsi_of_nonneg ht)
  rcases ht.lt_or_eq with ht | rfl
  · exact hR.hasDerivAt (Ici_mem_nhds ht)
  -- At `0`, `ψ_H` is the identity on the left, of slope `f_H / f_H = 1`.
  have hL : HasDerivWithinAt (F.herbrandPsi H) ((F 0 ⊔ H).index / (F 0 ⊔ H).index) (Iic 0) 0 := by
    rw [div_self (index_sup_pos 0).ne']
    exact (hasDerivAt_id 0).hasDerivWithinAt.congr (fun u hu ↦ herbrandPsi_of_nonpos hu)
      (herbrandPsi_of_nonpos le_rfl)
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR

end FiniteIndexSup

section FiniteIndex

variable [H.FiniteIndex]

/-- `[G : H] / f_H ≥ 1`, the maximal slope of the Herbrand function. -/
private theorem one_le_index_div : 1 ≤ (H.index : ℝ) / (F 0 ⊔ H).index :=
  (one_le_div (index_sup_pos 0)).2 (by exact_mod_cast Subgroup.index_antitone le_sup_right)

private theorem herbrandPsi_sub_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    F.herbrandPsi H b - F.herbrandPsi H a ≤ (H.index / (F 0 ⊔ H).index) * (b - a) := by
  have hint : ∫ t in a..b, ((F t ⊔ H).index : ℝ) ≤ (b - a) * H.index :=
    calc ∫ t in a..b, ((F t ⊔ H).index : ℝ) ≤ ∫ _ in a..b, (H.index : ℝ) :=
          integral_mono_on hab (intervalIntegrable_index_sup a b) intervalIntegrable_const
            fun t _ ↦ by exact_mod_cast Subgroup.index_antitone le_sup_right
      _ = (b - a) * H.index := by rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [herbrandPsi_sub_herbrandPsi ha (ha.trans hab), mul_comm, mul_div_assoc',
    div_le_div_iff_of_pos_right (index_sup_pos 0)]
  exact hint

/-- **The slope of `ψ_H` is at most `[G : H] / f_H`.** -/
theorem herbrandPsi_sub_le {a b : ℝ} (hab : a ≤ b) :
    F.herbrandPsi H b - F.herbrandPsi H a ≤ (H.index / (F 0 ⊔ H).index) * (b - a) := by
  have hc := one_le_index_div (F := F) (H := H)
  rcases le_total 0 a with ha | ha
  · exact herbrandPsi_sub_le_of_nonneg ha hab
  rcases le_total b 0 with hb | hb
  · rw [herbrandPsi_of_nonpos ha, herbrandPsi_of_nonpos hb]
    nlinarith
  · have h := herbrandPsi_sub_le_of_nonneg (F := F) (H := H) le_rfl hb
    rw [herbrandPsi_zero, sub_zero, sub_zero] at h
    rw [herbrandPsi_of_nonpos ha]
    nlinarith

/-- `ψ_H(u) ≤ ([G : H] / f_H) u` for `u ≥ 0`. -/
theorem herbrandPsi_le {u : ℝ} (hu : 0 ≤ u) :
    F.herbrandPsi H u ≤ (H.index / (F 0 ⊔ H).index) * u := by
  simpa [herbrandPsi_zero] using herbrandPsi_sub_le (F := F) (H := H) hu

/-- **`ψ_H` is Lipschitz**, with constant `[G : H] / f_H`, for `H` of finite index. -/
theorem lipschitzWith_herbrandPsi :
    LipschitzWith (H.index / (F 0 ⊔ H).index : ℝ).toNNReal (F.herbrandPsi H) := by
  refine LipschitzWith.of_le_add_mul _ fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (zero_le_one.trans one_le_index_div), Real.dist_eq]
  rcases le_total x y with h | h
  · have := strictMono_herbrandPsi.monotone (f := F.herbrandPsi H) h
    have := zero_le_one.trans (one_le_index_div (F := F) (H := H))
    nlinarith [abs_nonneg (x - y)]
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    linarith [herbrandPsi_sub_le (F := F) (H := H) h]

end FiniteIndex

/-- **`ψ_H` is Lipschitz on `(-∞, u]`**, with constant `[G : G(u)·H] / f_H`, for `u ≥ 0`, when
`G(u)·H` has finite index. For `H` of finite index these constants are at most the global
constant `[G : H] / f_H` of `lipschitzWith_herbrandPsi`. -/
theorem lipschitzOnWith_herbrandPsi {u : ℝ} [(F u ⊔ H).FiniteIndex] (hu : 0 ≤ u) :
    LipschitzOnWith ((F u ⊔ H).index / (F 0 ⊔ H).index : ℝ).toNNReal (F.herbrandPsi H)
      (Iic u) := by
  have h := eqOn_herbrandPsi_of_le_of_le_sup (F := F) (H := H) (u := u) le_sup_right le_rfl
  have hf : F 0 ⊔ (F u ⊔ H) = F 0 ⊔ H := by
    rw [← sup_assoc, sup_eq_left.2 (F.antitone hu)]
  intro x hx y hy
  rw [← h hx, ← h hy]
  simpa only [hf] using lipschitzWith_herbrandPsi (F := F) (H := F u ⊔ H) x y

section FiniteIndexSup

variable [∀ t, (F t ⊔ H).FiniteIndex]

/-- `ψ_H` is continuous when every `G(t)·H` has finite index. -/
@[fun_prop]
theorem continuous_herbrandPsi : Continuous (F.herbrandPsi H) :=
  continuous_iff_continuousAt.2 fun x ↦
    (lipschitzOnWith_herbrandPsi (F := F) (H := H) (u := max x 0 + 1)
      (by positivity)).continuousOn.continuousAt
      (Iic_mem_nhds (by linarith [le_max_left x 0]))

/-- **`ψ_H` is surjective** when every `G(t)·H` has finite index. -/
theorem surjective_herbrandPsi : Function.Surjective (F.herbrandPsi H) := by
  refine continuous_herbrandPsi.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with u hu
    exact le_herbrandPsi hu
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot 0] with u hu
    exact (herbrandPsi_of_nonpos hu).symm

variable (F H) in
/-- The Herbrand function `ψ_H` as an order automorphism of `ℝ`, when every `G(t)·H` has finite
index, for instance when `H` has finite index. Its inverse is the Herbrand function `φ_H`. -/
noncomputable def herbrandPsiOrderIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (F.herbrandPsi H) strictMono_herbrandPsi surjective_herbrandPsi

@[simp]
theorem coe_herbrandPsiOrderIso : ⇑(F.herbrandPsiOrderIso H) = F.herbrandPsi H :=
  StrictMono.coe_orderIsoOfSurjective _ _ _

/-- `ψ_H ∘ φ_H = id`. -/
@[simp]
theorem herbrandPsi_herbrandPsiOrderIso_symm (w : ℝ) :
    F.herbrandPsi H ((F.herbrandPsiOrderIso H).symm w) = w :=
  StrictMono.orderIsoOfSurjective_self_symm_apply _ _ _ w

/-- `φ_H ∘ ψ_H = id`. -/
@[simp]
theorem herbrandPsiOrderIso_symm_herbrandPsi (u : ℝ) :
    (F.herbrandPsiOrderIso H).symm (F.herbrandPsi H u) = u :=
  StrictMono.orderIsoOfSurjective_symm_apply_self _ _ _ u

/-- `φ_H`, the inverse of `ψ_H`, is the identity on `(-∞, 0]`. -/
@[simp]
theorem herbrandPsiOrderIso_symm_apply_of_nonpos {w : ℝ} (hw : w ≤ 0) :
    (F.herbrandPsiOrderIso H).symm w = w := by
  rw [OrderIso.symm_apply_eq, coe_herbrandPsiOrderIso, herbrandPsi_of_nonpos hw]

/-- If `H ≤ H' ≤ G(u)·H` and every `G(t)·H` has finite index, then the inverse Herbrand
functions of `H'` and `H` agree on `(-∞, ψ_H(u)]`. -/
theorem eqOn_herbrandPsiOrderIso_symm_of_le_of_le_sup {H' : Subgroup G} {u : ℝ}
    (h₁ : H ≤ H') (h₂ : H' ≤ F u ⊔ H) :
    letI : ∀ t, (F t ⊔ H').FiniteIndex :=
      fun t ↦ Subgroup.finiteIndex_of_le (sup_le_sup_left h₁ (F t))
    EqOn (F.herbrandPsiOrderIso H').symm (F.herbrandPsiOrderIso H).symm
      (Iic (F.herbrandPsi H u)) := by
  intro v hv
  have hle : (F.herbrandPsiOrderIso H).symm v ≤ u :=
    (OrderIso.symm_apply_le _).2 (by simpa only [coe_herbrandPsiOrderIso, mem_Iic] using hv)
  rw [OrderIso.symm_apply_eq]
  simp only [coe_herbrandPsiOrderIso, eqOn_herbrandPsi_of_le_of_le_sup h₁ h₂ hle,
    herbrandPsi_herbrandPsiOrderIso_symm]

/-- **`ψ_H` and `φ_H` are the identity when the index is constant**: if `[G : G(t)·H] = f_H` for
every `t ≥ 0`, then `herbrandPsiOrderIso` is the identity order isomorphism. -/
theorem herbrandPsiOrderIso_eq_refl (h : ∀ t, 0 ≤ t → (F t ⊔ H).index = (F 0 ⊔ H).index) :
    F.herbrandPsiOrderIso H = OrderIso.refl ℝ :=
  OrderIso.ext (herbrandPsi_eq_id h)

variable (F H) in
/-- `ψ_H` maps `[0, ∞)` onto itself, when every `G(t)·H` has finite index. -/
theorem image_herbrandPsi_Ici_zero : F.herbrandPsi H '' Ici 0 = Ici 0 := by
  rw [← coe_herbrandPsiOrderIso, OrderIso.image_Ici, coe_herbrandPsiOrderIso, herbrandPsi_zero]

end FiniteIndexSup

/-- The Herbrand function of the whole group is the identity. -/
@[simp]
theorem herbrandPsi_top : F.herbrandPsi ⊤ = id :=
  herbrandPsi_eq_id fun t _ ↦ by simp

/-- **`ψ_H` is the identity up to a depth below which `G(t)·H` is the whole group**: if
`G(t)·H = G` for every `t < u`, then `ψ_H(u) = u`, even when `G(u)·H` itself is proper. -/
theorem herbrandPsi_of_forall_lt_sup_eq_top {u : ℝ} (h : ∀ t < u, F t ⊔ H = ⊤) :
    F.herbrandPsi H u = u := by
  rcases le_or_gt u 0 with hu | hu
  · exact herbrandPsi_of_nonpos hu
  have hint : EqOn (fun t ↦ ((F t ⊔ H).index : ℝ)) (fun _ ↦ 1) (Ioo 0 u) := fun t ht ↦ by
    simp [h t ht.2]
  rw [herbrandPsi_of_nonneg hu.le, integral_of_le hu.le, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hint]
  simp [h 0 hu, hu.le]

/-- The Herbrand order isomorphism of the whole group is the identity, so `φ_G = ψ_G = id`. -/
@[simp]
theorem herbrandPsiOrderIso_top : F.herbrandPsiOrderIso ⊤ = OrderIso.refl ℝ :=
  herbrandPsiOrderIso_eq_refl fun t _ ↦ by simp

end GroupFiltration

/-- **A filtered isomorphism identifies Herbrand functions**: if `e : G ≃ₜ* G'` carries the step
`G(t)` onto `G'(t)` for every `t ≥ 0` and `H` onto `H'`, then `ψ_{H'} = ψ_H`. -/
theorem IsFiltered.herbrandPsi_eq {F : GroupFiltration G} {F' : GroupFiltration G'}
    {e : G ≃ₜ* G'} (he : IsFiltered F F' (Ici 0) e) {H : Subgroup G} {H' : Subgroup G'}
    (hH : H.map e.toMulEquiv.toMonoidHom = H') : F'.herbrandPsi H' = F.herbrandPsi H :=
  (GroupFiltration.herbrandPsi_congr fun t ht ↦ by
    rw [← he.map_eq ht, ← hH, ← Subgroup.map_sup]
    exact (Subgroup.index_map_equiv _ e.toMulEquiv).symm).symm

/-- **A filtered isomorphism identifies Herbrand order isomorphisms**: if `e : G ≃ₜ* G'` carries
the step `G(t)` onto `G'(t)` for every `t ≥ 0` and `H` onto `H'`, then `ψ_{H'} = ψ_H` and
`φ_{H'} = φ_H` as order automorphisms of `ℝ`. -/
theorem IsFiltered.herbrandPsiOrderIso_eq {F : GroupFiltration G} {F' : GroupFiltration G'}
    {e : G ≃ₜ* G'} (he : IsFiltered F F' (Ici 0) e) {H : Subgroup G} {H' : Subgroup G'}
    [∀ t, (F t ⊔ H).FiniteIndex] [∀ t, (F' t ⊔ H').FiniteIndex]
    (hH : H.map e.toMulEquiv.toMonoidHom = H') :
    F'.herbrandPsiOrderIso H' = F.herbrandPsiOrderIso H :=
  OrderIso.ext (he.herbrandPsi_eq hH)

end TauCeti
