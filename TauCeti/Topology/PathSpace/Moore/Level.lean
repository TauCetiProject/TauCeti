/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneConvergence
public import TauCeti.Topology.PathSpace.Moore
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Topology.Order.IntermediateValue

/-!
# Moore paths parametrized by the values of a level function

Let `γ : ℝ → X` be a continuous path defined on the whole real line, with limits `x₀` at `-∞` and
`x₁` at `+∞`, and let `φ : ℝ → ℝ` be a continuous strictly antitone *level function* along it,
with limits `L₀` at `-∞` and `L₁` at `+∞`. Then `φ` is a homeomorphism from `ℝ` onto the open
interval `(L₁, L₀)`, so the point of `γ` on the level `L₀ - τ` is well defined for every time
`τ ∈ (0, L₀ - L₁)`. Together with `x₀` at the time `0` and `x₁` from the time `L₀ - L₁` on, these
points form a Moore path from `x₀` to `x₁` of length `L₀ - L₁`
(`TauCeti.MoorePath.ofLevel`): `γ` read at the speed at which `φ` decreases.

This is how a gradient-like trajectory becomes a Moore path of finite length. For a Morse
trajectory the level function is the Morse function, and for a Floer cylinder it is the action of
its loops. The parametrization by levels forgets how `γ` is parametrized: reparametrizing `γ` and
`φ` together by an increasing homeomorphism of `ℝ`, such as a translation, gives the same Moore path
(`TauCeti.MoorePath.ofLevel_comp`). This is why the Moore path of a trajectory is well defined on
the space of trajectories modulo translation.

The Moore path is characterized by its length and its points on the levels of `φ`
(`TauCeti.MoorePath.eq_ofLevel`, for a Hausdorff space `X`): its point at the time `L₀ - φ s` is
`γ s` (`TauCeti.MoorePath.ofLevel_apply_sub`), and its end points are the limits of `γ`.

## Main definitions

* `TauCeti.MoorePath.ofLevel`: the Moore path of `γ` parametrized by the values of `φ`.

## Main results

* `TauCeti.MoorePath.length_ofLevel`, `TauCeti.MoorePath.coe_length_ofLevel`,
  `TauCeti.MoorePath.source_ofLevel`, `TauCeti.MoorePath.target_ofLevel`: its length is `L₀ - L₁`,
  and it runs from `x₀` to `x₁`.
* `TauCeti.MoorePath.ofLevel_apply_sub`: its point at the time `L₀ - φ s` is `γ s`.
* `TauCeti.MoorePath.exists_sub_eq_and_ofLevel_apply_eq`,
  `TauCeti.MoorePath.ofLevel_apply_of_le`: every time strictly between `0` and the length is such
  a time, and from the length on the path is at the end point.
* `TauCeti.MoorePath.ext_ofLevel`: a Moore path with this length, these end points and these points
  on the levels is the Moore path of `γ` parametrized by the values of `φ`.
* `TauCeti.MoorePath.eq_ofLevel`: in a Hausdorff space, the end points need not be given.
* `TauCeti.MoorePath.ofLevel_comp`: the Moore path does not change when `γ` and `φ` are
  reparametrized by the same increasing homeomorphism of `ℝ`.
* `TauCeti.MoorePath.map_ofLevel`: the image of the Moore path under a continuous map is the Moore
  path of the image of `γ`.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722 (trajectories as Moore paths parametrized by the level function).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.3 (the evaluation maps of the Floer
  moduli spaces, parametrized by the action).
-/

public noncomputable section

open Filter Set Topology
open scoped NNReal

namespace TauCeti

namespace MoorePath

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {γ : ℝ → X} {φ : ℝ → ℝ}
  {L₀ L₁ : ℝ} {x₀ x₁ : X}

/-! ### The inverse of the level function -/

/-- Along a strictly antitone level function with limits `L₀` at `-∞` and `L₁` at `+∞`, the time
`L₀ - φ s` lies in the open interval `(0, L₀ - L₁)`. -/
private theorem sub_mem_Ioo (hφ : StrictAnti φ) (h₀ : Tendsto φ atBot (𝓝 L₀))
    (h₁ : Tendsto φ atTop (𝓝 L₁)) (s : ℝ) : L₀ - φ s ∈ Ioo 0 (L₀ - L₁) :=
  ⟨sub_pos.2 (hφ.gt_of_tendsto h₀ s), sub_lt_sub_left (hφ.lt_of_tendsto h₁ s) _⟩

private theorem sub_pos_of_tendsto (hφ : StrictAnti φ) (h₀ : Tendsto φ atBot (𝓝 L₀))
    (h₁ : Tendsto φ atTop (𝓝 L₁)) : 0 < L₀ - L₁ :=
  (sub_mem_Ioo hφ h₀ h₁ 0).1.trans (sub_mem_Ioo hφ h₀ h₁ 0).2

/-- Every time in `(0, L₀ - L₁)` is the time `L₀ - φ s` of some `s`: the level function maps `ℝ`
onto `(L₁, L₀)`. -/
private theorem exists_sub_eq (hφ : StrictAnti φ) (hφc : Continuous φ)
    (h₀ : Tendsto φ atBot (𝓝 L₀)) (h₁ : Tendsto φ atTop (𝓝 L₁)) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 (L₀ - L₁)) : ∃ s, L₀ - φ s = τ := by
  have hτ' : L₀ - τ ∈ range φ := by
    rw [hφ.range_eq_Ioo_of_tendsto hφc h₀ h₁]
    exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  obtain ⟨s, hs⟩ := hτ'
  exact ⟨s, by rw [hs]; ring⟩

/-- The time `L₀ - φ s`, as an order isomorphism from `ℝ` onto `(0, L₀ - L₁)`. -/
private def levelOrderIso (hφ : StrictAnti φ) (hφc : Continuous φ) (h₀ : Tendsto φ atBot (𝓝 L₀))
    (h₁ : Tendsto φ atTop (𝓝 L₁)) : ℝ ≃o Ioo (0 : ℝ) (L₀ - L₁) :=
  StrictMono.orderIsoOfSurjective (fun s ↦ ⟨L₀ - φ s, sub_mem_Ioo hφ h₀ h₁ s⟩)
    (fun _ _ h ↦ Subtype.mk_lt_mk.2 (sub_lt_sub_left (hφ h) _))
    fun τ ↦ (exists_sub_eq hφ hφc h₀ h₁ τ.property).imp fun _ hs ↦ Subtype.ext hs

/-- The parameter `s` at which `L₀ - φ s = τ`, for `τ ∈ (0, L₀ - L₁)`, and `0` elsewhere. -/
private def levelInv (hφ : StrictAnti φ) (hφc : Continuous φ) (h₀ : Tendsto φ atBot (𝓝 L₀))
    (h₁ : Tendsto φ atTop (𝓝 L₁)) (τ : ℝ) : ℝ :=
  if hτ : τ ∈ Ioo 0 (L₀ - L₁) then (levelOrderIso hφ hφc h₀ h₁).symm ⟨τ, hτ⟩ else 0

private theorem sub_levelInv (hφ : StrictAnti φ) (hφc : Continuous φ)
    (h₀ : Tendsto φ atBot (𝓝 L₀)) (h₁ : Tendsto φ atTop (𝓝 L₁)) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 (L₀ - L₁)) : L₀ - φ (levelInv hφ hφc h₀ h₁ τ) = τ := by
  rw [levelInv, dite_eq_left hτ]
  exact congrArg Subtype.val ((levelOrderIso hφ hφc h₀ h₁).apply_symm_apply ⟨τ, hτ⟩)

private theorem levelInv_sub (hφ : StrictAnti φ) (hφc : Continuous φ)
    (h₀ : Tendsto φ atBot (𝓝 L₀)) (h₁ : Tendsto φ atTop (𝓝 L₁)) (s : ℝ) :
    levelInv hφ hφc h₀ h₁ (L₀ - φ s) = s := by
  have h := sub_levelInv hφ hφc h₀ h₁ (sub_mem_Ioo hφ h₀ h₁ s)
  exact hφ.injective (by linarith)

private theorem continuousOn_levelInv (hφ : StrictAnti φ) (hφc : Continuous φ)
    (h₀ : Tendsto φ atBot (𝓝 L₀)) (h₁ : Tendsto φ atTop (𝓝 L₁)) :
    ContinuousOn (levelInv hφ hφc h₀ h₁) (Ioo 0 (L₀ - L₁)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (Ioo 0 (L₀ - L₁)).domRestrict (levelInv hφ hφc h₀ h₁) =
      (levelOrderIso hφ hφc h₀ h₁).symm := funext fun τ ↦ dite_eq_left τ.property
  rw [this]
  exact (levelOrderIso hφ hφc h₀ h₁).symm.continuous

/-- Near the time `0`, the parameter tends to `-∞`. -/
private theorem tendsto_levelInv_nhdsGT (hφ : StrictAnti φ) (hφc : Continuous φ)
    (h₀ : Tendsto φ atBot (𝓝 L₀)) (h₁ : Tendsto φ atTop (𝓝 L₁)) :
    Tendsto (levelInv hφ hφc h₀ h₁) (𝓝[>] 0) atBot := by
  refine tendsto_atBot.2 fun c ↦ ?_
  have hc := sub_mem_Ioo hφ h₀ h₁ c
  filter_upwards [Ioo_mem_nhdsGT hc.1] with τ hτ
  have hτ' : τ ∈ Ioo 0 (L₀ - L₁) := ⟨hτ.1, hτ.2.trans hc.2⟩
  have h := sub_levelInv hφ hφc h₀ h₁ hτ'
  refine (hφ.lt_iff_gt.1 ?_).le
  linarith [hτ.2]

/-- Near the time `L₀ - L₁`, the parameter tends to `+∞`. -/
private theorem tendsto_levelInv_nhdsLT (hφ : StrictAnti φ) (hφc : Continuous φ)
    (h₀ : Tendsto φ atBot (𝓝 L₀)) (h₁ : Tendsto φ atTop (𝓝 L₁)) :
    Tendsto (levelInv hφ hφc h₀ h₁) (𝓝[<] (L₀ - L₁)) atTop := by
  refine tendsto_atTop.2 fun c ↦ ?_
  have hc := sub_mem_Ioo hφ h₀ h₁ c
  filter_upwards [Ioo_mem_nhdsLT hc.2] with τ hτ
  have hτ' : τ ∈ Ioo 0 (L₀ - L₁) := ⟨hc.1.trans hτ.1, hτ.2⟩
  have h := sub_levelInv hφ hφc h₀ h₁ hτ'
  refine (hφ.lt_iff_gt.1 ?_).le
  linarith [hτ.1]

/-! ### The Moore path -/

/-- The point of the Moore path at the time `τ`: `x₀` up to the time `0`, `x₁` from the time
`L₀ - L₁` on, and in between the point of `γ` on the level `L₀ - τ`. -/
private def levelFun (hφ : StrictAnti φ) (hφc : Continuous φ) (h₀ : Tendsto φ atBot (𝓝 L₀))
    (h₁ : Tendsto φ atTop (𝓝 L₁)) (x₀ x₁ : X) (τ : ℝ) : X :=
  if τ ≤ 0 then x₀ else if L₀ - L₁ ≤ τ then x₁ else γ (levelInv hφ hφc h₀ h₁ τ)

omit [TopologicalSpace X] in
private theorem levelFun_of_mem (hφ : StrictAnti φ) (hφc : Continuous φ)
    (h₀ : Tendsto φ atBot (𝓝 L₀)) (h₁ : Tendsto φ atTop (𝓝 L₁)) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 (L₀ - L₁)) :
    levelFun (γ := γ) hφ hφc h₀ h₁ x₀ x₁ τ = γ (levelInv hφ hφc h₀ h₁ τ) := by
  rw [levelFun, ite_eq_right hτ.1.not_ge, ite_eq_right hτ.2.not_ge]

private theorem continuous_levelFun (hγ : Continuous γ) (hφ : StrictAnti φ) (hφc : Continuous φ)
    (h₀ : Tendsto φ atBot (𝓝 L₀)) (h₁ : Tendsto φ atTop (𝓝 L₁))
    (hγ₀ : Tendsto γ atBot (𝓝 x₀)) (hγ₁ : Tendsto γ atTop (𝓝 x₁)) :
    Continuous (levelFun (γ := γ) hφ hφc h₀ h₁ x₀ x₁) := by
  have hL := sub_pos_of_tendsto hφ h₀ h₁
  set f := levelFun (γ := γ) hφ hφc h₀ h₁ x₀ x₁
  -- In the open interval, `f` is `γ` composed with the continuous inverse of the level function.
  have hmid : ∀ τ ∈ Ioo 0 (L₀ - L₁), ContinuousAt f τ := fun τ hτ ↦
    ((hγ.continuousAt.comp ((continuousOn_levelInv hφ hφc h₀ h₁).continuousAt
      (Ioo_mem_nhds hτ.1 hτ.2)))).congr <| by
        filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with τ' hτ'
        exact (levelFun_of_mem hφ hφc h₀ h₁ hτ').symm
  have hlow : ∀ τ ≤ 0, f τ = x₀ := fun τ hτ ↦ ite_eq_left hτ
  have hhigh : ∀ τ, L₀ - L₁ ≤ τ → f τ = x₁ := fun τ hτ ↦
    (ite_eq_right (hL.trans_le hτ).not_ge).trans (ite_eq_left hτ)
  refine continuous_iff_continuousAt.2 fun τ ↦ ?_
  rcases lt_trichotomy τ 0 with hτ | rfl | hτ
  · exact continuousAt_const.congr <| (gt_mem_nhds hτ).mono fun τ' hτ' ↦ (hlow τ' hτ'.le).symm
  · -- At the time `0`: `f` is `x₀` on the left, and on the right `γ` tends to `x₀` at `-∞`.
    refine continuousAt_iff_continuous_left_right.2 ⟨continuousWithinAt_const.congr
      (fun τ' hτ' ↦ hlow τ' hτ') (hlow 0 le_rfl), continuousWithinAt_Ioi_iff_Ici.1 ?_⟩
    rw [ContinuousWithinAt, hlow 0 le_rfl]
    refine (hγ₀.comp (tendsto_levelInv_nhdsGT hφ hφc h₀ h₁)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hL] with τ' hτ'
    exact (levelFun_of_mem hφ hφc h₀ h₁ hτ').symm
  rcases lt_trichotomy τ (L₀ - L₁) with hτL | rfl | hτL
  · exact hmid τ ⟨hτ, hτL⟩
  · -- At the time `L₀ - L₁`: `f` is `x₁` on the right, and on the left `γ` tends to `x₁` at `+∞`.
    refine continuousAt_iff_continuous_left_right.2 ⟨continuousWithinAt_Iio_iff_Iic.1 ?_,
      continuousWithinAt_const.congr (fun τ' hτ' ↦ hhigh τ' hτ') (hhigh _ le_rfl)⟩
    rw [ContinuousWithinAt, hhigh _ le_rfl]
    refine (hγ₁.comp (tendsto_levelInv_nhdsLT hφ hφc h₀ h₁)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hL] with τ' hτ'
    exact (levelFun_of_mem hφ hφc h₀ h₁ hτ').symm
  · exact continuousAt_const.congr <| (lt_mem_nhds hτL).mono fun τ' hτ' ↦
      (hhigh τ' hτ'.le).symm

/-- **The Moore path of `γ` parametrized by the values of the level function `φ`.** Let `γ : ℝ → X`
be continuous with limits `x₀` at `-∞` and `x₁` at `+∞`, and `φ : ℝ → ℝ` continuous and strictly
antitone with limits `L₀` at `-∞` and `L₁` at `+∞`. This is the Moore path of length `L₀ - L₁`
from `x₀` to `x₁` whose point at the time `L₀ - φ s` is `γ s`. -/
def ofLevel (hγ : Continuous γ) (hφ : StrictAnti φ) (hφc : Continuous φ)
    (h₀ : Tendsto φ atBot (𝓝 L₀)) (h₁ : Tendsto φ atTop (𝓝 L₁))
    (hγ₀ : Tendsto γ atBot (𝓝 x₀)) (hγ₁ : Tendsto γ atTop (𝓝 x₁)) : MoorePath X where
  toFun τ := levelFun (γ := γ) hφ hφc h₀ h₁ x₀ x₁ τ
  continuous_toFun := (continuous_levelFun hγ hφ hφc h₀ h₁ hγ₀ hγ₁).comp NNReal.continuous_coe
  length := (L₀ - L₁).toNNReal
  apply_of_length_le' τ hτ := by
    have hL := sub_pos_of_tendsto hφ h₀ h₁
    have hτ' : L₀ - L₁ ≤ τ := Real.toNNReal_le_iff_le_coe.1 hτ
    simp only [levelFun, Real.coe_toNNReal _ hL.le, (hL.trans_le hτ').not_ge, hτ', hL.not_ge,
      le_refl, reduceIte]

variable (hγ : Continuous γ) (hφ : StrictAnti φ) (hφc : Continuous φ)
  (h₀ : Tendsto φ atBot (𝓝 L₀)) (h₁ : Tendsto φ atTop (𝓝 L₁))
  (hγ₀ : Tendsto γ atBot (𝓝 x₀)) (hγ₁ : Tendsto γ atTop (𝓝 x₁))

private theorem ofLevel_apply_eq_levelFun (τ : ℝ≥0) :
    ofLevel hγ hφ hφc h₀ h₁ hγ₀ hγ₁ τ = levelFun (γ := γ) hφ hφc h₀ h₁ x₀ x₁ τ :=
  (rfl)

@[simp]
theorem length_ofLevel : (ofLevel hγ hφ hφc h₀ h₁ hγ₀ hγ₁).length = (L₀ - L₁).toNNReal :=
  (rfl)

/-- The length of the Moore path of `γ` parametrized by the values of `φ`, as a real number, is
`L₀ - L₁`. -/
theorem coe_length_ofLevel : ((ofLevel hγ hφ hφc h₀ h₁ hγ₀ hγ₁).length : ℝ) = L₀ - L₁ := by
  rw [length_ofLevel, Real.coe_toNNReal _ (sub_pos_of_tendsto hφ h₀ h₁).le]

/-- The Moore path of `γ` parametrized by the values of `φ` starts at the limit of `γ` at `-∞`. -/
@[simp]
theorem source_ofLevel : (ofLevel hγ hφ hφc h₀ h₁ hγ₀ hγ₁).source = x₀ := by
  rw [source_def, ofLevel_apply_eq_levelFun, NNReal.coe_zero, levelFun, ite_eq_left le_rfl]

/-- The Moore path of `γ` parametrized by the values of `φ` ends at the limit of `γ` at `+∞`. -/
@[simp]
theorem target_ofLevel : (ofLevel hγ hφ hφc h₀ h₁ hγ₀ hγ₁).target = x₁ := by
  have hL := sub_pos_of_tendsto hφ h₀ h₁
  rw [target_def, ofLevel_apply_eq_levelFun, length_ofLevel, Real.coe_toNNReal _ hL.le, levelFun,
    ite_eq_right hL.not_ge, ite_eq_left le_rfl]

/-- The point of the Moore path of `γ` parametrized by the values of `φ` at the time `L₀ - φ s` is
`γ s`. -/
@[simp]
theorem ofLevel_apply_sub (s : ℝ) :
    ofLevel hγ hφ hφc h₀ h₁ hγ₀ hγ₁ (L₀ - φ s).toNNReal = γ s := by
  have hs := sub_mem_Ioo hφ h₀ h₁ s
  rw [ofLevel_apply_eq_levelFun, Real.coe_toNNReal _ hs.1.le, levelFun_of_mem hφ hφc h₀ h₁ hs,
    levelInv_sub]

/-- A time of `(0, L₀ - L₁)` is the time `L₀ - φ s` of some `s`. -/
private theorem exists_eq_toNNReal_sub {φ : ℝ → ℝ} (hφ : StrictAnti φ) (hφc : Continuous φ)
    (h₀ : Tendsto φ atBot (𝓝 L₀)) (h₁ : Tendsto φ atTop (𝓝 L₁)) {τ : ℝ≥0} (hτ₀ : τ ≠ 0)
    (hτL : τ < (L₀ - L₁).toNNReal) :
    ∃ s, τ = (L₀ - φ s).toNNReal := by
  obtain ⟨s, hs⟩ := exists_sub_eq hφ hφc h₀ h₁ (τ := τ)
    ⟨NNReal.coe_pos.2 (pos_iff_ne_zero.2 hτ₀), Real.lt_toNNReal_iff_coe_lt.1 hτL⟩
  exact ⟨s, by rw [hs, Real.toNNReal_coe]⟩

/-- At every time `t` strictly between `0` and `L₀ - L₁`, the Moore path of `γ` parametrized by
the values of `φ` is at the point `γ s` of the level `φ s = L₀ - t`. -/
theorem exists_sub_eq_and_ofLevel_apply_eq {t : ℝ≥0} (ht₀ : t ≠ 0) (ht : (t : ℝ) < L₀ - L₁) :
    ∃ s, L₀ - φ s = t ∧ ofLevel hγ hφ hφc h₀ h₁ hγ₀ hγ₁ t = γ s := by
  obtain ⟨s, hs⟩ := exists_sub_eq hφ hφc h₀ h₁ (τ := t)
    ⟨NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht₀), ht⟩
  refine ⟨s, hs, ?_⟩
  rw [← ofLevel_apply_sub hγ hφ hφc h₀ h₁ hγ₀ hγ₁ s, hs, Real.toNNReal_coe]

/-- From the time `L₀ - L₁` on, the Moore path of `γ` parametrized by the values of `φ` is at the
limit of `γ` at `+∞`. -/
theorem ofLevel_apply_of_le {t : ℝ≥0} (ht : L₀ - L₁ ≤ t) :
    ofLevel hγ hφ hφc h₀ h₁ hγ₀ hγ₁ t = x₁ := by
  rw [apply_of_length_le _ (by rwa [length_ofLevel, Real.toNNReal_le_iff_le_coe]),
    target_ofLevel]

/-- **A Moore path with the length, end points and level points of the Moore path of `γ`
parametrized by the values of `φ` is that Moore path.** A Moore path of length `L₀ - L₁` from `x₀`
to `x₁` whose point at the time `L₀ - φ s` is `γ s` for every `s` is
`TauCeti.MoorePath.ofLevel`. -/
theorem ext_ofLevel {p : MoorePath X} (hlen : p.length = (L₀ - L₁).toNNReal) (hs : p.source = x₀)
    (ht : p.target = x₁) (hp : ∀ s, p (L₀ - φ s).toNNReal = γ s) :
    p = ofLevel hγ hφ hφc h₀ h₁ hγ₀ hγ₁ := by
  refine ext (by rw [hlen, length_ofLevel]) fun τ ↦ ?_
  rcases eq_or_ne τ 0 with rfl | hτ₀
  · rw [← source_def, ← source_def, hs, source_ofLevel]
  rcases le_or_gt (L₀ - L₁).toNNReal τ with hτL | hτL
  · rw [p.apply_of_length_le (hlen ▸ hτL), ht, apply_of_length_le _ hτL, target_ofLevel]
  -- An interior time is `L₀ - φ s` for some `s`, where both paths are at `γ s`.
  obtain ⟨s, rfl⟩ := exists_eq_toNNReal_sub hφ hφc h₀ h₁ hτ₀ hτL
  rw [hp, ofLevel_apply_sub]

/-- **The Moore path of `γ` parametrized by the values of `φ` is characterized by its length and its
points on the levels of `φ`.** In a Hausdorff space, a Moore path of length `L₀ - L₁` whose point at
the time `L₀ - φ s` is `γ s` for every `s` is `TauCeti.MoorePath.ofLevel`: its end points are then
forced to be the limits of `γ`. -/
theorem eq_ofLevel [T2Space X] {p : MoorePath X} (hlen : p.length = (L₀ - L₁).toNNReal)
    (hp : ∀ s, p (L₀ - φ s).toNNReal = γ s) : p = ofLevel hγ hφ hφc h₀ h₁ hγ₀ hγ₁ := by
  -- The time `L₀ - φ s` tends to `0` as `s → -∞` and to `L₀ - L₁` as `s → +∞`, so the end points
  -- of `p` are the limits of `γ`.
  have ht₀ : Tendsto (fun s ↦ (L₀ - φ s).toNNReal) atBot (𝓝 0) := by
    have h := (continuous_real_toNNReal.tendsto _).comp (h₀.const_sub L₀)
    rwa [sub_self, Real.toNNReal_zero] at h
  have ht₁ : Tendsto (fun s ↦ (L₀ - φ s).toNNReal) atTop (𝓝 (L₀ - L₁).toNNReal) :=
    (continuous_real_toNNReal.tendsto _).comp (h₁.const_sub L₀)
  refine ext_ofLevel hγ hφ hφc h₀ h₁ hγ₀ hγ₁ hlen ?_ ?_ hp
  · rw [source_def]
    exact tendsto_nhds_unique (((p.continuous.tendsto 0).comp ht₀).congr fun s ↦ hp s) hγ₀
  · rw [target_def, hlen]
    exact tendsto_nhds_unique (((p.continuous.tendsto _).comp ht₁).congr fun s ↦ hp s) hγ₁

/-- **The Moore path of a trajectory does not depend on its parametrization.** Reparametrizing `γ`
and the level function `φ` by the same strictly monotone continuous map `h` of `ℝ` onto itself,
such as a translation `s ↦ s + c`, gives the same Moore path. -/
theorem ofLevel_comp {h : ℝ → ℝ} (hh : StrictMono h) (hhc : Continuous h)
    (hbot : Tendsto h atBot atBot) (htop : Tendsto h atTop atTop) :
    ofLevel (hγ.comp hhc) (hφ.comp_strictMono hh) (hφc.comp hhc) (h₀.comp hbot) (h₁.comp htop)
      (hγ₀.comp hbot) (hγ₁.comp htop) = ofLevel hγ hφ hφc h₀ h₁ hγ₀ hγ₁ :=
  (ext_ofLevel _ _ _ _ _ _ _ (length_ofLevel ..) (source_ofLevel ..) (target_ofLevel ..)
    fun s ↦ ofLevel_apply_sub hγ hφ hφc h₀ h₁ hγ₀ hγ₁ (h s)).symm

/-- The image under a continuous map `f` of the Moore path of `γ` parametrized by the values of `φ`
is the Moore path of `f ∘ γ` parametrized by the values of `φ`. -/
theorem map_ofLevel (f : C(X, Y)) :
    (ofLevel hγ hφ hφc h₀ h₁ hγ₀ hγ₁).map f =
      ofLevel (f.continuous.comp hγ) hφ hφc h₀ h₁ ((f.continuous.tendsto x₀).comp hγ₀)
        ((f.continuous.tendsto x₁).comp hγ₁) := by
  refine ext (by simp only [length_map, length_ofLevel]) fun τ ↦ ?_
  rw [map_apply, ofLevel_apply_eq_levelFun, ofLevel_apply_eq_levelFun]
  simp only [levelFun]
  split_ifs <;> rfl

end MoorePath

end TauCeti
