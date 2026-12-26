/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Topology.VectorBundle.Orientation.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Topology.VectorBundle.OrthonormalTrivialization

/-!
# The Möbius line bundle over the circle

The Möbius line bundle `moebiusCore` is the real line bundle over the unit circle `Circle` glued
from the trivial lines over the two charts `{z ≠ 1}` (index `false`) and `{z ≠ -1}` (index `true`).
These charts meet in the open upper and lower half-circles, and the transition function is `1` on
the upper half-circle and `-1` on the lower one (`TauCeti.moebiusSign`).

Its transition functions are isometries of `ℝ`, so the norm of `ℝ` on its fibres is continuous on
the total space (`TauCeti.continuous_norm_moebiusCore`): it is a line bundle with a continuous fibre
norm, to which the Thom isomorphism of a line bundle applies. Each chart domain is connected, so an
orientation reads as one orientation of `ℝ` in each chart; the two readings agree on the upper and
disagree on the lower half-circle, so the Möbius line bundle is not orientable
(`TauCeti.isEmpty_vectorBundleOrientation_moebiusCore`). Its Thom pair is computed in
`TauCeti.Topology.VectorBundle.Thom.Moebius`.

## Main definitions

* `TauCeti.moebiusCore`: the Möbius line bundle over the circle.
* `TauCeti.moebiusUnitSection`: the section with coordinate `1` in one of the two charts.

## Main results

* `TauCeti.norm_moebiusCore_localTriv_snd`, `TauCeti.inner_moebiusCore_localTriv_snd`: the two
  standard trivializations are isometric on every fibre.
* `TauCeti.continuous_norm_moebiusCore`: the fibre norm is continuous on the total space, so the
  Möbius line bundle is a `TauCeti.ContinuousFiberNorm` bundle.
* `TauCeti.isEmpty_vectorBundleOrientation_moebiusCore`: the Möbius line bundle is not orientable.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §2 (the Möbius line bundle).
-/

public section

noncomputable section

open Bundle Filter Module Real Set
open scoped Topology Real InnerProductSpace RealInnerProductSpace

namespace TauCeti

/-- The transition function of the Möbius line bundle: `1` on the upper half-circle and `-1`
elsewhere. Only its values on the two open half-circles, where the charts overlap, matter. -/
def moebiusSign (z : Circle) : ℝ :=
  if 0 < (z : ℂ).im then 1 else -1

theorem moebiusSign_of_pos {z : Circle} (hz : 0 < (z : ℂ).im) : moebiusSign z = 1 := by
  simp [moebiusSign, hz]

theorem moebiusSign_of_neg {z : Circle} (hz : (z : ℂ).im < 0) : moebiusSign z = -1 := by
  simp [moebiusSign, hz.not_gt]

@[simp]
theorem moebiusSign_mul_self (z : Circle) : moebiusSign z * moebiusSign z = 1 := by
  unfold moebiusSign
  split_ifs <;> norm_num

/-- A function on the circle taking one value on the open upper half-circle and another
elsewhere is locally constant off the real axis. -/
theorem continuousAt_ite_im_pos {α : Type*} [TopologicalSpace α] (a b : α) {z : Circle}
    (hz : (z : ℂ).im ≠ 0) : ContinuousAt (fun w : Circle ↦ if 0 < (w : ℂ).im then a else b) z := by
  have hc : Continuous fun w : Circle ↦ (w : ℂ).im :=
    Complex.continuous_im.comp continuous_subtypeVal
  rcases hz.lt_or_gt with h | h
  · refine continuousAt_const.congr (f := fun _ ↦ b) ?_
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with w hw
    exact (ite_eq_right hw.not_gt).symm
  · refine continuousAt_const.congr (f := fun _ ↦ a) ?_
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with w hw
    exact (ite_eq_left hw).symm

/-- The transition function is locally constant off the real axis. -/
theorem continuousAt_moebiusSign {z : Circle} (hz : (z : ℂ).im ≠ 0) :
    ContinuousAt moebiusSign z :=
  continuousAt_ite_im_pos 1 (-1) hz

/-- The chart domains of the Möbius line bundle: the circle minus `1` for `false`, minus `-1` for
`true`. -/
def moebiusBaseSet (i : Bool) : Set Circle :=
  {z | (z : ℂ) ≠ if i then -1 else 1}

/-- The chart `i` of the Möbius line bundle is the circle minus `-1` for `true` and minus `1` for
`false`. -/
@[simp]
theorem mem_moebiusBaseSet {i : Bool} {z : Circle} :
    z ∈ moebiusBaseSet i ↔ (z : ℂ) ≠ if i then -1 else 1 :=
  Iff.rfl

/-- An `arg` branch lifting `z` along `Circle.exp` (see `circleExp_moebiusAngle`), with values
in `(-π, π]` for `true` and `(0, 2π]` for `false`. It is continuous off `-1` for `true` and
off `1` for `false`. Smoothness on each chart is proved by `contMDiffAt_moebiusAngle` in
`TauCeti.Geometry.Manifold.VectorBundle.Moebius.Basic`. -/
def moebiusAngle (i : Bool) (z : Circle) : ℝ :=
  if i then Complex.arg (z : ℂ) else Complex.arg (-(z : ℂ)) + π

theorem moebiusAngle_true (z : Circle) : moebiusAngle true z = Complex.arg (z : ℂ) := (rfl)

theorem moebiusAngle_false (z : Circle) :
    moebiusAngle false z = Complex.arg (-(z : ℂ)) + Real.pi := (rfl)

@[simp]
theorem circleExp_moebiusAngle (i : Bool) (z : Circle) : Circle.exp (moebiusAngle i z) = z := by
  cases i
  · have hneg : Circle.exp (Complex.arg (-(z : ℂ))) = -z := by
      simpa only [Circle.coe_neg] using Circle.exp_arg (-z)
    have hπ : Circle.exp π = -1 := by
      apply Circle.ext
      simp [Circle.coe_exp, Complex.exp_pi_mul_I]
    simp [moebiusAngle, Circle.exp_add, hneg, hπ]
  · exact Circle.exp_arg z

/-- The chart angles agree on the upper half-circle. -/
theorem moebiusAngle_false_of_im_pos {z : Circle} (hz : 0 < (z : ℂ).im) :
    moebiusAngle false z = moebiusAngle true z := by
  simp [moebiusAngle, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]

/-- The chart angles differ by one turn on the lower half-circle. -/
theorem moebiusAngle_false_of_im_neg {z : Circle} (hz : (z : ℂ).im < 0) :
    moebiusAngle false z = moebiusAngle true z + 2 * π := by
  simp only [moebiusAngle, Bool.false_eq_true, ↓reduceIte,
    Complex.arg_neg_eq_arg_add_pi_of_im_neg hz]
  ring

/-- Two different charts of the Möbius line bundle overlap off the real axis. -/
theorem im_ne_zero_of_mem_moebiusBaseSet {i j : Bool} (hij : i ≠ j) {z : Circle}
    (hi : z ∈ moebiusBaseSet i) (hj : z ∈ moebiusBaseSet j) : (z : ℂ).im ≠ 0 := fun h ↦ by
  rcases (Circle.im_coe_eq_zero_iff z).1 h with rfl | rfl <;> cases i <;> cases j <;> simp_all

/-- A point off the real axis lies in both chart domains of the Möbius line bundle. -/
theorem mem_moebiusBaseSet_of_im_ne_zero {z : Circle} (hz : (z : ℂ).im ≠ 0) (i : Bool) :
    z ∈ moebiusBaseSet i := by
  rw [mem_moebiusBaseSet]
  intro h
  cases i <;> simp_all

/-- The Möbius line bundle over the circle, glued from the trivial lines over the circle minus `1`
(chart `false`) and minus `-1` (chart `true`) by the transition `TauCeti.moebiusSign`: the
identity on the upper half-circle and `-1` on the lower one. -/
def moebiusCore : VectorBundleCore ℝ Circle ℝ Bool where
  baseSet := moebiusBaseSet
  isOpen_baseSet i := isOpen_ne_fun continuous_subtypeVal continuous_const
  indexAt z := decide ((z : ℂ) = 1)
  mem_baseSet_at z := by
    by_cases h : (z : ℂ) = 1
    · -- Then `z` lies in the chart `true`, the circle minus `-1`.
      simp only [h, decide_true, mem_moebiusBaseSet, ↓reduceIte]
      norm_num
    · simp [h]
  coordChange i j z := if i = j then ContinuousLinearMap.id ℝ ℝ else
    moebiusSign z • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i _ _ v := by simp
  continuousOn_coordChange i j := by
    by_cases hij : i = j
    · simpa [hij] using continuousOn_const
    · simp only [hij, ↓reduceIte]
      exact fun z hz ↦ ((continuousAt_moebiusSign
        (im_ne_zero_of_mem_moebiusBaseSet hij hz.1 hz.2)).smul
          continuousAt_const).continuousWithinAt
  coordChange_comp i j k z _ v := by
    cases i <;> cases j <;> cases k <;> simp [← mul_assoc]

/-- The chart domains of the Möbius line bundle are `TauCeti.moebiusBaseSet`. -/
theorem moebiusCore_baseSet (i : Bool) : moebiusCore.baseSet i = moebiusBaseSet i :=
  (rfl)

/-- Each point lies in the domain of the chart selected by the Möbius core. -/
theorem mem_moebiusBaseSet_indexAt (z : Circle) :
    z ∈ moebiusBaseSet (moebiusCore.indexAt z) :=
  (moebiusCore_baseSet _) ▸ moebiusCore.mem_baseSet_at z

/-- The base set of the local trivialization `i` of the Möbius line bundle is
`TauCeti.moebiusBaseSet i`. -/
@[simp]
theorem moebiusCore_localTriv_baseSet (i : Bool) :
    (moebiusCore.localTriv i).baseSet = moebiusBaseSet i :=
  (rfl)

/-- The transition function of the Möbius line bundle between different charts is multiplication by
`TauCeti.moebiusSign`. -/
@[simp]
theorem moebiusCore_coordChange (i j : Bool) (z : Circle) :
    moebiusCore.coordChange i j z =
      if i = j then ContinuousLinearMap.id ℝ ℝ else moebiusSign z • ContinuousLinearMap.id ℝ ℝ :=
  (rfl)

/-- The fibres of the Möbius line bundle carry the norm of `ℝ`. -/
instance (z : Circle) : NormedAddCommGroup (moebiusCore.Fiber z) :=
  inferInstanceAs (NormedAddCommGroup ℝ)

instance (z : Circle) : NormedSpace ℝ (moebiusCore.Fiber z) :=
  inferInstanceAs (NormedSpace ℝ ℝ)

/-- The fibres of the Möbius line bundle carry the inner product of `ℝ`. -/
instance (z : Circle) : InnerProductSpace ℝ (moebiusCore.Fiber z) :=
  inferInstanceAs (InnerProductSpace ℝ ℝ)

/-- The norm of a vector in a fibre of the Möbius line bundle is its absolute value as a real
number. -/
@[simp]
theorem norm_moebiusCore_fiber {z : Circle} (u : moebiusCore.Fiber z) : ‖u‖ = (|u| : ℝ) :=
  rfl

/-- The transition functions of the Möbius line bundle preserve the norm of `ℝ`. -/
theorem norm_moebiusCore_coordChange (i j : Bool) (z : Circle) (v : ℝ) :
    ‖moebiusCore.coordChange i j z v‖ = ‖v‖ := by
  rw [moebiusCore_coordChange]
  split_ifs
  · rfl
  · unfold moebiusSign
    split_ifs <;> simp

/-- The standard Möbius trivializations preserve the fibre norm. -/
theorem norm_moebiusCore_localTriv_snd (i : Bool) (z : Circle) (v : moebiusCore.Fiber z) :
    ‖(moebiusCore.localTriv i ⟨z, v⟩).2‖ = ‖v‖ := by
  simp only [VectorBundleCore.localTriv_apply]
  exact norm_moebiusCore_coordChange (moebiusCore.indexAt z) i z v

/-- The standard Möbius trivializations preserve the fibre inner product. -/
theorem inner_moebiusCore_localTriv_snd (i : Bool) (z : Circle) (u v : moebiusCore.Fiber z) :
    ⟪(moebiusCore.localTriv i ⟨z, u⟩).2, (moebiusCore.localTriv i ⟨z, v⟩).2⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp only [VectorBundleCore.localTriv_apply]
  exact (LinearMap.norm_map_iff_inner_map_map
    (moebiusCore.coordChange (moebiusCore.indexAt z) i z)).1
      (norm_moebiusCore_coordChange (moebiusCore.indexAt z) i z) u v

/-- The unit section of chart `i`: the inverse chart-`i` coordinate of `1`. It has norm one on
`moebiusBaseSet i` (`norm_moebiusUnitSection`) and is zero at the point off it
(`moebiusUnitSection_of_notMem`). -/
def moebiusUnitSection (i : Bool) (z : Circle) : moebiusCore.Fiber z :=
  (moebiusCore.localTriv i).symmL ℝ z 1

/-- The standard Möbius unit section is the inverse coordinate of `1`. -/
theorem moebiusUnitSection_apply (i : Bool) (z : Circle) :
    moebiusUnitSection i z = (moebiusCore.localTriv i).symmL ℝ z 1 := (rfl)

/-- The standard unit section is zero at the point off its chart domain. -/
theorem moebiusUnitSection_of_notMem (i : Bool) {z : Circle} (hz : z ∉ moebiusBaseSet i) :
    moebiusUnitSection i z = 0 :=
  (moebiusCore.localTriv i).symmL_apply_of_notMem ((moebiusCore_localTriv_baseSet i).symm ▸ hz) 1

/-- The standard unit section has norm one on the chart domain. -/
theorem norm_moebiusUnitSection (i : Bool) {z : Circle} (hz : z ∈ moebiusBaseSet i) :
    ‖moebiusUnitSection i z‖ = 1 := by
  have hz' : z ∈ (moebiusCore.localTriv i).baseSet := (moebiusCore_localTriv_baseSet i).symm ▸ hz
  rw [moebiusUnitSection_apply, Trivialization.symmL_apply _ hz',
    (moebiusCore.localTriv i).norm_symm_apply (fun z _ ↦ norm_moebiusCore_localTriv_snd i z) hz',
    norm_one]

/-- **The fibre norm of the Möbius line bundle is continuous on the total space**, because its
transition functions are isometries. -/
theorem continuous_norm_moebiusCore :
    Continuous fun v : TotalSpace ℝ moebiusCore.Fiber ↦ ‖v.snd‖ := by
  refine continuous_iff_continuousAt.2 fun v₀ ↦ ?_
  let e := moebiusCore.localTriv (moebiusCore.indexAt v₀.proj)
  have hv₀ : v₀ ∈ e.source :=
    (moebiusCore.mem_localTriv_source _ _).2 (moebiusCore.mem_baseSet_at _)
  -- In the chart at `v₀`, the norm of the second coordinate is the fibre norm.
  refine ((continuous_norm.comp continuous_snd).continuousAt.comp
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hv₀))).congr
      (Eventually.of_forall fun v ↦ ?_)
  simp only [Function.comp_apply, e, VectorBundleCore.localTriv_apply]
  exact norm_moebiusCore_coordChange _ _ _ _

instance : ContinuousFiberNorm ℝ moebiusCore.Fiber :=
  ⟨continuous_norm_moebiusCore⟩

/-- The two chart domains of the Möbius line bundle are connected: each is the circle minus a
point. -/
theorem isPreconnected_moebiusBaseSet (i : Bool) : IsPreconnected (moebiusBaseSet i) := by
  cases i
  · convert (Circle.isPathConnected_compl_singleton 1).isConnected.isPreconnected using 1
    ext z
    simp [Circle.ext_iff]
  · convert (Circle.isPathConnected_compl_singleton (Circle.exp π)).isConnected.isPreconnected
      using 1
    ext z
    simp [Circle.ext_iff, Circle.coe_exp, Complex.exp_pi_mul_I]

/-- **The Möbius line bundle is not orientable.** -/
theorem isEmpty_vectorBundleOrientation_moebiusCore :
    IsEmpty (VectorBundleOrientation ℝ moebiusCore.Fiber (Fin 1)) := by
  have hι : Fintype.card (Fin 1) = finrank ℝ ℝ := by simp
  -- The points `i` and `-i` lie in both charts, on the upper and the lower half-circle.
  let p : Circle := Circle.exp (π / 2)
  let q : Circle := Circle.exp (-(π / 2))
  have hp : 0 < (p : ℂ).im := by simp [p, Circle.coe_exp]
  have hq : (q : ℂ).im < 0 := by simp [q, Circle.coe_exp]
  have : MemTrivializationAtlas (moebiusCore.localTriv false) := ⟨⟨false, rfl⟩⟩
  have : MemTrivializationAtlas (moebiusCore.localTriv true) := ⟨⟨true, rfl⟩⟩
  -- The coordinate change from the chart `true` to the chart `false` is `1` at `p` and `-1` at `q`.
  refine VectorBundleOrientation.isEmpty_of_det_coordChangeL_pos_of_neg hι
    (moebiusCore.localTriv true) (moebiusCore.localTriv false) (isPreconnected_moebiusBaseSet true)
    (isPreconnected_moebiusBaseSet false) le_rfl le_rfl
    (mem_moebiusBaseSet_of_im_ne_zero hp.ne' true) (mem_moebiusBaseSet_of_im_ne_zero hp.ne' false)
    (mem_moebiusBaseSet_of_im_ne_zero hq.ne true) (mem_moebiusBaseSet_of_im_ne_zero hq.ne false)
    ?_ ?_
  · rw [moebiusCore.det_coordChangeL_localTriv (mem_moebiusBaseSet_of_im_ne_zero hp.ne' true)
      (mem_moebiusBaseSet_of_im_ne_zero hp.ne' false)]
    simp [moebiusSign_of_pos hp]
  · rw [moebiusCore.det_coordChangeL_localTriv (mem_moebiusBaseSet_of_im_ne_zero hq.ne true)
      (mem_moebiusBaseSet_of_im_ne_zero hq.ne false)]
    simp [moebiusSign_of_neg hq]

end TauCeti
