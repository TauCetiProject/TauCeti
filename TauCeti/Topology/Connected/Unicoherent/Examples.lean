/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import TauCeti.Topology.Connected.Unicoherent.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Convex.PathConnected

/-!
# Convex sets are unicoherent and the circle is not

A nonempty convex set in a real topological vector space is unicoherent, because it is contractible
and locally path-connected. The circle is connected and locally path-connected but not unicoherent:
its closed upper and lower half-circles are connected and cover it, and they meet in the two points
`1` and `-1`. So unicoherence does not follow from connectedness, even for a compact manifold.

## Main statements

* `Convex.unicoherentSpace`: a nonempty convex set in a real topological vector space is
  unicoherent.
* `TauCeti.not_unicoherentSpace_circle`: the circle is not unicoherent.

## References

* K. Kuratowski, _Topology_, Volume II, Academic Press, 1968, §46, X

## Tags

unicoherent, convex, circle
-/

public section

open Set

/-- A nonempty convex set in a real topological vector space is unicoherent. The space need not be
locally convex or Hausdorff. -/
theorem Convex.unicoherentSpace {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty) :
    TauCeti.UnicoherentSpace s := by
  have := hs.contractibleSpace hne
  have := hs.locallyPathConnectedSpace'
  infer_instance

namespace TauCeti

/-! Instance search finds that the real line and the complex plane are unicoherent. -/

example : UnicoherentSpace ℝ := inferInstance

example : UnicoherentSpace ℂ := inferInstance

/-- The circle is not unicoherent: its closed upper and lower half-circles are connected and cover
it, but they meet only in `1` and `-1`. -/
theorem not_unicoherentSpace_circle : ¬ UnicoherentSpace Circle := by
  intro _
  have him : Continuous fun z : Circle ↦ (z : ℂ).im := by fun_prop
  have hre : Continuous fun z : Circle ↦ (z : ℂ).re := by fun_prop
  -- The upper half-circle is the image of `[0, π]` under `Circle.exp`.
  have hs : IsPreconnected {z : Circle | 0 ≤ (z : ℂ).im} := by
    have h : Circle.exp '' Icc 0 Real.pi = {z : Circle | 0 ≤ (z : ℂ).im} := by
      refine Subset.antisymm (image_subset_iff.2 fun x hx ↦ ?_) fun z hz ↦
        ⟨Complex.arg z, ⟨Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi _⟩, Circle.exp_arg z⟩
      simpa [Complex.exp_ofReal_mul_I_im] using Real.sin_nonneg_of_mem_Icc hx
    exact h ▸ isPreconnected_Icc.image _ Circle.exp.continuous.continuousOn
  -- The lower half-circle is the image of the upper one under inversion.
  have ht : IsPreconnected {z : Circle | (z : ℂ).im ≤ 0} := by
    convert hs.image (·⁻¹) continuous_inv.continuousOn using 1
    ext z
    simp
  have hst := hs.inter_of_union_eq_univ ht (isClosed_le continuous_const him)
    (isClosed_le him continuous_const) (eq_univ_of_forall fun z ↦ le_total 0 (z : ℂ).im)
  -- So the real part takes the value `0` at some point of the intersection, where `im z = 0`.
  obtain ⟨z, ⟨hz, hz'⟩, hz0⟩ := hst.intermediate_value (a := -1) (b := 1) (by simp) (by simp)
    hre.continuousOn (show (0 : ℝ) ∈ Icc _ _ by simp)
  exact z.coe_ne_zero (Complex.ext hz0 (le_antisymm hz' hz))

end TauCeti
