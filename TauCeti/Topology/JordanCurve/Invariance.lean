/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.LocalExtr
public import TauCeti.Topology.JordanCurve.Basic
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import Mathlib.Tactic.TypeStar

/-!
# Invariance of domain for Jordan curves

The homeomorphism with the circle lets us apply invariance of domain to a Jordan curve.

## Main results

* `TauCeti.IsJordanCurve.eq_of_subset` proves that nested Jordan curves coincide.
* `TauCeti.IsJordanCurve.not_injOn_of_isLocalMaxOn` rules out injectivity for a real-valued
  function continuous on a neighborhood within a Jordan curve and locally maximal along the
  curve at the same point.
-/

public section

open Function Set
open scoped Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {C D U : Set X}

/-- A Jordan curve contained in another Jordan curve is the whole curve. -/
theorem IsJordanCurve.eq_of_subset (hC : IsJordanCurve C) (hD : IsJordanCurve D)
    (hDC : D ⊆ C) : D = C := by
  obtain ⟨eC⟩ := isJordanCurve_iff.mp hC
  obtain ⟨eD⟩ := isJordanCurve_iff.mp hD
  let g : Circle → Circle := eC ∘ inclusion hDC ∘ eD.symm
  have hg : Continuous g :=
    eC.continuous.comp ((continuous_inclusion hDC).comp eD.symm.continuous)
  have hginj : Injective g :=
    eC.injective.comp ((inclusion_injective hDC).comp eD.symm.injective)
  have hsurj : Surjective g :=
    hg.surjective_of_injective (E := EuclideanSpace ℝ (Fin 1)) (F := EuclideanSpace ℝ (Fin 1))
      hginj rfl
  exact eq_of_inclusion_surjective (hsurj.of_comp_left eC.injective).of_comp

/-- If a real-valued function has a local maximum along a Jordan curve at `x`, it fails to be
injective on any neighborhood of `x` within the curve on which it is continuous. -/
theorem IsJordanCurve.not_injOn_of_isLocalMaxOn (hC : IsJordanCurve C) {x : X} (hx : x ∈ C)
    (hU : U ∈ 𝓝[C] x) {f : X → ℝ} (hf : ContinuousOn f U)
    (hmax : IsLocalMaxOn f C x) : ¬ InjOn f U := by
  intro hinj
  obtain ⟨W, hW, hxW, hsub⟩ := mem_nhdsWithin.mp (Filter.inter_mem hU hmax)
  obtain ⟨e⟩ := isJordanCurve_iff.mp hC
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) C := e.symm.chartedSpace
  let V : Set C := Subtype.val ⁻¹' W
  let g : C → ℝ := f ∘ Subtype.val
  have hV : IsOpen V := hW.preimage continuous_subtypeVal
  have hmaps : MapsTo Subtype.val V U := fun y hy ↦ (hsub ⟨hy, y.property⟩).1
  have hopen : IsOpen (g '' V) :=
    hV.image_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin 1)) (F := ℝ)
      (hf.comp continuous_subtypeVal.continuousOn hmaps)
      (hinj.comp Subtype.val_injective.injOn hmaps) (by simp)
  have hbound : g '' V ⊆ Iic (f x) :=
    image_subset_iff.mpr fun y hy ↦ (hsub ⟨hy, y.property⟩).2
  have hmem : f x ∈ g '' V := ⟨⟨x, hx⟩, hxW, rfl⟩
  simpa [interior_Iic] using interior_maximal hbound hopen hmem

end TauCeti
