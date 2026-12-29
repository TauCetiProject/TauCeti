/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Topology.Order.IntermediateValue

/-!
# Interiorless preconnected subsets of a set injecting into the circle

If the containing set admits a continuous injection into the circle, a preconnected subset
adherent to its relative complement is a subsingleton. On the circle, cutting at a point of the
dense complement gives a chart by angles. Two distinct points of the preconnected set would
force it to contain a nonempty open arc.

The compact Jordan-curve case was established by
`TauCeti.IsJordanCurve.subsingleton_of_subset_closure_sdiff` in
`TauCeti/Topology/JordanCurve/Subcontinuum.lean`. The injection criterion applies to arbitrary
preconnected subsets of Jordan curves and simple arcs under the same condition on the closure
of the relative complement.
-/

public section

namespace TauCeti

open Function Real Set Topology

/-- A preconnected subset of the unit circle with dense complement has at most one point. -/
theorem _root_.IsPreconnected.subsingleton_of_dense_compl_circle {U : Set Circle}
    (hpre : IsPreconnected U) (hdense : Dense Uᶜ) : U.Subsingleton := by
  obtain ⟨z, hz⟩ := hdense.nonempty
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  let _ : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  let chart := (AddCircle.openPartialHomeomorphCoe (2 * π) t).transHomeomorph
    AddCircle.homeomorphCircle'
  have hTarget : chart.target = {Circle.exp t}ᶜ := by
    ext w
    simp only [chart, OpenPartialHomeomorph.transHomeomorph_target,
      AddCircle.openPartialHomeomorphCoe_target, mem_preimage, mem_compl_iff, mem_singleton_iff,
      Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle'_apply_mk]
  have hUtarget : U ⊆ chart.target := by
    rw [hTarget]
    exact subset_compl_singleton_iff.mpr hz
  let V := chart.symm '' U
  have hImage : chart '' V = U := chart.image_symm_image_of_subset_target hUtarget
  have hVpre : IsPreconnected V := hpre.image _ (chart.continuousOn_symm.mono hUtarget)
  have hInteriorSubset : chart '' interior V ⊆ interior U := by
    rw [← hImage]
    exact interior_maximal (image_mono interior_subset)
      (chart.isOpen_image_of_subset_source isOpen_interior
        (interior_subset.trans (chart.mapsTo_symm.mono_left hUtarget).image_subset))
  have hVinterior : interior V = ∅ := by
    rw [interior_eq_empty_iff_dense_compl.mpr hdense] at hInteriorSubset
    exact image_eq_empty.mp (subset_empty_iff.mp hInteriorSubset)
  rw [← hImage]
  exact (hVpre.subsingleton_of_interior_eq_empty hVinterior).image chart

/-- Let `S` be a preconnected subset of `A` and suppose `A` admits a continuous injection into
the circle. If every point of `S` lies in the ambient closure of `A \ S`, then `S` has at most
one point. -/
theorem _root_.Continuous.subsingleton_of_subset_closure_sdiff_of_injective_to_circle
    {X : Type*} [TopologicalSpace X] {A S : Set X} {f : A → Circle}
    (hf : Continuous f) (hi : Injective f) (hSA : S ⊆ A)
    (hpre : IsPreconnected S) (hdense : S ⊆ closure (A \ S)) : S.Subsingleton := by
  let T : Set A := Subtype.val ⁻¹' S
  have hTS : Subtype.val '' T = S :=
    (Subtype.image_preimage_val A S).trans (inter_eq_right.mpr hSA)
  have hTpre : IsPreconnected T := by
    rwa [← IsInducing.subtypeVal.isPreconnected_image, hTS]
  have hTclosure : T ⊆ closure Tᶜ := by
    dsimp only [T]
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, image_compl_preimage,
      Subtype.range_coe]
    exact preimage_mono hdense
  have hImageClosure : f '' T ⊆ closure ((f '' T)ᶜ) := calc
    f '' T ⊆ f '' closure Tᶜ := image_mono hTclosure
    _ ⊆ closure (f '' Tᶜ) := image_closure_subset_closure_image hf
    _ ⊆ closure ((f '' T)ᶜ) := closure_mono (image_compl_subset hi)
  have hImageDense : Dense (f '' T)ᶜ := by
    rw [dense_iff_closure_eq, ← univ_subset_iff, ← union_compl_self (f '' T)]
    exact union_subset hImageClosure subset_closure
  have hsmall := (hTpre.image f hf.continuousOn).subsingleton_of_dense_compl_circle hImageDense
  rw [← hTS]
  exact (subsingleton_of_image hi.injOn hsmall).image Subtype.val

end TauCeti
