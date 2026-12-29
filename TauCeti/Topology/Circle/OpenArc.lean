/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Open arcs of the unit circle

The exponential parametrization is an open embedding on each open interval of length at most
`2 * π`. Conversely, every nonempty proper connected open subset of the unit circle is the
image of such an interval.
-/

public section

open Set Topology
open scoped Real

namespace Circle

/-- On an open interval of length at most one period, the complex circle exponential is an
open embedding. -/
theorem isOpenEmbedding_exp_restrict_Ioo {a b : ℝ} (hab : b - a ≤ 2 * π) :
    IsOpenEmbedding ((Ioo a b).domRestrict exp) := by
  have h : IsLocalHomeomorph ((Ioo a b).domRestrict exp) :=
    isLocalHomeomorph_circleExp.comp (isOpen_Ioo.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
  exact h.isOpenEmbedding_of_injective (Set.injOn_iff_injective.mp
    ((exp_injOn_Ioc hab).mono Ioo_subset_Ioc_self))

/-- The angular interval of one full turn, with both endpoints excluded, maps onto the
complement of their common image. -/
theorem exp_image_Ioo_add_two_pi (a : ℝ) :
    exp '' Ioo a (a + 2 * π) = {exp a}ᶜ := by
  ext w
  rw [mem_compl_iff, mem_singleton_iff]
  have ha : a < a + 2 * π := lt_add_of_pos_right _ Real.two_pi_pos
  constructor
  · rintro ⟨t, ht, rfl⟩ h
    have he : exp t = exp (a + 2 * π) := by rwa [exp_add_two_pi]
    exact ht.2.ne (exp_injOn_Ioc (a := a) (by simp)
      (Ioo_subset_Ioc_self ht) (right_mem_Ioc.mpr ha) he)
  · intro hw
    have himg : w ∈ exp '' Ioc a (a + 2 * π) := by
      rw [periodic_exp.image_Ioc Real.two_pi_pos, exp_surjective.range_eq]
      exact mem_univ w
    obtain ⟨t, ht, rfl⟩ := himg
    exact ⟨t, ⟨ht.1, ht.2.lt_of_ne (by rintro rfl; exact hw (exp_add_two_pi a))⟩, rfl⟩

/-- Every proper connected open subset of the unit circle is the exponential image of an
open angular interval of length at most one period. -/
theorem exists_eq_exp_image_Ioo {A : Set Circle} (hAo : IsOpen A) (hAc : IsConnected A)
    (hA : A ≠ univ) :
    ∃ a b : ℝ, a < b ∧ b - a ≤ 2 * π ∧ A = exp '' Ioo a b := by
  obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem A).1 hA
  obtain ⟨t, rfl⟩ := exp_surjective z
  let I := Ioo t (t + 2 * π)
  set S := exp ⁻¹' A ∩ I with hS
  have hsub : A ⊆ exp '' I := by
    change A ⊆ exp '' Ioo t (t + 2 * π)
    rw [exp_image_Ioo_add_two_pi]
    exact subset_compl_singleton_iff.mpr hz
  have hSimg : exp '' S = A := by rw [hS, image_preimage_inter, inter_eq_left.mpr hsub]
  have hSopen : IsOpen S := (hAo.preimage exp.continuous).inter isOpen_Ioo
  set T : Set I := Subtype.val ⁻¹' (exp ⁻¹' A) with hT
  have hTval : (Subtype.val : I → ℝ) '' T = S := by
    rw [hT, Subtype.image_preimage_coe, inter_comm]
  have hTimg : I.domRestrict exp '' T = A := by
    change (exp ∘ (Subtype.val : I → ℝ)) '' T = A
    rw [image_comp, hTval, hSimg]
  have hemb : IsOpenEmbedding (I.domRestrict exp) :=
    isOpenEmbedding_exp_restrict_Ioo (by simp)
  have hScon : IsConnected S := by
    rw [← hTval]
    have hTc : IsConnected T :=
      ⟨image_nonempty.mp (hTimg ▸ hAc.nonempty),
        hemb.isInducing.isPreconnected_image.1 (hTimg ▸ hAc.isPreconnected)⟩
    exact hTc.image _ continuous_subtypeVal.continuousOn
  have hlo : BddBelow S := ⟨t, fun _ hx ↦ hx.2.1.le⟩
  have hhi : BddAbove S := ⟨t + 2 * π, fun _ hx ↦ hx.2.2.le⟩
  have hIoo : S = Ioo (sInf S) (sSup S) := by
    refine le_antisymm ?_ (hScon.Ioo_csInf_csSup_subset hlo hhi)
    calc S = interior S := hSopen.interior_eq.symm
      _ ⊆ interior (Icc (sInf S) (sSup S)) := interior_mono (subset_Icc_csInf_csSup hlo hhi)
      _ = Ioo (sInf S) (sSup S) := interior_Icc
  obtain ⟨u, hu⟩ := hScon.nonempty
  have hu' := hIoo ▸ hu
  have ha : t ≤ sInf S := le_csInf hScon.nonempty fun _ hx ↦ hx.2.1.le
  have hb : sSup S ≤ t + 2 * π := csSup_le hScon.nonempty fun _ hx ↦ hx.2.2.le
  exact ⟨sInf S, sSup S, hu'.1.trans hu'.2, by linarith,
    hSimg.symm.trans (congrArg (fun U : Set ℝ ↦ exp '' U) hIoo)⟩

end Circle
