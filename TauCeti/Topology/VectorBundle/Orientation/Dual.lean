/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
import Mathlib.Topology.VectorBundle.FiniteDimensional
public import TauCeti.Topology.VectorBundle.Orientation.PositiveSection
import TauCeti.LinearAlgebra.Orientation.Basis
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.VectorBundle.Section

/-!
# Orientations of a line bundle and of its dual

Let `E → B` be a real line bundle and `E* = Hom(E, B × ℝ)` its dual line bundle, with fibres
`E b →L[ℝ] ℝ`. Orientations `o b` of the fibres of `E` and `o' b` of the fibres of `E*` are *dual*
when every positive functional for `o' b` takes positive values on the positive vectors for `o b`.
This file proves that dual families of fibre orientations are continuous together: `o` is an
orientation of the bundle `E` exactly when `o'` is an orientation of the bundle `E*`
(`TauCeti.VectorBundleOrientation.exists_coe_eq_iff_dual`).

The proof uses the description of the orientations of a line bundle by their positive local
sections (`TauCeti.VectorBundleOrientation.exists_continuousOn_section_basis_orientation_eq`,
`TauCeti.VectorBundleOrientation.ofExistsContinuousOnSection`). Given a positive local section `s`
of one bundle near `b`, take a local section `f` of the other with constant nonzero coordinates in
a trivialization. The pairing `y ↦ f y (s y)` is continuous (`ContinuousOn.clm_bundle_apply`) and
nonzero at `b`, so it keeps its sign near `b`, and rescaling `f` by that sign makes the pairing
positive. Duality of the fibre orientations then makes `f` positive near `b`.

For the quotient line `TM ⧸ D` of a hyperplane field `D`, whose dual is the annihilator line, this
identifies the orientations of `TM ⧸ D` with the coorientations of `D`; see
`TauCeti.Geometry.Manifold.Distribution.Coorientation.Quotient`.

## Main results

* `TauCeti.VectorBundleOrientation.exists_coe_eq_iff_dual`: dual families of fibre orientations
  of a line bundle and of its dual are orientations of the two bundles together.
-/

public section

noncomputable section

open Bundle Module Set Filter
open scoped Topology

namespace TauCeti.VectorBundleOrientation

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]

/-- A nonzero vector `w` of a line, or its opposite, is positive for a given orientation. -/
private theorem exists_basis_orientation_eq_or_neg {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hW : finrank ℝ W = 1) (o : Orientation ℝ W ι) {w : W} (hw : w ≠ 0) :
    (∃ β : Basis ι ℝ W, β default = w ∧ β.orientation = o) ∨
      ∃ β : Basis ι ℝ W, β default = -w ∧ β.orientation = o := by
  let β := FiniteDimensional.basisSingleton ι hW w hw
  rcases β.orientation_eq_or_eq_neg o with h | h
  · exact .inl ⟨β, FiniteDimensional.basisSingleton_apply .., h.symm⟩
  · refine .inr ⟨FiniteDimensional.basisSingleton ι hW (-w) (neg_ne_zero.2 hw),
      FiniteDimensional.basisSingleton_apply .., ?_⟩
    rw [orientation_basisSingleton_neg, h]

/-- On a line, a nonzero functional does not vanish at a nonzero vector. -/
private theorem apply_ne_zero {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (hW : finrank ℝ W = 1) {f : W →L[ℝ] ℝ} (hf : f ≠ 0) {w : W} (hw : w ≠ 0) : f w ≠ 0 := by
  let β := FiniteDimensional.basisSingleton Unit hW w hw
  refine fun h ↦ hf (ContinuousLinearMap.coe_injective (β.ext fun i ↦ ?_))
  simp [β, h]

/-- **The pairing of two local sections keeps its sign.** If a section `f` of `E*` and a section
`s` of `E` are continuous on a neighbourhood of `b` and `f b (s b) ≠ 0`, then near `b` the pairing
`f y (s y)` has the sign of `f b (s b)`. -/
private theorem eventually_pos_mul_apply {b : B} {U : Set B} (hU : U ∈ 𝓝 b)
    {f : ∀ y, E y →L[ℝ] ℝ} {s : ∀ y, E y}
    (hf : ContinuousOn (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := fun y ↦ E y →L[ℝ] Trivial B ℝ y) y (f y)) U)
    (hs : ContinuousOn (fun y ↦ TotalSpace.mk' F y (s y)) U) (hb : f b (s b) ≠ 0) :
    ∀ᶠ y in 𝓝 b, 0 < f b (s b) * f y (s y) := by
  have hg : ContinuousAt (fun y ↦ f y (s y)) b := by
    have h := (hf.clm_bundle_apply (b := id) hs).continuousAt hU
    exact continuous_snd.continuousAt.comp
      ((Trivial.homeomorphProd B ℝ).continuous.continuousAt.comp h)
  exact (continuousAt_const.mul hg).eventually (lt_mem_nhds (mul_self_pos.2 hb))

/-- **A positive local section of a line bundle gives one of its dual.** Let `o b` and `o' b` be
dual orientations of the fibres of a real line bundle `E` and of its dual. If a section `s` of `E`,
continuous near `b`, is positive for `o` near `b`, then some section of `E*`, continuous near `b`,
is positive for `o'` near `b`. -/
private theorem exists_continuousOn_dual_section_basis_orientation_eq (hF : finrank ℝ F = 1)
    {o : ∀ b, Orientation ℝ (E b) ι} {o' : ∀ b, Orientation ℝ (E b →L[ℝ] ℝ) ι}
    (ho : ∀ b (β : Basis ι ℝ (E b)) (β' : Basis ι ℝ (E b →L[ℝ] ℝ)),
      β.orientation = o b → β'.orientation = o' b → 0 < β' default (β default))
    {b : B} {U : Set B} (hU : U ∈ 𝓝 b) {s : ∀ x, E x}
    (hs : ContinuousOn (fun x ↦ TotalSpace.mk' F x (s x)) U)
    (hpos : ∀ x ∈ U, ∃ β : Basis ι ℝ (E x), β default = s x ∧ β.orientation = o x) :
    ∃ V ∈ 𝓝 b, ∃ f : ∀ x, E x →L[ℝ] Trivial B ℝ x,
      ContinuousOn (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
        (E := fun x ↦ E x →L[ℝ] Trivial B ℝ x) x (f x)) V ∧
      ∀ x ∈ V, ∃ β' : Basis ι ℝ (E x →L[ℝ] ℝ), β' default = f x ∧ β'.orientation = o' x := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
  have hF' : finrank ℝ (F →L[ℝ] ℝ) = 1 := ContinuousLinearMap.dual_finrank_eq.trans hF
  let e := trivializationAt (F →L[ℝ] ℝ) (fun b ↦ E b →L[ℝ] Trivial B ℝ b) b
  have hb : b ∈ e.baseSet := mem_baseSet_trivializationAt _ _ b
  have : Nontrivial (F →L[ℝ] ℝ) := Module.nontrivial_of_finrank_eq_succ hF'
  obtain ⟨w, hw⟩ := exists_ne (0 : F →L[ℝ] ℝ)
  have hUe : U ∩ e.baseSet ∈ 𝓝 b := inter_mem hU (e.open_baseSet.mem_nhds hb)
  -- The section of constant coordinates `w` pairs with `s` to a nonzero number `c` at `b`;
  -- rescaled by `c`, it pairs positively with `s` near `b`.
  have hsb : s b ≠ 0 := by
    obtain ⟨β, hβ, -⟩ := hpos b (mem_of_mem_nhds hU)
    exact hβ ▸ β.ne_zero default
  have hfb : e.symmL ℝ b w ≠ 0 := by
    rw [e.symmL_apply hb]
    exact (e.continuousLinearEquivAt ℝ b hb).symm.map_ne_zero_iff.2 hw
  have hc := apply_ne_zero ((VectorBundle.finrank_eq ℝ F E b).trans hF) hfb hsb
  refine ⟨{y | 0 < e.symmL ℝ b w (s b) * e.symmL ℝ y w (s y)} ∩ (U ∩ e.baseSet),
    inter_mem (eventually_pos_mul_apply hUe ((e.continuousOn_mk_symmL w).mono
      inter_subset_right) (hs.mono inter_subset_left) hc) hUe,
    fun y ↦ e.symmL ℝ y (e.symmL ℝ b w (s b) • w),
    (e.continuousOn_mk_symmL _).mono (inter_subset_right.trans inter_subset_right),
    fun y ⟨hy, hyU, _⟩ ↦ ?_⟩
  have hy' : 0 < e.symmL ℝ y (e.symmL ℝ b w (s b) • w) (s y) := by
    rw [map_smul]
    exact hy
  have hfy : e.symmL ℝ y (e.symmL ℝ b w (s b) • w) ≠ 0 := fun h ↦ hy'.ne' (by rw [h]; rfl)
  rcases exists_basis_orientation_eq_or_neg
      ((VectorBundle.finrank_eq ℝ (F →L[ℝ] ℝ) (fun b ↦ E b →L[ℝ] Trivial B ℝ b) y).trans hF')
      (o' y) hfy
    with h | ⟨β', hβ', hβ'o⟩
  · exact h
  · -- The opposite functional cannot be positive: it is negative on the positive vector `s y`.
    obtain ⟨β, hβ, hβo⟩ := hpos y hyU
    have h := ho y β β' hβo hβ'o
    rw [hβ', hβ, _root_.neg_apply] at h
    linarith

/-- **A positive local section of the dual of a line bundle gives one of the bundle.** Let `o b`
and `o' b` be dual orientations of the fibres of a real line bundle `E` and of its dual. If a
section `f` of `E*`, continuous near `b`, is positive for `o'` near `b`, then some section of `E`,
continuous near `b`, is positive for `o` near `b`. -/
private theorem exists_continuousOn_section_basis_orientation_eq_of_dual (hF : finrank ℝ F = 1)
    {o : ∀ b, Orientation ℝ (E b) ι} {o' : ∀ b, Orientation ℝ (E b →L[ℝ] ℝ) ι}
    (ho : ∀ b (β : Basis ι ℝ (E b)) (β' : Basis ι ℝ (E b →L[ℝ] ℝ)),
      β.orientation = o b → β'.orientation = o' b → 0 < β' default (β default))
    {b : B} {U : Set B} (hU : U ∈ 𝓝 b) {f : ∀ x, E x →L[ℝ] Trivial B ℝ x}
    (hf : ContinuousOn (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := fun x ↦ E x →L[ℝ] Trivial B ℝ x) x (f x)) U)
    (hpos : ∀ x ∈ U, ∃ β' : Basis ι ℝ (E x →L[ℝ] ℝ), β' default = f x ∧ β'.orientation = o' x) :
    ∃ V ∈ 𝓝 b, ∃ s : ∀ x, E x, ContinuousOn (fun x ↦ TotalSpace.mk' F x (s x)) V ∧
      ∀ x ∈ V, ∃ β : Basis ι ℝ (E x), β default = s x ∧ β.orientation = o x := by
  let e := trivializationAt F E b
  have hb : b ∈ e.baseSet := mem_baseSet_trivializationAt _ _ b
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ hF
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hUe : U ∩ e.baseSet ∈ 𝓝 b := inter_mem hU (e.open_baseSet.mem_nhds hb)
  -- `f` pairs with the section of constant coordinates `v` to a nonzero number `c` at `b`;
  -- rescaled by `c`, that section pairs positively with `f` near `b`.
  have hfb : f b ≠ 0 := by
    obtain ⟨β, hβ, -⟩ := hpos b (mem_of_mem_nhds hU)
    exact hβ ▸ β.ne_zero default
  have hsb : e.symmL ℝ b v ≠ 0 := by
    rw [e.symmL_apply hb]
    exact (e.continuousLinearEquivAt ℝ b hb).symm.map_ne_zero_iff.2 hv
  have hc := apply_ne_zero ((VectorBundle.finrank_eq ℝ F E b).trans hF) hfb hsb
  refine ⟨{y | 0 < f b (e.symmL ℝ b v) * f y (e.symmL ℝ y v)} ∩ (U ∩ e.baseSet),
    inter_mem (eventually_pos_mul_apply hUe (hf.mono inter_subset_left)
      ((e.continuousOn_mk_symmL v).mono inter_subset_right) hc) hUe,
    fun y ↦ e.symmL ℝ y (f b (e.symmL ℝ b v) • v),
    (e.continuousOn_mk_symmL _).mono (inter_subset_right.trans inter_subset_right),
    fun y ⟨hy, hyU, _⟩ ↦ ?_⟩
  have hy' : 0 < f y (e.symmL ℝ y (f b (e.symmL ℝ b v) • v)) := by
    rw [map_smul, map_smul]
    exact hy
  have hsy : e.symmL ℝ y (f b (e.symmL ℝ b v) • v) ≠ 0 := fun h ↦ hy'.ne' (by rw [h, map_zero])
  rcases exists_basis_orientation_eq_or_neg ((VectorBundle.finrank_eq ℝ F E y).trans hF) (o y) hsy
    with h | ⟨β, hβ, hβo⟩
  · exact h
  · -- The opposite vector cannot be positive: the positive functional `f y` is negative on it.
    obtain ⟨β', hβ', hβ'o⟩ := hpos y hyU
    have h := ho y β β' hβo hβ'o
    rw [hβ', hβ, map_neg] at h
    linarith

/-- **Dual orientations of a line bundle and of its dual are continuous together.** Let `E` be a
real line bundle and let `o b` and `o' b` be orientations of the fibres of `E` and of its dual `E*`
such that every positive functional for `o' b` is positive on the positive vectors for `o b`.
Then `o` is an orientation of `E` exactly when `o'` is an orientation of `E*`. -/
theorem exists_coe_eq_iff_dual (hι : Fintype.card ι = finrank ℝ F) (o : ∀ b, Orientation ℝ (E b) ι)
    (o' : ∀ b, Orientation ℝ (E b →L[ℝ] ℝ) ι)
    (ho : ∀ b (β : Basis ι ℝ (E b)) (β' : Basis ι ℝ (E b →L[ℝ] ℝ)),
      β.orientation = o b → β'.orientation = o' b → 0 < β' default (β default)) :
    (∃ O : VectorBundleOrientation F E ι, ⇑O = o) ↔
      ∃ O' : VectorBundleOrientation (F →L[ℝ] ℝ) (fun b ↦ E b →L[ℝ] Trivial B ℝ b) ι, ⇑O' = o' := by
  have hF : finrank ℝ F = 1 := by rw [← hι, Fintype.card_unique]
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
  have hι' : Fintype.card ι = finrank ℝ (F →L[ℝ] ℝ) :=
    hι.trans (ContinuousLinearMap.dual_finrank_eq.symm)
  -- An orientation of either bundle is described by its positive local sections.
  constructor
  · rintro ⟨O, rfl⟩
    refine ⟨ofExistsContinuousOnSection o' fun b ↦ ?_, coe_ofExistsContinuousOnSection ..⟩
    obtain ⟨U, hU, s, hs, hpos⟩ := O.exists_continuousOn_section_basis_orientation_eq hι b
    exact exists_continuousOn_dual_section_basis_orientation_eq hF ho hU hs hpos
  · rintro ⟨O', rfl⟩
    refine ⟨ofExistsContinuousOnSection o fun b ↦ ?_, coe_ofExistsContinuousOnSection ..⟩
    obtain ⟨U, hU, f, hf, hpos⟩ := O'.exists_continuousOn_section_basis_orientation_eq hι' b
    exact exists_continuousOn_section_basis_orientation_eq_of_dual hF ho hU hf hpos

end TauCeti.VectorBundleOrientation
