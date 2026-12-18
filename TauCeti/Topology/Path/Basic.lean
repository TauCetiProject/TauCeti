/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Path
public import Mathlib.Topology.Subpath
import TauCeti.Data.Set.Function
import TauCeti.Topology.UnitInterval.Basic

/-!
# Basic facts about paths

## Main declarations

* `Path.trans_mem_of_mem`: a concatenation of two paths lying in a set lies in that set.
* `Path.image_Ioo_eq_range_sdiff_endpoints`: an injective path carries `(0, 1)` onto its range
  minus its endpoints.
* `Path.injective_symm_iff`: reversing a path preserves injectivity.
* `Path.injective_trans`: concatenating two injective paths that meet only at their shared endpoint
  yields an injective path.
* `Path.injective_trans_trans`: concatenating three injective paths whose adjacent pairs meet only
  at their shared endpoints and whose outer ranges are disjoint yields an injective path.
* `Path.firstHalf`, `Path.secondHalf`: the two halves of a path, cut at its midpoint, with
  `Path.firstHalf_trans_secondHalf`: their concatenation is the path itself.
* `Path.exists_last_mem_of_isClosed`: if a path meets a closed set, there is a last parameter in
  that set and every later parameter avoids it.
* `Path.exists_first_mem_of_isClosed`: if a path meets a closed set, there is a first parameter in
  that set and every earlier parameter avoids it.
* `Path.exists_range_subpath_inter_eq_pair`: a path with endpoints in a closed set and a point
  outside it has a subpath meeting that set exactly at its endpoints.
* `Path.exists_range_subpath_inter_range_subpath_eq_pair`:
  two paths with common endpoints whose first path is injective and leaves the range of
  the second contain subpaths meeting exactly at their endpoints.
* `Path.exists_injective_path_range_subset_inter_eq_singleton`: an injective path that starts
  outside a closed set and meets it admits an injective path from the same source with range
  contained in the original range and meeting the closed set only at its endpoint.
-/

public section

open Function Set

namespace Path

variable {X : Type*} [TopologicalSpace X]

/-- A concatenation of two paths lying in a set lies in that set. -/
theorem trans_mem_of_mem {x y z : X} (P : Path x y) (Q : Path y z) {s : Set X}
    (hP : ∀ t, P t ∈ s) (hQ : ∀ t, Q t ∈ s) : ∀ t, P.trans Q t ∈ s :=
  range_subset_iff.1 <| (Path.trans_range _ _).trans_subset <|
    union_subset (range_subset_iff.2 hP) (range_subset_iff.2 hQ)

variable {x y : X}

/-- The restriction of a map on the real line evaluates at the given unit interval parameter. -/
@[simp]
theorem ofLine_apply {f : ℝ → X} (hf : ContinuousOn f unitInterval)
    (h₀ : f 0 = x) (h₁ : f 1 = y) (t : unitInterval) : ofLine hf h₀ h₁ t = f t :=
  rfl

/-- The image of the open unit interval `(0, 1)` under an injective path is its range minus its
endpoints. -/
theorem image_Ioo_eq_range_sdiff_endpoints {γ : Path x y} (hγ : Injective γ) :
    γ '' Ioo 0 1 = range γ \ {x, y} := by
  have h : (Ioo 0 1 : Set unitInterval) = univ \ {0, 1} := by
    rw [unitInterval.univ_eq_Icc, Set.Icc_sdiff_both]
  rw [h, Set.image_sdiff hγ]
  simp

/-- Reversing a path preserves injectivity. -/
@[simp]
theorem injective_symm_iff {γ : Path x y} : Injective γ.symm ↔ Injective γ := by
  have h : (γ.symm : unitInterval → X) = γ ∘ unitInterval.symmHomeomorph.toEquiv :=
    funext γ.symm_apply
  rw [h]
  exact unitInterval.symmHomeomorph.toEquiv.injective_comp γ

/-- Concatenating two injective paths whose ranges meet only at their shared endpoint gives an
injective path. -/
theorem injective_trans {z : X} {α : Path x y} {β : Path y z} (hα : Injective α)
    (hβ : Injective β) (hmeet : range α ∩ range β = {y}) : Injective (α.trans β) := by
  have hmeet' : range β ∩ range α ⊆ {y} := inter_comm _ _ ▸ hmeet.subset
  intro s t hst
  rw [Path.trans_apply, Path.trans_apply] at hst
  split_ifs at hst with hs ht ht
  · have h : (2 : ℝ) * s = 2 * t := congrArg Subtype.val (hα hst)
    exact Subtype.ext (by linarith)
  · have h2t : 2 * (t : ℝ) - 1 = 0 := congrArg Subtype.val
      (hβ.eq_of_apply_eq_of_range_inter_subset_singleton hmeet' β.source hst.symm)
    exact absurd (by linarith : (t : ℝ) ≤ 1 / 2) ht
  · have h2s : 2 * (s : ℝ) - 1 = 0 := congrArg Subtype.val
      (hβ.eq_of_apply_eq_of_range_inter_subset_singleton hmeet' β.source hst)
    exact absurd (by linarith : (s : ℝ) ≤ 1 / 2) hs
  · have h : 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 := congrArg Subtype.val (hβ hst)
    exact Subtype.ext (by linarith)

/-- Concatenating three injective paths whose adjacent pairs meet only at their shared endpoints
and whose outer ranges are disjoint yields an injective path. -/
theorem injective_trans_trans {a b c d : X} {α : Path a b} {β : Path b c} {γ : Path c d}
    (hα : Injective α) (hβ : Injective β) (hγ : Injective γ)
    (hαβ : range α ∩ range β = {b}) (hβγ : range β ∩ range γ = {c})
    (hαγ : Disjoint (range α) (range γ)) :
    Injective ((α.trans β).trans γ) := by
  refine injective_trans (injective_trans hα hβ hαβ) hγ ?_
  rwa [Path.trans_range, union_inter_distrib_right, hαγ.inter_eq, empty_union]

section Halves

variable {a b m : X}

/-- The first half of a path `γ`, ending at its midpoint `m`: at time `t` it is `γ (t / 2)`. Unlike
`Path.subpath`, it has the prescribed endpoint `m`, and it concatenates with `Path.secondHalf` to
`γ` itself rather than to a path homotopic to `γ`. -/
noncomputable def firstHalf (γ : Path a b) (hm : γ ⟨1 / 2, by norm_num, by norm_num⟩ = m) :
    Path a m where
  toFun t := γ ⟨(t : ℝ) / 2, by have := t.property.1; positivity,
    by have := t.property.2; linarith⟩
  continuous_toFun := γ.continuous.comp (by fun_prop)
  source' := by
    convert γ.source using 2
    ext
    simp
  target' := by
    convert hm using 2

/-- The second half of a path `γ`, starting at its midpoint `m`: at time `t` it is
`γ ((1 + t) / 2)`. -/
noncomputable def secondHalf (γ : Path a b) (hm : γ ⟨1 / 2, by norm_num, by norm_num⟩ = m) :
    Path m b where
  toFun t := γ ⟨(1 + (t : ℝ)) / 2, by have := t.property.1; positivity,
    by have := t.property.2; linarith⟩
  continuous_toFun := γ.continuous.comp (by fun_prop)
  source' := by
    convert hm using 2
    ext
    simp
  target' := by
    convert γ.target using 2
    ext
    norm_num

/-- The first half of `γ` at time `t` is `γ` at time `t / 2`. -/
@[simp]
theorem firstHalf_apply (γ : Path a b) (hm : γ ⟨1 / 2, by norm_num, by norm_num⟩ = m)
    (t : unitInterval) :
    γ.firstHalf hm t =
      γ ⟨(t : ℝ) / 2, by have := t.property.1; positivity, by have := t.property.2; linarith⟩ :=
  (rfl)

/-- The second half of `γ` at time `t` is `γ` at time `(1 + t) / 2`. -/
@[simp]
theorem secondHalf_apply (γ : Path a b) (hm : γ ⟨1 / 2, by norm_num, by norm_num⟩ = m)
    (t : unitInterval) :
    γ.secondHalf hm t =
      γ ⟨(1 + (t : ℝ)) / 2, by have := t.property.1; positivity,
        by have := t.property.2; linarith⟩ :=
  (rfl)

/-- A path is the concatenation of its two halves. -/
@[simp]
theorem firstHalf_trans_secondHalf (γ : Path a b)
    (hm : γ ⟨1 / 2, by norm_num, by norm_num⟩ = m) :
    (γ.firstHalf hm).trans (γ.secondHalf hm) = γ := by
  ext t
  rw [Path.trans_apply]
  split_ifs with h
  · rw [firstHalf_apply]
    congr 1
    ext
    simp only
    ring
  · rw [secondHalf_apply]
    congr 1
    ext
    simp only
    ring

end Halves

/-- If a path meets a closed set, there is a last parameter in that set and every later parameter
avoids it. -/
theorem exists_last_mem_of_isClosed (γ : Path x y) {s : Set X} (hs : IsClosed s)
    (hne : (range γ ∩ s).Nonempty) :
    ∃ t : unitInterval, γ t ∈ s ∧ ∀ r : unitInterval, t < r → γ r ∉ s := by
  have hcomp : IsCompact (γ ⁻¹' s) :=
    isCompact_univ.of_isClosed_subset (hs.preimage γ.continuous) (subset_univ _)
  have hne' : (γ ⁻¹' s).Nonempty := by
    obtain ⟨_, ⟨t, rfl⟩, hts⟩ := hne
    exact ⟨t, hts⟩
  obtain ⟨t, hts, htmax⟩ := hcomp.exists_isMaxOn hne' continuous_id.continuousOn
  exact ⟨t, hts, fun r hr hrs => not_le_of_gt hr (htmax hrs)⟩

/-- If `γ` meets a closed set `s`, there is a first parameter whose image lies in `s`.
Every parameter earlier than this one maps outside `s`. -/
theorem exists_first_mem_of_isClosed (γ : Path x y) {s : Set X} (hs : IsClosed s)
    (hne : (range γ ∩ s).Nonempty) :
    ∃ t : unitInterval, γ t ∈ s ∧ ∀ r : unitInterval, r < t → γ r ∉ s := by
  have hne_rev : (range γ.symm ∩ s).Nonempty := by
    rwa [γ.symm_range]
  obtain ⟨t, ht, hlast⟩ := γ.symm.exists_last_mem_of_isClosed hs hne_rev
  refine ⟨unitInterval.symm t, ?_, ?_⟩
  · simpa only [symm_apply, comp_apply] using ht
  · intro r hr
    have hr_rev : t < unitInterval.symm r := by
      simpa only [unitInterval.symm_symm] using unitInterval.symm_lt_symm.mpr hr
    simpa only [symm_apply, comp_apply, unitInterval.symm_symm] using hlast _ hr_rev

/-- The range of a subpath is contained in the range of its original path. -/
theorem range_subpath_subset (γ : Path x y) (a b : unitInterval) :
    range (γ.subpath a b) ⊆ range γ := by
  rw [range_subpath]
  exact image_subset_range _ _

/-- A nonconstant parameter interval in an injective path gives an injective subpath. -/
theorem injective_subpath (γ : Path x y) (hγ : Injective γ) {a b : unitInterval}
    (hab : a ≠ b) : Injective (γ.subpath a b) :=
  hγ.comp (Icc.convexComb_injective hab)

/-- If a path starts and ends in a closed set but leaves it at `t`, there is a subpath
containing that parameter which meets the set exactly at its endpoints. The endpoints of
this subpath need not be distinct. -/
theorem exists_range_subpath_inter_eq_pair (γ : Path x y) {s : Set X} (hs : IsClosed s)
    (hx : x ∈ s) (hy : y ∈ s) {t : unitInterval} (ht : γ t ∉ s) :
    ∃ a b : unitInterval, a < t ∧ t < b ∧ γ a ∈ s ∧ γ b ∈ s ∧
      range (γ.subpath a b) ∩ s = {γ a, γ b} := by
  have hclosed : IsClosed (γ ⁻¹' s) := hs.preimage γ.continuous
  -- Take the last visit before `t` and the first visit after it.
  obtain ⟨a, ⟨ha, has⟩, hmax⟩ :=
    ((isCompact_Icc (a := (0 : unitInterval)) (b := t)).inter_right hclosed).exists_isMaxOn
      ⟨0, ⟨⟨le_rfl, t.property.1⟩, by simpa using hx⟩⟩
      continuous_id.continuousOn
  obtain ⟨b, ⟨hb, hbs⟩, hmin⟩ :=
    ((isCompact_Icc (a := t) (b := (1 : unitInterval))).inter_right hclosed).exists_isMinOn
      ⟨1, ⟨⟨t.property.2, le_rfl⟩, by simpa using hy⟩⟩
      continuous_id.continuousOn
  have hat : a < t := lt_of_le_of_ne ha.2 (fun h ↦ ht (h ▸ has))
  have htb : t < b := lt_of_le_of_ne hb.1 (fun h ↦ ht (h.symm ▸ hbs))
  refine ⟨a, b, hat, htb, has, hbs, ?_⟩
  rw [range_subpath_of_le _ _ _ (hat.trans htb).le]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨r, hr, rfl⟩, hrs⟩
    rcases le_total r t with hrt | htr
    · have hra : r ≤ a := hmax ⟨⟨r.property.1, hrt⟩, hrs⟩
      exact Or.inl (congrArg γ (hra.antisymm hr.1))
    · have hbr : b ≤ r := hmin ⟨⟨htr, r.property.2⟩, hrs⟩
      exact Or.inr (mem_singleton_iff.mpr (congrArg γ (hr.2.antisymm hbr)))
  · rintro _ (rfl | rfl)
    · exact ⟨⟨a, ⟨le_rfl, (hat.trans htb).le⟩, rfl⟩, has⟩
    · exact ⟨⟨b, ⟨(hat.trans htb).le, le_rfl⟩, rfl⟩, hbs⟩

/-- Two paths with common endpoints, the first injective and having a point outside the
second's range, contain subpaths meeting exactly at two distinct endpoints. The chosen point
lies strictly between the first subpath's parameters. The second subpath may run backwards. -/
theorem exists_range_subpath_inter_range_subpath_eq_pair
    [T2Space X] (γ δ : Path x y) (hγ : Injective γ)
    {t : unitInterval} (ht : γ t ∉ range δ) :
    ∃ a b c d : unitInterval, a < t ∧ t < b ∧ c ≠ d ∧ γ a = δ c ∧ γ b = δ d ∧
      range (γ.subpath a b) ∩ range (δ.subpath c d) = {γ a, γ b} := by
  obtain ⟨a, b, hat, htb, ⟨c, hc⟩, ⟨d, hd⟩, hmeet⟩ :=
    γ.exists_range_subpath_inter_eq_pair (isCompact_range δ.continuous).isClosed
      δ.source_mem_range δ.target_mem_range ht
  have hcd : c ≠ d := fun h ↦ (hat.trans htb).ne (hγ (hc.symm.trans (h ▸ hd)))
  refine ⟨a, b, c, d, hat, htb, hcd, hc.symm, hd.symm, Subset.antisymm ?_ ?_⟩
  · exact (inter_subset_inter_right _ (δ.range_subpath_subset c d)).trans_eq hmeet
  · rintro _ (rfl | rfl)
    · exact ⟨(γ.subpath a b).source_mem_range, hc ▸ (δ.subpath c d).source_mem_range⟩
    · exact ⟨(γ.subpath a b).target_mem_range, hd ▸ (δ.subpath c d).target_mem_range⟩

/-- If an injective path `γ` starts outside a closed set `s` and meets it, there is an injective
path from `x` to some `z ∈ s` whose range lies in the range of `γ` and meets `s` only at `z`. -/
theorem exists_injective_path_range_subset_inter_eq_singleton {γ : Path x y} (hγ : Injective γ)
    {s : Set X} (hs : IsClosed s) (hx : x ∉ s) (hne : (range γ ∩ s).Nonempty) :
    ∃ z ∈ s, ∃ δ : Path x z, Injective δ ∧ range δ ⊆ range γ ∧ range δ ∩ s = {z} := by
  obtain ⟨t, ht, hfirst⟩ := γ.exists_first_mem_of_isClosed hs hne
  have ht_ne : t ≠ 0 := fun h => hx (by simpa only [h, γ.source] using ht)
  let δ : Path x (γ t) := (γ.subpath 0 t).cast γ.source.symm rfl
  have hδ : (δ : unitInterval → X) = γ.subpath 0 t :=
    (γ.subpath 0 t).cast_coe γ.source.symm rfl
  have hinj : Injective δ := by
    rw [hδ]
    exact hγ.comp (Icc.convexComb_injective ht_ne.symm)
  have hrange : range δ = γ '' Icc 0 t := by
    rw [hδ, γ.range_subpath_of_le _ _ Icc.nonneg]
  refine ⟨γ t, ht, δ, hinj, ?_, ?_⟩
  · rw [hrange]
    exact image_subset_range _ _
  · rw [hrange]
    refine eq_singleton_iff_unique_mem.mpr ⟨⟨⟨t, ⟨Icc.nonneg, le_rfl⟩, rfl⟩, ht⟩, ?_⟩
    rintro p ⟨⟨r, hr, rfl⟩, hrs⟩
    have hrt : r = t := hr.2.eq_of_not_lt (fun h => hfirst r h hrs)
    exact congrArg γ hrt

end Path
