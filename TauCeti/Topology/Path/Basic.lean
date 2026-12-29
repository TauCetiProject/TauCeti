/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Path
public import Mathlib.Topology.Subpath
import Mathlib.Data.Fintype.Pi
import TauCeti.Data.Set.Function
import TauCeti.Topology.UnitInterval.Basic
import TauCeti.Topology.UnitInterval.PathConnected

/-!
# Basic facts about paths

## Main declarations

* `Path.toContinuousMap_cast`: rewriting the endpoints of a path does not change its continuous map.
* `Path.trans_mem_of_mem`: a concatenation of two paths lying in a set lies in that set.
* `Path.image_Ioo_eq_range_sdiff_endpoints`: an injective path carries `(0, 1)` onto its range
  minus its endpoints.
* `Path.symmHomeomorph`: reversal of paths, as a homeomorphism `Path x y ≃ₜ Path y x`.
* `Path.injective_symm_iff`: reversing a path preserves injectivity.
* `Path.injective_trans`: concatenating two injective paths that meet only at their shared endpoint
  yields an injective path.
* `Path.injective_trans_trans`: concatenating three injective paths whose adjacent pairs meet only
  at their shared endpoints and whose outer ranges are disjoint yields an injective path.
* `Path.injective_subpath`: a subpath of an injective path between distinct parameters is
  injective.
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
* `Path.isClosedEmbedding_of_isClosed_range`: in a space in which the range of every path is closed,
  an injective path is a closed embedding.
* `Path.exists_injective_path_range_subset_of_mem_range`: two distinct points of the range of an
  injective path are joined by an injective path inside that range.
* `Path.exists_injective_path_of_chain`: a chain of injective paths in which consecutive ones meet
  only at their common end and the others do not meet concatenates to an injective path whose
  range is the union of their ranges. Mathlib's `Path.concat` starts with a constant path, so it
  is never injective, and the statement is existential.
* `Path.exists_isOpen_forall_uIcc_subset`: near a point `x`, the points of finitely many paths are
  joined to `x` along the paths inside a given neighbourhood of `x`.
* `Homeomorph.exists_injective_path_range_eq`: a subset homeomorphic to the unit interval is the
  range of an injective path.
* `Path.exists_injective_path_range_eq_iff_exists_homeomorph_of_isClosed_range`: in a space in
  which the range of every path is closed, a subset is the range of an injective path from `x` to
  `y` exactly when it is homeomorphic to the unit interval by a homeomorphism carrying `x` to `0`
  and `y` to `1`.
-/

public section

open Function Set Topology

namespace Path

variable {X : Type*} [TopologicalSpace X]

/-- A concatenation of two paths lying in a set lies in that set. -/
theorem trans_mem_of_mem {x y z : X} (P : Path x y) (Q : Path y z) {s : Set X}
    (hP : ∀ t, P t ∈ s) (hQ : ∀ t, Q t ∈ s) : ∀ t, P.trans Q t ∈ s :=
  range_subset_iff.1 <| (Path.trans_range _ _).trans_subset <|
    union_subset (range_subset_iff.2 hP) (range_subset_iff.2 hQ)

variable {x y : X}

/-- Rewriting the endpoints of a path does not change the underlying continuous map. -/
@[simp]
theorem toContinuousMap_cast {x' y' : X} (γ : Path x y) (hx : x' = x) (hy : y' = y) :
    (γ.cast hx hy).toContinuousMap = γ.toContinuousMap :=
  ContinuousMap.ext (congrFun (γ.cast_coe hx hy))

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

variable (x y) in
/-- **Reversal of paths** `γ ↦ γ.symm`, as a homeomorphism `Path x y ≃ₜ Path y x`; it is its own
inverse. -/
@[expose, simps]
def symmHomeomorph : Path x y ≃ₜ Path y x where
  toFun := Path.symm
  invFun := Path.symm
  left_inv := Path.symm_symm
  right_inv := Path.symm_symm
  continuous_toFun := Path.continuous_symm
  continuous_invFun := Path.continuous_symm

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

/-- **Subarcs.** The subpath of an injective path between two distinct parameters is injective. -/
theorem injective_subpath {γ : Path x y} (hγ : Injective γ) {s t : unitInterval} (hst : s ≠ t) :
    Injective (γ.subpath s t) :=
  hγ.comp (Set.Icc.convexComb_injective hst)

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
    exact injective_subpath hγ ht_ne.symm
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

/-! ### Spaces in which path ranges are closed -/

/-- If the range of every path in `X` is closed, a continuous map from the unit interval to `X`
carries closed intervals to closed sets. -/
theorem _root_.Continuous.isClosed_image_Icc_of_isClosed_range
    (hX : ∀ (a b : X) (γ : Path a b), IsClosed (range γ)) {f : unitInterval → X} (hf : Continuous f)
    (s t : unitInterval) : IsClosed (f '' Icc s t) := by
  rcases le_or_gt s t with hst | hst
  · let γ : Path (f 0) (f 1) := ⟨⟨f, hf⟩, rfl, rfl⟩
    exact γ.range_subpath_of_le s t hst ▸ hX _ _ (γ.subpath s t)
  · simp [Icc_eq_empty_of_lt hst]

/-- If the range of every path in `X` is closed, an injective path in `X` is a closed embedding of
the unit interval. In a Hausdorff space this is `Continuous.isClosedEmbedding`. -/
theorem isClosedEmbedding_of_isClosed_range
    (hX : ∀ (a b : X) (γ : Path a b), IsClosed (range γ)) {γ : Path x y} (hγ : Injective γ) :
    IsClosedEmbedding γ := by
  refine ⟨⟨⟨le_antisymm γ.continuous.le_induced ?_⟩, hγ⟩, hX _ _ γ⟩
  rw [OrderTopology.topology_eq_generate_intervals (X := unitInterval)]
  refine le_generateFrom ?_
  -- An open ray is the preimage of the complement of the image of the complementary closed ray.
  have key (s t : unitInterval) : IsOpen[.induced γ ‹_›] (Icc s t)ᶜ :=
    ⟨_, (γ.continuous.isClosed_image_Icc_of_isClosed_range hX s t).isOpen_compl, by
      rw [preimage_compl, hγ.preimage_image]⟩
  rintro _ ⟨a, rfl | rfl⟩
  · simpa [Icc_bot] using key ⊥ a
  · simpa [Icc_top] using key a ⊤

/-! ### Subarcs and chains of arcs

An *arc* from `x` to `y` is given by an injective path `γ : Path x y`, and its underlying set is
`Set.range γ`. -/

/-- Two distinct points of an arc are joined by an arc inside it: a subpath of the arc. -/
theorem exists_injective_path_range_subset_of_mem_range {γ : Path x y} (hγ : Injective γ)
    {p q : X} (hp : p ∈ range γ) (hq : q ∈ range γ) (hpq : p ≠ q) :
    ∃ δ : Path p q, Injective δ ∧ range δ ⊆ range γ := by
  obtain ⟨s, rfl⟩ := hp
  obtain ⟨t, rfl⟩ := hq
  refine ⟨γ.subpath s t, injective_subpath hγ fun hst ↦ hpq (congrArg γ hst), ?_⟩
  rw [range_subpath]
  exact image_subset_range _ _

/-- **Chains of arcs.** Let `γ 0, …, γ n` be injective paths, `γ i` from `c i` to `c (i + 1)`,
such that two consecutive ones meet exactly at their common end and two others do not meet. Then
there is an injective path from `c 0` to `c (n + 1)` whose range is the union of the ranges of the
`γ i`. The statement is existential because Mathlib's concatenation `Path.concat` starts with a
constant path, so it is never injective. -/
theorem exists_injective_path_of_chain {n : ℕ} (c : Fin (n + 2) → X)
    (γ : ∀ i : Fin (n + 1), Path (c i.castSucc) (c i.succ)) (hγ : ∀ i, Injective (γ i))
    (hmeet : ∀ i j : Fin (n + 1), i < j →
      range (γ i) ∩ range (γ j) = if (i : ℕ) + 1 = j then {c i.succ} else ∅) :
    ∃ γ' : Path (c 0) (c (Fin.last (n + 1))), Injective γ' ∧ range γ' = ⋃ i, range (γ i) := by
  induction n with
  | zero => exact ⟨γ 0, hγ 0, by ext; simp [Fin.exists_fin_one]⟩
  | succ n ih =>
    -- Concatenate the first `n + 1` arcs, then append the last one.
    obtain ⟨δ, hδ, hδr⟩ := ih (c ∘ Fin.castSucc) (fun i ↦ γ i.castSucc) (fun i ↦ hγ _)
      fun i j hij ↦ by
        have h := hmeet i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hij)
        simp only [Fin.val_castSucc] at h
        exact h
    -- Only the arc just before the last one meets it, at their common end.
    have hlast : range δ ∩ range (γ (Fin.last (n + 1))) = {c (Fin.last (n + 1)).castSucc} := by
      ext z
      simp only [hδr, iUnion_inter, mem_iUnion, mem_singleton_iff]
      constructor
      · rintro ⟨i, hi⟩
        rw [hmeet i.castSucc (Fin.last (n + 1)) (Fin.castSucc_lt_last i)] at hi
        split_ifs at hi with hin
        · obtain rfl : i = Fin.last n := Fin.ext (by simpa using hin)
          exact hi
        · exact absurd hi (notMem_empty z)
      · rintro rfl
        refine ⟨Fin.last n, ?_⟩
        rw [hmeet _ _ (Fin.castSucc_lt_last _)]
        split_ifs with h
        · exact mem_singleton _
        · exact absurd (by simp) h
    refine ⟨δ.trans (γ (Fin.last (n + 1))), injective_trans hδ (hγ _) hlast,
      (Path.trans_range _ _).trans ?_⟩
    rw [hδr, iUnion_fin_add_one_eq_iUnion_castSucc fun i ↦ range (γ i)]
    rfl

/-- **Finitely many paths near a point.** Every neighbourhood `W` of a point `x` of a Hausdorff
space contains an open neighbourhood `O` of `x` such that, whenever one of finitely many paths `γ a`
is in `O` at a time `t`, it passes through `x` at some time `t₀` and stays in `W` between `t₀` and
`t`. -/
theorem exists_isOpen_forall_uIcc_subset {ι : Type*} [T2Space X] [Finite ι]
    (γ : ι → C(unitInterval, X)) {x : X} {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ O ⊆ W ∧
      ∀ a t, γ a t ∈ O → ∃ t₀, γ a t₀ = x ∧ ∀ s ∈ uIcc t₀ t, γ a s ∈ W := by
  let N (a : ι) : Set unitInterval :=
    ⋃ t₀ ∈ γ a ⁻¹' {x}, connectedComponentIn (γ a ⁻¹' interior W) t₀
  have hN (a) : IsOpen (N a) := isOpen_biUnion fun t₀ _ ↦
    (isOpen_interior.preimage (γ a).continuous).connectedComponentIn
  have hx : x ∈ interior W := mem_interior_iff_mem_nhds.2 hW
  refine ⟨interior W ∩ ⋂ a, (γ a '' (N a)ᶜ)ᶜ, isOpen_interior.inter (isOpen_iInter_of_finite
    fun a ↦ ((hN a).isClosed_compl.isCompact.image (γ a).continuous).isClosed.isOpen_compl),
    ⟨hx, mem_iInter.2 ?_⟩, fun y hy ↦ interior_subset hy.1, fun a t ht ↦ ?_⟩
  · rintro a ⟨s, hs, hsx⟩
    exact hs (mem_biUnion (x := s) hsx (mem_connectedComponentIn (by
      rw [mem_preimage, hsx]; exact hx)))
  · have ht' : t ∈ N a := by
      by_contra h
      exact mem_iInter.1 ht.2 a ⟨t, h, rfl⟩
    obtain ⟨t₀, ht₀, htc⟩ := mem_iUnion₂.1 ht'
    have ht₀x : γ a t₀ = x := ht₀
    refine ⟨t₀, ht₀x, fun s hs ↦ interior_subset (connectedComponentIn_subset
      (γ a ⁻¹' interior W) t₀ (isPreconnected_connectedComponentIn.ordConnected.uIcc_subset
        (mem_connectedComponentIn ?_) htc hs))⟩
    rw [mem_preimage, ht₀x]
    exact hx

end Path

/-- **A copy of the unit interval is an arc.** A subset `A` homeomorphic to the unit interval is
the range of an injective path between the points corresponding to `0` and `1`, namely
`t ↦ e.symm t`. No separation hypothesis is needed. -/
theorem Homeomorph.exists_injective_path_range_eq {X : Type*} [TopologicalSpace X] {A : Set X}
    (e : A ≃ₜ unitInterval) :
    ∃ γ : Path (e.symm 0 : X) (e.symm 1), Injective γ ∧ range γ = A :=
  ⟨⟨⟨fun t ↦ e.symm t, continuous_subtypeVal.comp e.symm.continuous⟩, rfl, rfl⟩,
    Subtype.val_injective.comp e.symm.injective, by
      ext z
      refine ⟨?_, fun hz ↦ ⟨e ⟨z, hz⟩, by simp⟩⟩
      rintro ⟨t, rfl⟩
      exact (e.symm t).property⟩

/-- **Arcs from `x` to `y` are the copies of the unit interval with ends `x` and `y`.** If the
range of every path in `X` is closed, a subset `A` is the range of an injective path from `x` to `y`
exactly when there is a homeomorphism from `A` onto the unit interval carrying `x` to `0` and `y` to
`1`. In a Hausdorff space this is `Path.exists_injective_path_range_eq_iff_exists_homeomorph`. -/
theorem Path.exists_injective_path_range_eq_iff_exists_homeomorph_of_isClosed_range
    {X : Type*} [TopologicalSpace X] (hX : ∀ (a b : X) (γ : Path a b), IsClosed (range γ))
    {x y : X} {A : Set X} :
    (∃ γ : Path x y, Injective γ ∧ range γ = A) ↔
      ∃ e : A ≃ₜ unitInterval, (e.symm 0 : X) = x ∧ (e.symm 1 : X) = y := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    -- The inverse of the closed embedding `γ`, onto its range, carries `γ t` to `t`.
    let e := (isClosedEmbedding_of_isClosed_range hX hγ).isEmbedding.toHomeomorph
    exact ⟨e.symm, by simp [e], by simp [e]⟩
  · rintro ⟨e, rfl, rfl⟩
    exact e.exists_injective_path_range_eq
