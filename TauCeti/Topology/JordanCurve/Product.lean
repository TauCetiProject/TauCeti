/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.Topology.JordanCurve.Sides
import TauCeti.Topology.Connected.Arcwise
import TauCeti.Topology.JordanCurve.Path
import TauCeti.Topology.Path.Basic

/-!
# Arcs in a factor of a product with the line that has Jordan separation

Let `T` be a Hausdorff space such that the product `ℝ × T` has Jordan separation. This happens for
a small enough section `S` of a flow on a surface: its flow box is homeomorphic to `(-ε, ε) × S`,
hence to `ℝ × S`, and is an open subset of a chart domain, which has Jordan separation. This file
shows that `T` is then one-dimensional in the following sense.

For an injective path `κ` in `T` from `a` to `b`, the boundary of the rectangle
`[0, 1] × range κ` is a Jordan curve in `ℝ × T`, made of the two vertical arcs `{0} × range κ`,
`{1} × range κ` and the two horizontal segments `[0, 1] × {a}`, `[0, 1] × {b}`. Fix a pair of
sides of this curve. For a point `q` of the interior of `κ`, the points `(-1, q)` and `(1 / 2, q)`
lie on different sides, since otherwise all points near `(0, q)` off the curve would lie on one
side; so the same holds for the points `s` near `q`, and such an `s` lies on `κ`, since otherwise
the whole line `ℝ × {s}` would miss the curve. Hence the interior of `κ` is open. A point of the
curve also cannot have a neighbourhood whose part off the curve lies in a preconnected set
disjoint from the curve; applied at the middle of the bottom segment, this shows that no
neighbourhood of `a` lies in the range of `κ`. Together with local path connectedness these give,
through every point of `T` that is not isolated, an arc whose interior is open in `T`.

## Main results

* `TauCeti.isOpen_image_Ioo_of_hasJordanSeparation_prod`: the interior `κ '' Ioo 0 1` of an arc
  `κ` of `T` is open in `T`.
* `TauCeti.range_notMem_nhds_source_of_hasJordanSeparation_prod`: the range of an arc is not a
  neighbourhood of its starting point.
* `TauCeti.exists_injective_path_isOpen_image_Ioo_of_hasJordanSeparation_prod`: if `T` is also
  locally path connected, every point of `T` that is not isolated lies in the interior of an arc
  whose interior is open in `T`.

## References

* O. Hájek, *Sections of dynamical systems in E²*, Czechoslovak Math. J. 15 (1965), 205–211,
  Theorem 1, p. 207, for locally connected continuum sections on a 2-manifold, proved there by a
  different argument.
-/

public section

open Function Set Topology

namespace TauCeti

variable {T : Type*}

/-- The two arcs from `(0, a)` to `(1, b)` along the boundary of the rectangle `[0, 1] × K`, the
left edge followed by the top edge and the bottom edge followed by the right edge, meet exactly
at their endpoints. -/
private theorem rectangle_inter {K : Set T} {a b : T} (hab : a ≠ b) (ha : a ∈ K) (hb : b ∈ K) :
    ({0} ×ˢ K ∪ Icc 0 1 ×ˢ {b}) ∩ (Icc 0 1 ×ˢ {a} ∪ {1} ×ˢ K) =
      ({(0, a), (1, b)} : Set (ℝ × T)) := by
  ext ⟨x, y⟩
  simp only [mem_inter_iff, mem_union, mem_prod, mem_singleton_iff, mem_insert_iff,
    Prod.mk.injEq, mem_Icc]
  constructor
  · rintro ⟨h₁ | h₁, h₂ | h₂⟩
    · exact Or.inl ⟨h₁.1, h₂.2⟩
    · exact absurd (h₁.1.symm.trans h₂.1) zero_ne_one
    · exact absurd (h₂.2.symm.trans h₁.2) hab
    · exact Or.inr ⟨h₂.1, h₁.2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl ⟨rfl, ha⟩, Or.inl ⟨⟨le_rfl, zero_le_one⟩, rfl⟩⟩
    · exact ⟨Or.inr ⟨⟨zero_le_one, le_rfl⟩, rfl⟩, Or.inr ⟨rfl, hb⟩⟩

variable [TopologicalSpace T]

/-- A preconnected piece `I × {s}` of a horizontal line in `ℝ × T` that misses a set `J` with a
pair of sides `A`, `B` does not meet both sides. -/
private theorem notMem_right_of_prod_singleton {J A B : Set (ℝ × T)} (h : IsSidePair J A B)
    {I : Set ℝ} {s : T} (hI : IsPreconnected I) (hIs : ∀ t ∈ I, (t, s) ∉ J) {t t' : ℝ}
    (ht : t ∈ I) (ht' : t' ∈ I) (hA : (t, s) ∈ A) : (t', s) ∉ B := by
  have hdisj : Disjoint (I ×ˢ {s}) J := by
    rw [disjoint_left]
    rintro ⟨u, s'⟩ ⟨hu, rfl : s' = s⟩
    exact hIs u hu
  exact h.disjoint.notMem_of_mem_left (h.subset_left (hI.prod isPreconnected_singleton) hdisj
    ⟨_, ⟨ht, mem_singleton s⟩, hA⟩ ⟨ht', mem_singleton s⟩)

variable [T2Space T]

/-- The boundary of the rectangle `[0, 1] × range κ` in `ℝ × T`, for an injective path `κ` from `a`
to `b`, is a Jordan curve. -/
private theorem isJordanCurve_rectangle {a b : T} {κ : Path a b} (hκ : Injective κ) :
    IsJordanCurve ({0, 1} ×ˢ range κ ∪ Icc 0 1 ×ˢ {a, b} : Set (ℝ × T)) := by
  have hab : a ≠ b := fun h ↦ zero_ne_one (α := unitInterval) (hκ (by simpa using h))
  -- The edges: `κ` at the times `0` and `1`, and the unit interval of times at `a` and at `b`.
  let σ : Path (0 : ℝ) 1 :=
    { toFun := (↑), continuous_toFun := continuous_subtypeVal, source' := rfl, target' := rfl }
  have hvert : ∀ c : ℝ, range ((Path.refl c).prod κ) = {c} ×ˢ range κ := fun c ↦ by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨t, h⟩
      simp only [Path.prod_coe, Path.refl_apply, Prod.mk.injEq] at h
      exact ⟨h.1.symm, t, h.2⟩
    · rintro ⟨rfl, t, rfl⟩
      exact ⟨t, rfl⟩
  have hhor : ∀ d : T, range (σ.prod (Path.refl d)) = Icc 0 1 ×ˢ {d} := fun d ↦ by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨t, h⟩
      simp only [Path.prod_coe, Path.refl_apply, Prod.mk.injEq] at h
      exact ⟨h.1 ▸ t.property, h.2.symm⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hvinj : ∀ c : ℝ, Injective ((Path.refl c).prod κ) := fun c s t h ↦
    hκ (congrArg Prod.snd h)
  have hhinj : ∀ d : T, Injective (σ.prod (Path.refl d)) := fun d s t h ↦
    Subtype.val_injective (congrArg Prod.fst h)
  -- The left edge followed by the top edge, and the bottom edge followed by the right edge, are
  -- arcs from `(0, a)` to `(1, b)` that meet exactly at their endpoints.
  let γ := ((Path.refl (0 : ℝ)).prod κ).trans (σ.prod (Path.refl b))
  let δ := (σ.prod (Path.refl a)).trans ((Path.refl (1 : ℝ)).prod κ)
  have hγ : Injective γ := Path.injective_trans (hvinj 0) (hhinj b) (by
    rw [hvert, hhor]; ext ⟨x, y⟩; simp only [mem_inter_iff, mem_prod, mem_singleton_iff]
    constructor
    · rintro ⟨⟨rfl, -⟩, -, rfl⟩; rfl
    · rintro ⟨⟩; exact ⟨⟨rfl, κ.target_mem_range⟩, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hδ : Injective δ := Path.injective_trans (hhinj a) (hvinj 1) (by
    rw [hvert, hhor]; ext ⟨x, y⟩; simp only [mem_inter_iff, mem_prod, mem_singleton_iff]
    constructor
    · rintro ⟨⟨-, rfl⟩, rfl, -⟩; rfl
    · rintro ⟨⟩; exact ⟨⟨⟨zero_le_one, le_rfl⟩, rfl⟩, rfl, κ.source_mem_range⟩)
  have hrγ : range γ = {0} ×ˢ range κ ∪ Icc 0 1 ×ˢ {b} := by rw [Path.trans_range, hvert, hhor]
  have hrδ : range δ = Icc 0 1 ×ˢ {a} ∪ {1} ×ˢ range κ := by rw [Path.trans_range, hvert, hhor]
  have hunion : range γ ∪ range δ = {0, 1} ×ˢ range κ ∪ Icc 0 1 ×ˢ {a, b} := by
    rw [hrγ, hrδ]
    ext ⟨x, y⟩
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  exact hunion ▸ isJordanCurve_range_union_range_of_inter_eq_pair hγ hδ
    (hrγ ▸ hrδ ▸ rectangle_inter hab κ.source_mem_range κ.target_mem_range)

variable [HasJordanSeparation (ℝ × T)]

/-- **The interior of an arc is open.** If `ℝ × T` has Jordan separation, the image `κ '' Ioo 0 1`
of the open unit interval under an injective path `κ` in `T` is open in `T`. -/
theorem isOpen_image_Ioo_of_hasJordanSeparation_prod {a b : T} {κ : Path a b}
    (hκ : Injective κ) : IsOpen (κ '' Ioo 0 1) := by
  rw [Path.image_Ioo_eq_range_sdiff_endpoints hκ, isOpen_iff_mem_nhds]
  rintro q ⟨hqK, hqab⟩
  set Γ : Set (ℝ × T) := {0, 1} ×ˢ range κ ∪ Icc 0 1 ×ˢ {a, b}
  obtain ⟨A, B, hAB⟩ := (isJordanCurve_rectangle hκ).exists_isSidePair
  -- Three pieces of horizontal lines miss `Γ`: the left half lines, the lines through points off
  -- `range κ`, and the open segments between the vertical edges away from `a` and `b`.
  have hneg : ∀ s : T, ∀ t ∈ Iio (0 : ℝ), (t, s) ∉ Γ := by
    rintro s t ht (⟨rfl | rfl, -⟩ | ⟨⟨h, -⟩, -⟩) <;> linarith [mem_Iio.1 ht]
  have hoff : ∀ s ∉ range κ, ∀ t ∈ (univ : Set ℝ), (t, s) ∉ Γ := by
    rintro s hs t - (⟨-, h⟩ | ⟨-, rfl | rfl⟩)
    exacts [hs h, hs κ.source_mem_range, hs κ.target_mem_range]
  have hmid : ∀ s ∉ ({a, b} : Set T), ∀ t ∈ Ioo (0 : ℝ) 1, (t, s) ∉ Γ := by
    rintro s hs t ht (⟨rfl | rfl, -⟩ | ⟨-, h⟩)
    exacts [ht.1.false, ht.2.false, hs h]
  have hq₁ : ((-1 : ℝ), q) ∈ A ∪ B := by rw [hAB.union_eq]; exact hneg q _ (by norm_num)
  have hq₂ : ((1 / 2 : ℝ), q) ∈ A ∪ B := by rw [hAB.union_eq]; exact hmid q hqab _ (by norm_num)
  -- If `(-1, q)` and `(1 / 2, q)` were on the same side, so would be every point near `(0, q)`
  -- off `Γ`, although `(0, q)` is on `Γ`.
  have same : ∀ {A' B' : Set (ℝ × T)}, IsSidePair Γ A' B' → ((-1 : ℝ), q) ∈ A' →
      ((1 / 2 : ℝ), q) ∈ A' → False := by
    intro A' B' h h₁ h₂
    have hU : Ioo (-1 : ℝ) 1 ×ˢ ({s | ((-1 : ℝ), s) ∈ A'} ∩ {s | ((1 / 2 : ℝ), s) ∈ A'} ∩
        ({a, b} : Set T)ᶜ) ∈ 𝓝 ((0 : ℝ), q) :=
      prod_mem_nhds (Ioo_mem_nhds (by norm_num) zero_lt_one) (Filter.inter_mem (Filter.inter_mem
        ((h.isOpen_left.preimage (Continuous.prodMk_right _)).mem_nhds h₁)
        ((h.isOpen_left.preimage (Continuous.prodMk_right _)).mem_nhds h₂))
        ((Set.toFinite {a, b}).isClosed.isOpen_compl.mem_nhds hqab))
    obtain ⟨⟨t, s⟩, ⟨ht, ⟨hs₁, hs₂⟩, hsab⟩, hB⟩ :=
      h.inter_right_nonempty_of_mem_nhds (mem_union_left _ ⟨mem_insert _ _, hqK⟩) hU
    rcases lt_trichotomy t 0 with htn | rfl | htp
    · exact notMem_right_of_prod_singleton h isPreconnected_Iio (hneg s) neg_one_lt_zero htn hs₁ hB
    · have hsK : s ∉ range κ := fun hsK ↦
        h.disjoint_right.notMem_of_mem_left hB (mem_union_left _ ⟨mem_insert _ _, hsK⟩)
      exact notMem_right_of_prod_singleton h isPreconnected_univ (hoff s hsK) trivial trivial hs₁ hB
    · exact notMem_right_of_prod_singleton h isPreconnected_Ioo (hmid s hsab) (by norm_num)
        ⟨htp, ht.2⟩ hs₂ hB
  -- So they are on different sides, and then so are `(-1, s)` and `(1 / 2, s)` for every `s` near
  -- `q`; such an `s` is on `κ`, since otherwise the whole line through it would miss `Γ`.
  have opp : ∀ {A' B' : Set (ℝ × T)}, IsSidePair Γ A' B' → ((-1 : ℝ), q) ∈ A' →
      ((1 / 2 : ℝ), q) ∈ B' → range κ \ {a, b} ∈ 𝓝 q := by
    intro A' B' h h₁ h₂
    filter_upwards [(h.isOpen_left.preimage (Continuous.prodMk_right _)).mem_nhds h₁,
      (h.isOpen_right.preimage (Continuous.prodMk_right _)).mem_nhds h₂,
      (Set.toFinite {a, b}).isClosed.isOpen_compl.mem_nhds hqab] with s hs₁ hs₂ hsab
    exact ⟨of_not_not fun hsK ↦ notMem_right_of_prod_singleton h isPreconnected_univ (hoff s hsK)
      trivial trivial hs₁ hs₂, hsab⟩
  rcases hq₁ with h₁ | h₁ <;> rcases hq₂ with h₂ | h₂
  exacts [(same hAB h₁ h₂).elim, opp hAB h₁ h₂, opp hAB.symm h₁ h₂, (same hAB.symm h₁ h₂).elim]

/-- **An arc does not contain a neighbourhood of its starting point.** If `ℝ × T` has Jordan
separation, the range of an injective path `κ` in `T` from `a` is not a neighbourhood of `a`. -/
theorem range_notMem_nhds_source_of_hasJordanSeparation_prod {a b : T} {κ : Path a b}
    (hκ : Injective κ) : range κ ∉ 𝓝 a := by
  -- Otherwise the points near the middle `(1 / 2, a)` of the bottom edge of the rectangle
  -- `[0, 1] × range κ` and off its boundary would all lie in the interior of the rectangle.
  intro hK
  obtain ⟨A, B, hAB⟩ := (isJordanCurve_rectangle hκ).exists_isSidePair
  have hint : κ '' Ioo 0 1 = range κ \ {a, b} := Path.image_Ioo_eq_range_sdiff_endpoints hκ
  refine hAB.not_sdiff_subset_of_isPreconnected (p := (1 / 2, a)) (s := Ioo 0 1 ×ˢ range κ)
    (M := Ioo 0 1 ×ˢ (κ '' Ioo 0 1)) (Or.inr ⟨by norm_num, Or.inl rfl⟩)
    (prod_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num)) hK)
    (isPreconnected_Ioo.prod (isPreconnected_Ioo.image _ κ.continuous.continuousOn)) ?_ ?_
  · rw [hint, disjoint_left]
    rintro ⟨t, s⟩ ⟨ht, hsK, hsab⟩ (⟨ht01, -⟩ | ⟨-, hsab'⟩)
    · rcases ht01 with rfl | rfl
      exacts [ht.1.false, ht.2.false]
    · exact hsab hsab'
  · rintro ⟨t, s⟩ ⟨⟨ht, hsK⟩, hΓ⟩
    exact ⟨ht, hint ▸ ⟨hsK, fun hsab ↦ hΓ (Or.inr ⟨Ioo_subset_Icc_self ht, hsab⟩)⟩⟩

/-- **Arcs through the points of `T`.** If `ℝ × T` has Jordan separation and `T` is locally path
connected, every point `p` of `T` that is not isolated lies in the interior `κ '' Ioo 0 1` of an
injective path `κ` in `T`, and this interior is open in `T`. -/
theorem exists_injective_path_isOpen_image_Ioo_of_hasJordanSeparation_prod
    [LocallyPathConnectedSpace T] {p : T} (hp : ¬IsOpen {p}) :
    ∃ (x y : T) (κ : Path x y), Injective κ ∧ p ∈ κ '' Ioo 0 1 ∧ IsOpen (κ '' Ioo 0 1) := by
  -- A first arc `κ₁` from `p` to a point `q₁ ≠ p` of its path component.
  obtain ⟨q₁, hq₁, hq₁p⟩ : ∃ q₁ ∈ pathComponentIn univ p, q₁ ≠ p := by
    by_contra! h
    refine hp ((eq_singleton_iff_unique_mem.2 ⟨mem_pathComponentIn_self (mem_univ p), h⟩) ▸
      isOpen_univ.pathComponentIn p)
  obtain ⟨κ₁, hκ₁, -⟩ := hq₁.exists_injective_path hq₁p.symm
  -- Since `κ₁` is not a neighbourhood of `p`, there is a point `q₂` off it, joined to `p` by an
  -- arc `ρ₁` that avoids `q₁`.
  have hN' : pathComponentIn {q₁}ᶜ p ∈ 𝓝 p :=
    pathComponentIn_mem_nhds (isOpen_compl_singleton.mem_nhds hq₁p.symm)
  obtain ⟨q₂, hq₂, hq₂K⟩ : ∃ q₂ ∈ pathComponentIn {q₁}ᶜ p, q₂ ∉ range κ₁ := by
    by_contra! h
    exact range_notMem_nhds_source_of_hasJordanSeparation_prod hκ₁ (Filter.mem_of_superset hN' h)
  have hq₂p : q₂ ≠ p := fun h ↦ hq₂K (h ▸ κ₁.source_mem_range)
  obtain ⟨ρ₁, hρ₁, hρ₁q⟩ := hq₂.symm.exists_injective_path hq₂p
  -- The initial piece `ρ` of `ρ₁` up to its first point `z` on `κ₁`.
  obtain ⟨z, hzK, ρ, hρ, hρρ₁, hρK⟩ := Path.exists_injective_path_range_subset_inter_eq_singleton
    hρ₁ (isCompact_range κ₁.continuous).isClosed hq₂K ⟨p, ρ₁.target_mem_range, κ₁.source_mem_range⟩
  -- The first point is `p`: an interior point of `κ₁` has a neighbourhood inside `κ₁`, and `ρ`
  -- reaches `z` from outside `κ₁`.
  obtain rfl : p = z := by
    by_contra hpz
    have hzq₁ : z ≠ q₁ := fun h ↦ hρ₁q (hρρ₁ ρ.target_mem_range) (h ▸ rfl)
    have hopen : IsOpen (ρ ⁻¹' (κ₁ '' Ioo 0 1)) :=
      (isOpen_image_Ioo_of_hasJordanSeparation_prod hκ₁).preimage ρ.continuous
    have hsub : ρ ⁻¹' (κ₁ '' Ioo 0 1) = {1} := by
      refine Subset.antisymm (fun r hr ↦ hρ ?_) ?_
      · have : ρ r ∈ range ρ ∩ range κ₁ := ⟨mem_range_self r, image_subset_range _ _ hr⟩
        rw [hρK] at this
        rw [this, ρ.target]
      · rw [singleton_subset_iff, mem_preimage, ρ.target,
          Path.image_Ioo_eq_range_sdiff_endpoints hκ₁]
        exact ⟨hzK, by simp [Ne.symm hpz, hzq₁]⟩
    rw [hsub] at hopen
    rcases isClopen_iff.1 ⟨isClosed_singleton, hopen⟩ with h | h
    · exact (singleton_nonempty _).ne_empty h
    · exact zero_ne_one (α := unitInterval) (mem_singleton_iff.1 (h ▸ mem_univ 0))
  -- The arc `κ₁` backwards followed by `ρ` backwards passes through `p` at time `1 / 2`.
  have hκ : Injective (κ₁.symm.trans ρ.symm) := Path.injective_trans
    (Path.injective_symm_iff.2 hκ₁) (Path.injective_symm_iff.2 hρ)
    (by rw [Path.symm_range, Path.symm_range, inter_comm, hρK])
  refine ⟨q₁, q₂, κ₁.symm.trans ρ.symm, hκ, ⟨⟨1 / 2, by norm_num, by norm_num⟩,
    ⟨Subtype.coe_lt_coe.1 (by norm_num), Subtype.coe_lt_coe.1 (by norm_num)⟩, ?_⟩,
    isOpen_image_Ioo_of_hasJordanSeparation_prod hκ⟩
  norm_num [Path.trans_apply]

end TauCeti
