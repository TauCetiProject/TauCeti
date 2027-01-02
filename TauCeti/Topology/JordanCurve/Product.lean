/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.Topology.JordanCurve.Sides
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Topology.Connected.Arcwise
import TauCeti.Topology.JordanCurve.Path
import TauCeti.Topology.Path.Basic

/-!
# Arcs in a factor of a product with the line that has Jordan separation

Let `T` be a Hausdorff space such that the product `ℝ × T` has Jordan separation. This happens for
the sections of a flow on a surface: a flow box is homeomorphic to `(-ε, ε) × S` for a section `S`,
hence to `ℝ × S`, and it is an open subset of the surface. This file shows that `T` is then
one-dimensional in the following sense.

For an injective path `κ` in `T` from `a` to `b`, the boundary of the rectangle
`[0, 1] × range κ` is a Jordan curve in `ℝ × T`, made of the two vertical arcs `{0} × range κ`,
`{1} × range κ` and the two horizontal segments `[0, 1] × {a}`, `[0, 1] × {b}`. A point of this
curve cannot have a neighbourhood whose part off the curve lies in a preconnected set disjoint
from the curve, since the curve has a pair of sides. Applied at the points of the left vertical
arc, this shows that `T` has no further points near the interior of `κ`; applied at the middle of
the bottom segment, it shows that no neighbourhood of `a` lies in the range of `κ`. Together
with local path connectedness these give, through every point of `T` that is not isolated, an
arc whose interior is open in `T`.

## Main results

* `TauCeti.isOpen_image_Ioo_of_hasJordanSeparation_prod`: the interior `κ '' Ioo 0 1` of an arc
  `κ` of a locally connected `T` is open in `T`.
* `TauCeti.range_notMem_nhds_source_of_hasJordanSeparation_prod`: the range of an arc is not a
  neighbourhood of its starting point.
* `TauCeti.exists_injective_path_isOpen_image_Ioo_of_hasJordanSeparation_prod`: if `T` is also
  locally path connected, every point of `T` that is not isolated lies in the interior of an arc
  whose interior is open in `T`.

## References

* O. Hájek, *Sections of dynamical systems in E²*, Czechoslovak Math. J. 15 (1965), 205–211,
  Theorem 1, p. 207, where sections of flows on 2-manifolds are shown to be arcs by a different
  argument.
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

/-- The points of `Ioo (-1) 1 × N` off the segment `{0} × K` form a preconnected set, for a
preconnected `N` that is not contained in `K`: its two halves `t < 0` and `t > 0` are joined
through the segment `Ioo (-1) 1 × {s₀}` at a point `s₀ ∈ N \ K`. -/
private theorem isPreconnected_Ioo_prod_diff {N K : Set T} (hN : IsPreconnected N) {s₀ : T}
    (hs₀N : s₀ ∈ N) (hs₀K : s₀ ∉ K) :
    IsPreconnected (Ioo (-1 : ℝ) 1 ×ˢ N \ {0} ×ˢ K) := by
  have hpos : Ioo 0 1 ×ˢ N ⊆ Ioo (-1 : ℝ) 1 ×ˢ N \ {0} ×ˢ K := fun y hy ↦
    ⟨⟨⟨by linarith [hy.1.1], hy.1.2⟩, hy.2⟩, fun h ↦ hy.1.1.ne' h.1⟩
  have hneg : Ioo (-1) 0 ×ˢ N ⊆ Ioo (-1 : ℝ) 1 ×ˢ N \ {0} ×ˢ K := fun y hy ↦
    ⟨⟨⟨hy.1.1, by linarith [hy.1.2]⟩, hy.2⟩, fun h ↦ hy.1.2.ne h.1⟩
  have hseg : ∀ s ∈ N, s ∉ K → Ioo (-1) 1 ×ˢ {s} ⊆ Ioo (-1 : ℝ) 1 ×ˢ N \ {0} ×ˢ K := by
    rintro s hs hsK ⟨t, s'⟩ ⟨ht, rfl : s' = s⟩
    exact ⟨⟨ht, hs⟩, fun h ↦ hsK h.2⟩
  have hL : ∀ s : T, IsPreconnected (Ioo (-1 : ℝ) 1 ×ˢ {s}) := fun s ↦
    isPreconnected_Ioo.prod isPreconnected_singleton
  have hmem : ∀ {t : ℝ} {s : T}, t ∈ Ioo (-1) 1 → (t, s) ∈ Ioo (-1) 1 ×ˢ {s} := fun ht ↦ ⟨ht, rfl⟩
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  refine isPreconnected_of_forall (1 / 2, s₀) fun ⟨t, s⟩ ⟨⟨ht, hs⟩, hts⟩ ↦ ?_
  rcases lt_trichotomy t 0 with htn | rfl | htp
  · have h₁ : ((-1 / 2 : ℝ), s₀) ∈ Ioo (-1) 0 ×ˢ N := ⟨by norm_num, hs₀N⟩
    exact ⟨Ioo (-1) 0 ×ˢ N ∪ Ioo (-1) 1 ×ˢ {s₀}, union_subset hneg (hseg s₀ hs₀N hs₀K),
      Or.inr (hmem hhalf), Or.inl ⟨⟨ht.1, htn⟩, hs⟩,
      (isPreconnected_Ioo.prod hN).union _ h₁ (hmem (by norm_num)) (hL s₀)⟩
  · have hsK : s ∉ K := fun hsK ↦ hts ⟨rfl, hsK⟩
    have h₂ : ((1 / 2 : ℝ), s) ∈ Ioo 0 1 ×ˢ N := ⟨by norm_num, hs⟩
    exact ⟨Ioo (-1) 1 ×ˢ {s} ∪ Ioo 0 1 ×ˢ N, union_subset (hseg s hs hsK) hpos,
      Or.inr ⟨by norm_num, hs₀N⟩, Or.inl (hmem ht),
      (hL s).union _ (hmem hhalf) h₂ (isPreconnected_Ioo.prod hN)⟩
  · exact ⟨Ioo 0 1 ×ˢ N, hpos, ⟨by norm_num, hs₀N⟩, ⟨⟨htp, ht.2⟩, hs⟩,
      isPreconnected_Ioo.prod hN⟩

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

/-- **The interior of an arc is open.** If `ℝ × T` has Jordan separation and `T` is locally
connected, the image `κ '' Ioo 0 1` of the open unit interval under an injective path `κ` in `T` is
open in `T`. -/
theorem isOpen_image_Ioo_of_hasJordanSeparation_prod [LocallyConnectedSpace T] {a b : T}
    {κ : Path a b} (hκ : Injective κ) : IsOpen (κ '' Ioo 0 1) := by
  rw [Path.image_Ioo_eq_range_sdiff_endpoints hκ, isOpen_iff_mem_nhds]
  rintro q ⟨hqK, hqab⟩
  obtain ⟨N, ⟨hNo, hqN, hNc⟩, hNab⟩ := (LocallyConnectedSpace.open_connected_basis q).mem_iff.1
    ((Set.toFinite {a, b}).isClosed.isOpen_compl.mem_nhds hqab)
  refine Filter.mem_of_superset (hNo.mem_nhds hqN) fun s₀ hs₀ ↦ ⟨?_, hNab hs₀⟩
  -- A point `s₀` of `N` off the arc would make the points of `Ioo (-1) 1 × N` off the boundary of
  -- the rectangle `[0, 1] × range κ` a preconnected set, but `(0, q)` is on the boundary.
  by_contra hs₀K
  obtain ⟨A, B, hAB⟩ := (isJordanCurve_rectangle hκ).exists_isSidePair
  -- Near the left edge, the boundary of the rectangle is the left edge itself.
  have hΓ : ∀ {t : ℝ} {s : T}, t < 1 → s ∈ N →
      ((t, s) ∈ ({0, 1} ×ˢ range κ ∪ Icc 0 1 ×ˢ {a, b} : Set (ℝ × T)) ↔ t = 0 ∧ s ∈ range κ) := by
    intro t s ht hs
    have hsab := hNab hs
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hsab
    simp [ht.ne, hsab.1, hsab.2]
  refine hAB.not_diff_subset_of_isPreconnected (p := (0, q)) ((hΓ zero_lt_one hqN).2 ⟨rfl, hqK⟩)
    (prod_mem_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one) (hNo.mem_nhds hqN))
    (isPreconnected_Ioo_prod_diff hNc.isPreconnected hs₀ hs₀K) ?_ ?_
  · rw [disjoint_left]
    rintro ⟨t, s⟩ ⟨⟨ht, hs⟩, hts⟩ hΓts
    exact hts ((hΓ ht.2 hs).1 hΓts)
  · rintro ⟨t, s⟩ ⟨⟨ht, hs⟩, hΓts⟩
    exact ⟨⟨ht, hs⟩, fun h ↦ hΓts ((hΓ ht.2 hs).2 h)⟩

/-- **An arc does not contain a neighbourhood of its starting point.** If `ℝ × T` has Jordan
separation, the range of an injective path `κ` in `T` from `a` is not a neighbourhood of `a`. -/
theorem range_notMem_nhds_source_of_hasJordanSeparation_prod {a b : T} {κ : Path a b}
    (hκ : Injective κ) : range κ ∉ 𝓝 a := by
  -- Otherwise the points near the middle `(1 / 2, a)` of the bottom edge of the rectangle
  -- `[0, 1] × range κ` and off its boundary would all lie in the interior of the rectangle.
  intro hK
  obtain ⟨A, B, hAB⟩ := (isJordanCurve_rectangle hκ).exists_isSidePair
  have hint : κ '' Ioo 0 1 = range κ \ {a, b} := Path.image_Ioo_eq_range_sdiff_endpoints hκ
  refine hAB.not_diff_subset_of_isPreconnected (p := (1 / 2, a)) (s := Ioo 0 1 ×ˢ range κ)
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
