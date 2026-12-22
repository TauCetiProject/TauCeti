/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Convergence.Basic
public import TauCeti.Topology.Algebra.GroupAction.Parabolic
public import Mathlib.Topology.Separation.Hausdorff

/-!
# The convergence property

A set `Φ` of elements of a group acting on a topological space `Y` is *collapsing* for a pair
`(a, b)` of points if, for all compact sets `K` and `L` with `a ∉ K` and `b ∉ L`, only finitely
many elements of `Φ` move `K` to meet `L`. On a compact Hausdorff space this says that the elements
of `Φ` converge to the constant `b` locally uniformly on the complement of `a`. The group has the
*convergence property* if each of its infinite subsets contains an infinite collapsing subset.

The convergence property is the form in which the dynamics of a convergence action is used. It
implies that the action is a convergence action, on every Hausdorff space.

## Main declarations

* `TauCeti.IsCollapsing`, `TauCeti.HasConvergenceProperty`: collapsing sets and the convergence
  property.
* `TauCeti.isCollapsing_iff_tendsto`: collapsing as locally uniform convergence to a constant.
* `TauCeti.HasConvergenceProperty.isConvergenceAction`: the convergence property makes an action a
  convergence action.
* `TauCeti.isCollapsing_stabilizer_iff`: the stabilizer of `p` is collapsing for `(p, p)` exactly
  when it acts properly discontinuously on the complement of `p`.

## References

* B. H. Bowditch, *Convergence groups and configuration spaces*, in Geometric Group Theory Down
  Under (1999), §1.
-/

public section

open Filter Function Set Topology
open scoped Pointwise

namespace TauCeti

variable {G Y : Type*} [Group G] [MulAction G Y] [TopologicalSpace Y] {Φ Ψ : Set G} {a b : Y}

/-- A set `Φ` of group elements is collapsing for the pair `(a, b)` if, for all compact sets `K`
and `L` with `a ∉ K` and `b ∉ L`, only finitely many elements of `Φ` move `K` to meet `L`. -/
def IsCollapsing (Φ : Set G) (a b : Y) : Prop :=
  ∀ K L : Set Y, IsCompact K → IsCompact L → a ∉ K → b ∉ L →
    {g | g ∈ Φ ∧ ((g • ·) '' K ∩ L).Nonempty}.Finite

/-- A group has the convergence property on `Y` if each of its infinite subsets contains an infinite
subset that is collapsing for some pair of points. -/
def HasConvergenceProperty (G Y : Type*) [Group G] [MulAction G Y] [TopologicalSpace Y] : Prop :=
  ∀ Φ : Set G, Φ.Infinite → ∃ Ψ ⊆ Φ, Ψ.Infinite ∧ ∃ a b : Y, IsCollapsing Ψ a b

/-- The defining characterization of a collapsing set. -/
theorem isCollapsing_def : IsCollapsing Φ a b ↔
    ∀ K L : Set Y, IsCompact K → IsCompact L → a ∉ K → b ∉ L →
      {g | g ∈ Φ ∧ ((g • ·) '' K ∩ L).Nonempty}.Finite :=
  Iff.rfl

/-- The defining characterization of the convergence property. -/
theorem hasConvergenceProperty_def : HasConvergenceProperty G Y ↔
    ∀ Φ : Set G, Φ.Infinite → ∃ Ψ ⊆ Φ, Ψ.Infinite ∧ ∃ a b : Y, IsCollapsing Ψ a b :=
  Iff.rfl

/-- Subsets of collapsing sets are collapsing. -/
theorem IsCollapsing.mono (h : IsCollapsing Φ a b) (hΨ : Ψ ⊆ Φ) : IsCollapsing Ψ a b :=
  fun K L hK hL ha hb ↦ (h K L hK hL ha hb).subset fun _ hg ↦ ⟨hΨ hg.1, hg.2⟩

/-- A finite set is collapsing for every pair of points. -/
theorem _root_.Set.Finite.isCollapsing (hΦ : Φ.Finite) (a b : Y) : IsCollapsing Φ a b :=
  fun _ _ _ _ _ _ ↦ hΦ.subset fun _ hg ↦ hg.1

/-- The inverses of a collapsing set for `(a, b)` form a collapsing set for `(b, a)`. -/
theorem IsCollapsing.inv (h : IsCollapsing Φ a b) : IsCollapsing Φ⁻¹ b a := by
  intro K L hK hL hb ha
  refine (h L K hL hK ha hb).inv.subset ?_
  rintro g ⟨hg, _, ⟨y, hy, rfl⟩, hgy⟩
  exact ⟨hg, y, ⟨g • y, hgy, inv_smul_smul g y⟩, hy⟩

/-- A set is collapsing for `(a, b)` exactly when its inverse is collapsing for `(b, a)`. -/
@[simp]
theorem isCollapsing_inv_iff : IsCollapsing Φ⁻¹ a b ↔ IsCollapsing Φ b a :=
  ⟨fun h ↦ inv_inv Φ ▸ h.inv, IsCollapsing.inv⟩

/-- Translating a collapsing set for `(a, b)` on the left by a homeomorphism `g` gives a collapsing
set for `(a, g • b)`. -/
theorem IsCollapsing.smul [ContinuousConstSMul G Y] (h : IsCollapsing Φ a b) (g : G) :
    IsCollapsing (g • Φ) a (g • b) := by
  intro K L hK hL ha hb
  refine ((h K (g⁻¹ • L) hK (hL.smul g⁻¹) ha (by rwa [mem_inv_smul_set_iff])).smul_set
    (a := g)).subset ?_
  rintro _ ⟨⟨k, hk, rfl⟩, _, ⟨y, hy, rfl⟩, hgy⟩
  refine ⟨k, ⟨hk, k • y, ⟨y, hy, rfl⟩, ?_⟩, rfl⟩
  simpa [mem_inv_smul_set_iff, mul_smul] using hgy

/-- On a compact Hausdorff space, a set `Φ` is collapsing for `(a, b)` exactly when its elements
converge to the constant `b`, locally uniformly on the complement of `a`. -/
theorem isCollapsing_iff_tendsto [CompactSpace Y] [T2Space Y] :
    IsCollapsing Φ a b ↔ ∀ x ≠ a,
      Tendsto (fun p : G × Y ↦ p.1 • p.2) ((cofinite ⊓ 𝓟 Φ) ×ˢ 𝓝 x) (𝓝 b) := by
  constructor
  · intro h x hx
    refine tendsto_def.2 fun U hU ↦ ?_
    obtain ⟨N, hN, hNa, hNc⟩ := local_compact_nhds (isOpen_ne.mem_nhds hx)
    have hfin := h N (interior U)ᶜ hNc isOpen_interior.isClosed_compl.isCompact
      (fun ha ↦ hNa ha rfl) (not_not_intro (mem_interior_iff_mem_nhds.2 hU))
    have hev : ∀ᶠ g in cofinite ⊓ 𝓟 Φ, ∀ y ∈ N, g • y ∈ U := by
      refine eventually_inf_principal.2 (hfin.eventually_cofinite_notMem.mono ?_)
      intro g hg hgΦ y hy
      by_contra hU'
      exact hg ⟨hgΦ, g • y, ⟨y, hy, rfl⟩, fun hi ↦ hU' (interior_subset hi)⟩
    filter_upwards [prod_mem_prod hev hN] with p hp using hp.1 p.2 hp.2
  · intro h K L hK hL ha hb
    have hprod : {p : G × Y | p.1 • p.2 ∈ Lᶜ} ∈ (cofinite ⊓ 𝓟 Φ) ×ˢ 𝓝ˢ K :=
      hK.mem_prod_nhdsSet_of_forall fun x hx ↦
        h x (ne_of_mem_of_not_mem hx ha) (hL.isClosed.isOpen_compl.mem_nhds hb)
    have hev : ∀ᶠ g in cofinite ⊓ 𝓟 Φ, ∀ y ∈ K, g • y ∈ Lᶜ :=
      (Eventually.curry hprod).mono fun _ hg ↦ hg.self_of_nhdsSet
    refine (eventually_cofinite.1 (eventually_inf_principal.1 hev)).subset ?_
    rintro g ⟨hg, _, ⟨y, hy, rfl⟩, hgy⟩ hall
    exact hall hg y hy hgy

/-- On a compact space, the elements of a collapsing set for `(a, b)` move every point other than
`a` towards `b`. -/
theorem IsCollapsing.tendsto_smul [CompactSpace Y] (h : IsCollapsing Φ a b) {x : Y} (hx : x ≠ a) :
    Tendsto (fun g : G ↦ g • x) (cofinite ⊓ 𝓟 Φ) (𝓝 b) := by
  refine tendsto_def.2 fun U hU ↦ eventually_inf_principal.2 ?_
  refine (h {x} (interior U)ᶜ isCompact_singleton isOpen_interior.isClosed_compl.isCompact
    hx.symm (not_not_intro (mem_interior_iff_mem_nhds.2 hU))).eventually_cofinite_notMem.mono ?_
  intro g hg hgΦ
  by_contra hU'
  exact hg ⟨hgΦ, g • x, ⟨x, rfl, rfl⟩, fun hi ↦ hU' (interior_subset hi)⟩

/-- For a compact set `K` of a Hausdorff space and points `x ≠ a`, some compact set misses `a` and
contains all points of `K` close to `x`. -/
private theorem exists_isCompact_notMem_eventually [T2Space Y] {K : Set Y} (hK : IsCompact K)
    {x : Y} (hx : x ≠ a) : ∃ K' : Set Y, IsCompact K' ∧ a ∉ K' ∧ ∀ᶠ y in 𝓝 x, y ∈ K → y ∈ K' := by
  obtain ⟨U, V, hU, hV, hxU, haV, hUV⟩ := t2_separation hx
  exact ⟨K \ V, hK.diff hV, fun h ↦ h.2 haV,
    (hU.eventually_mem hxU).mono fun y hy hyK ↦ ⟨hyK, hUV.notMem_of_mem_left hy⟩⟩

/-- On a Hausdorff space, the convergence property makes an action a convergence action. The maps
`y ↦ g • y` need not be continuous. -/
theorem HasConvergenceProperty.isConvergenceAction [T2Space Y] (h : HasConvergenceProperty G Y) :
    IsConvergenceAction G Y := by
  refine isConvergenceAction_iff.2 fun K L hK hL hKi hLi ↦ ?_
  by_contra hinf
  obtain ⟨Ψ, hΨ, hΨinf, a, b, hab⟩ := h _ hinf
  -- Choose triples `k g ∈ K` with `g • k g ∈ L`, and let them converge along an ultrafilter.
  have hex (g : G) : ∃ t, g ∈ Ψ → t ∈ K ∧ g • t ∈ L := by
    by_cases hg : g ∈ Ψ
    · obtain ⟨_, ⟨t, ht, rfl⟩, hgt⟩ := hΨ hg
      exact ⟨t, fun _ ↦ ⟨ht, hgt⟩⟩
    · exact ⟨fun _ ↦ a, fun hg' ↦ absurd hg' hg⟩
  choose k hk using hex
  have : NeBot (cofinite ⊓ 𝓟 Ψ) := cofinite_inf_principal_neBot_iff.2 hΨinf
  let u : Ultrafilter G := Ultrafilter.of (cofinite ⊓ 𝓟 Ψ)
  have hu : (u : Filter G) ≤ cofinite ⊓ 𝓟 Ψ := Ultrafilter.of_le _
  have huΨ : ∀ᶠ g in (u : Filter G), g ∈ Ψ := hu (mem_inf_of_right (mem_principal_self Ψ))
  obtain ⟨s, hs, hks⟩ := hK.ultrafilter_le_nhds' (u.map k) (huΨ.mono fun g hg ↦ (hk g hg).1)
  obtain ⟨t, ht, hkt⟩ := hL.ultrafilter_le_nhds' (u.map fun g ↦ g • k g)
    (huΨ.mono fun g hg ↦ (hk g hg).2)
  -- Some coordinate of the limits avoids both `a` and `b`.
  obtain ⟨i, hsi, hti⟩ : ∃ i, s i ≠ a ∧ t i ≠ b := by
    have hsa {i j : Fin 3} (hi : s i = a) (hij : j ≠ i) : s j ≠ a := hi ▸ (hKi s hs).ne hij
    have htb {i j : Fin 3} (hi : t i = b) (hij : j ≠ i) : t j ≠ b := hi ▸ (hLi t ht).ne hij
    by_cases h0 : s 0 = a
    · by_cases h1 : t 1 = b
      · exact ⟨2, hsa h0 (by decide), htb h1 (by decide)⟩
      · exact ⟨1, hsa h0 (by decide), h1⟩
    · by_cases h0' : t 0 = b
      · by_cases h1 : s 1 = a
        · exact ⟨2, hsa h1 (by decide), htb h0' (by decide)⟩
        · exact ⟨1, h1, htb h0' (by decide)⟩
      · exact ⟨0, h0, h0'⟩
  obtain ⟨K', hK', haK', hKK'⟩ :=
    exists_isCompact_notMem_eventually (hK.image (continuous_apply i)) hsi
  obtain ⟨L', hL', hbL', hLL'⟩ :=
    exists_isCompact_notMem_eventually (hL.image (continuous_apply i)) hti
  have hks' : Tendsto (fun g ↦ k g i) u (𝓝 (s i)) := ((continuous_apply i).tendsto s).comp hks
  have hkt' : Tendsto (fun g ↦ (g • k g) i) u (𝓝 (t i)) :=
    ((continuous_apply i).tendsto t).comp hkt
  have hnot := hu (mem_inf_of_left (hab K' L' hK' hL' haK' hbL').compl_mem_cofinite)
  obtain ⟨g, hgΨ, hgK, hgL, hg⟩ :=
    (huΨ.and ((hks'.eventually hKK').and ((hkt'.eventually hLL').and hnot))).exists
  exact hg ⟨hgΨ, g • k g i, ⟨k g i, hgK ⟨k g, (hk g hgΨ).1, rfl⟩, rfl⟩,
    hgL ⟨g • k g, (hk g hgΨ).2, rfl⟩⟩

/-- The stabilizer of a point `p` is collapsing for `(p, p)` exactly when it acts properly
discontinuously on the complement of `p`. -/
theorem isCollapsing_stabilizer_iff {p : Y} :
    IsCollapsing (MulAction.stabilizer G p : Set G) p p ↔
      ProperlyDiscontinuousSMul (MulAction.stabilizer G p) (SubMulAction.ofStabilizer G p) := by
  constructor
  · refine fun h ↦ ⟨fun {K L} hK hL ↦ ?_⟩
    have hp (M : Set (SubMulAction.ofStabilizer G p)) : p ∉ ((↑) '' M : Set Y) := by
      rintro ⟨y, -, hy⟩
      exact (SubMulAction.mem_ofStabilizer_iff G p).1 y.property hy
    refine ((h _ _ (hK.image continuous_subtypeVal) (hL.image continuous_subtypeVal) (hp K)
      (hp L)).preimage Subtype.val_injective.injOn).subset ?_
    rintro g ⟨_, ⟨y, hy, rfl⟩, hgy⟩
    exact ⟨g.property, g • (y : Y), ⟨y, ⟨y, hy, rfl⟩, rfl⟩, ⟨g • y, hgy, rfl⟩⟩
  · intro h K L hK hL hpK hpL
    have key {M : Set Y} (hM : IsCompact M) (hpM : p ∉ M) :
        IsCompact ((↑) ⁻¹' M : Set (SubMulAction.ofStabilizer G p)) :=
      IsInducing.subtypeVal.isCompact_preimage' hM fun y hy ↦
        ⟨⟨y, (SubMulAction.mem_ofStabilizer_iff G p).2 (ne_of_mem_of_not_mem hy hpM)⟩, rfl⟩
    refine ((h.finite_disjoint_inter_image (key hK hpK) (key hL hpL)).image
      Subtype.val).subset ?_
    rintro g ⟨hg, _, ⟨y, hy, rfl⟩, hgy⟩
    have hyp := (SubMulAction.mem_ofStabilizer_iff G p).2 (ne_of_mem_of_not_mem hy hpK)
    exact ⟨⟨g, hg⟩, ⟨(⟨g, hg⟩ : MulAction.stabilizer G p) • ⟨y, hyp⟩, ⟨⟨y, hyp⟩, hy, rfl⟩, hgy⟩,
      rfl⟩

/-- If a set containing every element of the group is collapsing, the group has the convergence
property. -/
theorem IsCollapsing.hasConvergenceProperty (h : IsCollapsing (univ : Set G) a b) :
    HasConvergenceProperty G Y :=
  fun Φ hΦ ↦ ⟨Φ, Subset.rfl, hΦ, a, b, h.mono (subset_univ Φ)⟩

/-- A group that fixes a point and acts properly discontinuously on its complement has the
convergence property. For example, this applies to the translations of `ℝ` by integers, acting on
the one-point compactification of `ℝ`. -/
theorem hasConvergenceProperty_of_forall_smul_eq {p : Y} (hp : ∀ g : G, g • p = p)
    [ProperlyDiscontinuousSMul (MulAction.stabilizer G p) (SubMulAction.ofStabilizer G p)] :
    HasConvergenceProperty G Y :=
  IsCollapsing.hasConvergenceProperty (a := p) (b := p) <|
    (isCollapsing_stabilizer_iff.2 inferInstance).mono fun g _ ↦ hp g

end TauCeti
