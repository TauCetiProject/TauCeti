/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Convergence.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Separation.Hausdorff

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
* `TauCeti.IsCollapsing.of_mulActionHom`: collapsing sets pull back along continuous equivariant
  maps, under conditions on the fibres over the two points, if the map of the acting groups is
  injective on the set.
* `TauCeti.HasConvergenceProperty.of_mulActionHom`: the convergence property pulls back along
  injective continuous maps between nonempty spaces that are equivariant along an injective map of
  the acting groups; in particular it passes to subgroups and is invariant under equivariant
  homeomorphisms.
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

variable {G H Y Z : Type*} [Group G] [MulAction G Y] [TopologicalSpace Y] {Φ Ψ : Set G} {a b : Y}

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

/-- Every action of a finite group has the convergence property. -/
theorem HasConvergenceProperty.of_finite [Finite G] : HasConvergenceProperty G Y :=
  fun Φ hΦ ↦ absurd Φ.toFinite hΦ

section Transfer

variable [Group H] [TopologicalSpace Z] [MulAction H Z]

/-- Let `f` be a continuous map that is equivariant along a map `φ` of the acting groups. If `φ` is
injective on `Φ` and the image of `Φ` under `φ` is collapsing for `(a, b)`, then `Φ` is collapsing
for every pair `(a', b')` such that `f` takes the value `a` at most at `a'` and the value `b` at
most at `b'`. -/
theorem IsCollapsing.of_mulActionHom {φ : H → G} {Φ : Set H} (h : IsCollapsing (φ '' Φ) a b)
    (hφ : InjOn φ Φ) (f : Z →ₑ[φ] Y) (hf : Continuous f) {a' b' : Z} (ha : ∀ z, f z = a → z = a')
    (hb : ∀ z, f z = b → z = b') : IsCollapsing Φ a' b' := by
  intro K L hK hL haK hbL
  refine Finite.of_finite_image ((h (f '' K) (f '' L) (hK.image hf) (hL.image hf) ?_ ?_).subset ?_)
    (hφ.mono fun _ hg ↦ hg.1)
  · rintro ⟨z, hz, hza⟩
    exact haK (ha z hza ▸ hz)
  · rintro ⟨z, hz, hzb⟩
    exact hbL (hb z hzb ▸ hz)
  · rintro _ ⟨g, ⟨hg, _, ⟨z, hz, rfl⟩, hgz⟩, rfl⟩
    exact ⟨mem_image_of_mem φ hg, f (g • z), ⟨f z, mem_image_of_mem f hz, (map_smulₛₗ f g z).symm⟩,
      mem_image_of_mem f hgz⟩

/-- The convergence property pulls back along injective continuous maps `Z → Y` that are equivariant
along an injective map of the acting groups, provided that `Z` is nonempty if `Y` is. -/
theorem HasConvergenceProperty.of_mulActionHom (h : HasConvergenceProperty G Y) {φ : H → G}
    (hφ : Injective φ) (f : Z →ₑ[φ] Y) (hf : Continuous f) (hfi : Injective f)
    (hZ : Nonempty Y → Nonempty Z) : HasConvergenceProperty H Z := by
  intro Φ hΦ
  obtain ⟨Ψ, hΨ, hΨinf, a, b, hab⟩ := h (φ '' Φ) (hΦ.image hφ.injOn)
  obtain ⟨Φ', hΦ', rfl⟩ := subset_image_iff.1 hΨ
  have := hZ ⟨a⟩
  exact ⟨Φ', hΦ', hΨinf.of_image φ, invFun f a, invFun f b, hab.of_mulActionHom hφ.injOn f hf
    (fun z hz ↦ hz ▸ (leftInverse_invFun hfi z).symm)
    fun z hz ↦ hz ▸ (leftInverse_invFun hfi z).symm⟩

/-- The convergence property passes to subgroups. -/
theorem HasConvergenceProperty.subgroup (h : HasConvergenceProperty G Y) (S : Subgroup G) :
    HasConvergenceProperty S Y :=
  h.of_mulActionHom S.subtype_injective (⟨id, fun g y ↦ Subgroup.smul_def g y⟩ : Y →ₑ[S.subtype] Y)
    continuous_id injective_id id

/-- The convergence property is invariant under equivariant homeomorphisms. -/
theorem hasConvergenceProperty_congr [MulAction G Z] (e : Y ≃ₜ Z)
    (he : ∀ (g : G) (y : Y), e (g • y) = g • e y) :
    HasConvergenceProperty G Y ↔ HasConvergenceProperty G Z := by
  let f : Y →[G] Z := ⟨e, he⟩
  exact ⟨fun h ↦ h.of_mulActionHom injective_id
      (f.inverse e.symm e.symm_apply_apply e.apply_symm_apply)
      e.symm.continuous e.symm.injective (Nonempty.map e),
    fun h ↦ h.of_mulActionHom injective_id f e.continuous e.injective (Nonempty.map e.symm)⟩

end Transfer

/-- On a compact space, all but finitely many elements of a collapsing set for `(a, b)` move a given
compact set missing `a` into a given neighbourhood of `b`. -/
theorem IsCollapsing.eventually_forall_smul_mem [CompactSpace Y] (h : IsCollapsing Φ a b)
    {K U : Set Y} (hK : IsCompact K) (ha : a ∉ K) (hU : U ∈ 𝓝 b) :
    ∀ᶠ g in cofinite ⊓ 𝓟 Φ, ∀ y ∈ K, g • y ∈ U := by
  have hfin := h K (interior U)ᶜ hK isOpen_interior.isClosed_compl.isCompact ha
    (not_not_intro (mem_interior_iff_mem_nhds.2 hU))
  refine eventually_inf_principal.2 (hfin.eventually_cofinite_notMem.mono ?_)
  intro g hg hgΦ y hy
  by_contra hU'
  exact hg ⟨hgΦ, g • y, ⟨y, hy, rfl⟩, fun hi ↦ hU' (interior_subset hi)⟩

/-- On a compact Hausdorff space, a set `Φ` is collapsing for `(a, b)` exactly when its elements
converge to the constant `b`, locally uniformly on the complement of `a`. -/
theorem isCollapsing_iff_tendsto [CompactSpace Y] [T2Space Y] :
    IsCollapsing Φ a b ↔ ∀ x ≠ a,
      Tendsto (fun p : G × Y ↦ p.1 • p.2) ((cofinite ⊓ 𝓟 Φ) ×ˢ 𝓝 x) (𝓝 b) := by
  constructor
  · intro h x hx
    refine tendsto_def.2 fun U hU ↦ ?_
    obtain ⟨N, hN, hNa, hNc⟩ := local_compact_nhds (isOpen_ne.mem_nhds hx)
    have hev := h.eventually_forall_smul_mem hNc (fun ha ↦ hNa ha rfl) hU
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
    Tendsto (fun g : G ↦ g • x) (cofinite ⊓ 𝓟 Φ) (𝓝 b) :=
  tendsto_def.2 fun _ hU ↦ (h.eventually_forall_smul_mem isCompact_singleton
    (notMem_singleton_iff.2 hx.symm) hU).mono fun _ hg ↦ hg x rfl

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
  obtain ⟨i, hsi, hti⟩ := (hKi s hs).exists_ne_and_ne (hLi t ht) (by decide) a b
  obtain ⟨K', hK', haK', hKK'⟩ :=
    (hK.image (continuous_apply i)).exists_isCompact_notMem_eventually hsi
  obtain ⟨L', hL', hbL', hLL'⟩ :=
    (hL.image (continuous_apply i)).exists_isCompact_notMem_eventually hti
  have hks' : Tendsto (fun g ↦ k g i) u (𝓝 (s i)) := ((continuous_apply i).tendsto s).comp hks
  have hkt' : Tendsto (fun g ↦ (g • k g) i) u (𝓝 (t i)) :=
    ((continuous_apply i).tendsto t).comp hkt
  have hnot := hu (mem_inf_of_left (hab K' L' hK' hL' haK' hbL').compl_mem_cofinite)
  obtain ⟨g, hgΨ, hgK, hgL, hg⟩ :=
    (huΨ.and ((hks'.eventually hKK').and ((hkt'.eventually hLL').and hnot))).exists
  exact hg ⟨hgΨ, (g • k g) i, ⟨k g i, hgK ⟨k g, (hk g hgΨ).1, rfl⟩, (Pi.smul_apply g (k g) i).symm⟩,
    hgL ⟨g • k g, (hk g hgΨ).2, rfl⟩⟩

/-- The stabilizer of a point `p` is collapsing for `(p, p)` exactly when it acts properly
discontinuously on the complement of `p`. -/
theorem isCollapsing_stabilizer_iff {p : Y} :
    IsCollapsing (MulAction.stabilizer G p : Set G) p p ↔
      ProperlyDiscontinuousSMul (MulAction.stabilizer G p) (SubMulAction.ofStabilizer G p) := by
  have hsub {M : Set Y} : M ⊆ SubMulAction.ofStabilizer G p ↔ p ∉ M := by
    rw [← subset_compl_singleton_iff]
    simp only [subset_def, SetLike.mem_coe, SubMulAction.mem_ofStabilizer_iff,
      mem_compl_singleton_iff]
  have himage (K L : Set Y) : {g | g ∈ (MulAction.stabilizer G p : Set G) ∧
      ((g • ·) '' K ∩ L).Nonempty} =
        Subtype.val '' {g : MulAction.stabilizer G p | ((g • ·) '' K ∩ L).Nonempty} := by
    ext g
    simp [Subgroup.smul_def, and_comm]
  simp only [isCollapsing_def, SMulMemClass.properlyDiscontinuousSMul_iff, hsub, himage,
    finite_image_iff Subtype.val_injective.injOn]

/-- If the whole group is collapsing for `(p, p)`, only finitely many of its elements move a given
point, possibly `p` itself, into a given compact set missing `p`. -/
theorem IsCollapsing.finite_setOf_smul_mem {p : Y} (h : IsCollapsing (univ : Set G) p p)
    {V : Set Y} (hV : IsCompact V) (hpV : p ∉ V) (y : Y) : {g : G | g • y ∈ V}.Finite := by
  rcases eq_empty_or_nonempty {g : G | g • y ∈ V} with he | ⟨g₁, hg₁⟩
  · exact he ▸ finite_empty
  · refine ((isCollapsing_def.1 h V V hV hV hpV hpV).preimage
      (mul_left_injective g₁⁻¹).injOn).subset fun g hg ↦ ?_
    exact ⟨mem_univ _, g • y, ⟨g₁ • y, hg₁, by simp [mul_smul]⟩, hg⟩

/-- If a set containing every element of the group is collapsing, the group has the convergence
property. -/
theorem IsCollapsing.hasConvergenceProperty (h : IsCollapsing (univ : Set G) a b) :
    HasConvergenceProperty G Y :=
  fun Φ hΦ ↦ ⟨Φ, Subset.rfl, hΦ, a, b, h.mono (subset_univ Φ)⟩

/-- A group that fixes a point and acts properly discontinuously on its complement has the
convergence property. For example, this applies to the translations of `ℝ` by integers, acting on
the one-point compactification of `ℝ`. -/
theorem hasConvergenceProperty_of_forall_smul_eq {p : Y} (hp : ∀ g : G, g • p = p)
    (hpd : ProperlyDiscontinuousSMul (MulAction.stabilizer G p) (SubMulAction.ofStabilizer G p)) :
    HasConvergenceProperty G Y :=
  IsCollapsing.hasConvergenceProperty (a := p) (b := p) <|
    (isCollapsing_stabilizer_iff.2 hpd).mono fun g _ ↦ hp g

end TauCeti
