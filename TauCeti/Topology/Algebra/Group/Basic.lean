/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Continuous multiplication on subgroups, closed centers, and compact conjugation

A subgroup inherits continuous or separately continuous multiplication for the subspace topology.
Mathlib provides these instances for submonoids, but instance search does not see a subgroup as a
submonoid, so the subgroup instances are registered separately. Likewise, every `SubgroupClass`
subobject of a topological group inherits `IsTopologicalGroup`.

In a Hausdorff magma with separately continuous multiplication the center is closed, next to
Mathlib's `Set.isClosed_centralizer`: each defining identity of a central element is an
equality of continuous functions of it.

Over a compact subset of a topological group, conjugation is equicontinuous at the identity: for
every identity neighbourhood `U`, a smaller identity neighbourhood `V` satisfies
`x * y * x⁻¹ ∈ U` for all `x` in the compact set and `y ∈ V`.

If the quotient `(x, y) ↦ u₁ x / u₂ y` of two maps from nonempty spaces is continuous, each map is
continuous, being recovered from it by fixing the other variable.

## Main results

* `Subgroup.separatelyContinuousMul`: a subgroup inherits `SeparatelyContinuousMul`.
* `Subgroup.continuousMul`: a subgroup inherits `ContinuousMul`, without continuity of inversion.
* `SubgroupClass.isTopologicalGroup` / `AddSubgroupClass.isTopologicalAddGroup`: every
  `SubgroupClass` (or `AddSubgroupClass`) subobject of a topological group inherits
  `IsTopologicalGroup` (or `IsTopologicalAddGroup`).
* `Set.isClosed_center`: the center of a Hausdorff magma with separately continuous
  multiplication is closed.
* `IsCompact.exists_nhds_one_conj_subset` / `IsCompact.exists_nhds_zero_conj_subset`:
  equicontinuity of conjugation over a compact set at the identity.
* `TauCeti.continuous_and_continuous_of_continuous_div` /
  `TauCeti.continuous_and_continuous_of_continuous_sub`: maps whose quotient (or difference) on a
  product of nonempty spaces is continuous are continuous.
* `MonoidHom.isOpenMap_of_isOpenMap_comp` / `AddMonoidHom.isOpenMap_of_isOpenMap_comp`: a
  homomorphism of groups is open if its composite with some continuous map from a nonempty space
  is open.
* `TauCeti.tendsto_of_tendsto_map_nhds`: convergence `Filter.Tendsto a l (𝓝 (c x))` along an
  arbitrary filter `l` when `Filter.Tendsto frob l (Filter.map j (𝓝 x))`, `c` is continuous at `x`,
  and for each neighborhood `U` of `0`, eventually `c z - a y ∈ U` along `l` for every `z` with
  `j z = frob y`.

## References

* `TauCeti.tendsto_of_tendsto_map_nhds` is extracted and generalized from
  `New.GaloisRep.Attached.tendsto_charpoly_coeff` in
  `grh/src/Lib/GaloisRep/Main/AttachedRepresentations.lean` of
  https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped Topology in
/-- **A homomorphism is open if it is open after some continuous map.** Let `g : L → M` be a
homomorphism of groups with separately continuous multiplication, and `j : X → L` a continuous map
from a nonempty space. If `g ∘ j` is open, then so is `g`: it is open at one point of `L`, and
translations carry that point to any other. -/
@[to_additive /-- **A homomorphism is open if it is open
after some continuous map.** Let `g : L → M` be a homomorphism of additive groups with separately
continuous addition, and `j : X → L` a continuous map from a nonempty space. If `g ∘ j` is open,
then so is `g`: it is open at one point of `L`, and translations carry that point to any other. -/]
theorem MonoidHom.isOpenMap_of_isOpenMap_comp {L M F X : Type*} [Group L] [TopologicalSpace L]
    [SeparatelyContinuousMul L] [Group M] [TopologicalSpace M] [SeparatelyContinuousMul M]
    [TopologicalSpace X] [Nonempty X] [FunLike F L M] [MonoidHomClass F L M] (g : F) {j : X → L}
    (hj : Continuous j) (h : IsOpenMap (g ∘ j)) : IsOpenMap g := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx : 𝓝 (g (j x)) ≤ Filter.map g (𝓝 (j x)) :=
    (h.nhds_le x).trans (Filter.map_map.symm.trans_le (Filter.map_mono (hj.tendsto x)))
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, rfl⟩
  have hb : (fun y ↦ a * (j x)⁻¹ * y) ⁻¹' U ∈ 𝓝 (j x) :=
    (continuous_const_mul _).continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using ha))
  have key : (fun z ↦ g (j x) * (g a)⁻¹ * z) ⁻¹' (g '' ((fun y ↦ a * (j x)⁻¹ * y) ⁻¹' U))
      ∈ 𝓝 (g a) :=
    (continuous_const_mul _).continuousAt.preimage_mem_nhds
      (by simpa using hx (Filter.image_mem_map hb))
  refine Filter.mem_of_superset key ?_
  rintro z ⟨w, hw, hz⟩
  refine ⟨_, hw, ?_⟩
  simp [hz, mul_assoc]

/-- In a Hausdorff magma with separately continuous multiplication, the center is closed. -/
theorem Set.isClosed_center (M : Type*) [Mul M] [TopologicalSpace M]
    [SeparatelyContinuousMul M] [T2Space M] : IsClosed (Set.center M) := by
  simp only [Set.center, isMulCentral_iff, commute_iff_eq, Set.ofPred_and, Set.ofPred_forall]
  refine .inter ?_ (.inter ?_ ?_) <;> repeat' refine isClosed_iInter fun _ ↦ ?_
  all_goals apply isClosed_eq <;> fun_prop

/-- A subgroup of a group with continuous multiplication has continuous multiplication. -/
@[to_additive /-- An additive subgroup of an additive group with continuous addition has
continuous addition. -/]
instance Subgroup.continuousMul {G : Type*} [TopologicalSpace G] [Group G]
    [ContinuousMul G] (S : Subgroup G) : ContinuousMul S :=
  S.toSubmonoid.continuousMul

/-- A subgroup of a group with separately continuous multiplication has separately continuous
multiplication. -/
@[to_additive /-- An additive subgroup of an additive group with separately continuous addition has
separately continuous addition. -/]
instance Subgroup.separatelyContinuousMul {G : Type*} [TopologicalSpace G] [Group G]
    [SeparatelyContinuousMul G] (S : Subgroup G) : SeparatelyContinuousMul S :=
  S.toSubmonoid.separatelyContinuousMul

-- Prefer subclasses of `IsTopologicalGroup` over `SubgroupClass`, matching `SubgroupClass.toGroup`.
/-- Every subgroup-like subobject of a topological group is a topological group for the subspace
topology. -/
@[to_additive /-- Every additive-subgroup-like subobject of a topological additive group is a
topological additive group for the subspace topology. -/]
instance (priority := 75) SubgroupClass.isTopologicalGroup {G S : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [SetLike S G] [SubgroupClass S G] (s : S) :
    IsTopologicalGroup s :=
  Topology.IsInducing.subtypeVal.isTopologicalGroup (SubmonoidClass.subtype s)

section

open Filter Set
open scoped Topology

/-- Over a compact subset `C` of a topological group, conjugation sends a sufficiently small
identity neighbourhood into any prescribed identity neighbourhood. -/
@[to_additive /-- Over a compact subset `C` of a topological additive group, conjugation sends a
sufficiently small neighbourhood of zero into any prescribed neighbourhood of zero. -/]
theorem IsCompact.exists_nhds_one_conj_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {C U : Set G} (hC : IsCompact C) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V ∈ 𝓝 (1 : G), ∀ x ∈ C, ∀ y ∈ V, x * y * x⁻¹ ∈ U := by
  let φ : G × G → G := fun p ↦ p.1 * p.2 * p.1⁻¹
  have hφ : Continuous φ := IsTopologicalGroup.continuous_conj_prod
  have hsub : C ×ˢ ({1} : Set G) ⊆ φ ⁻¹' interior U := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    simp only [mem_singleton_iff] at hy
    simpa [φ, hy] using mem_interior_iff_mem_nhds.mpr hU
  obtain ⟨A, B, _, hBo, hCA, h1B, hAB⟩ :=
    generalized_tube_lemma hC isCompact_singleton (isOpen_interior.preimage hφ) hsub
  refine ⟨B, hBo.mem_nhds (singleton_subset_iff.mp h1B), fun x hx y hy ↦ ?_⟩
  exact interior_subset (mem_preimage.mp (hAB (mk_mem_prod (hCA hx) hy)))

end

namespace TauCeti

/-- If `(x, y) ↦ u₁ x / u₂ y` is continuous on a product of nonempty spaces, then `u₁` and `u₂`
are continuous. -/
@[to_additive /-- If `(x, y) ↦ u₁ x - u₂ y` is continuous on a product of nonempty spaces, then
`u₁` and `u₂` are continuous. -/]
theorem continuous_and_continuous_of_continuous_div {X Y G : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty X] [Nonempty Y] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {u₁ : X → G} {u₂ : Y → G}
    (h : Continuous fun p : X × Y ↦ u₁ p.1 / u₂ p.2) : Continuous u₁ ∧ Continuous u₂ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact ⟨((h.comp (continuous_id.prodMk (continuous_const (y := y₀)))).mul
      (continuous_const (y := u₂ y₀))).congr fun x ↦ div_mul_cancel (u₁ x) (u₂ y₀),
    ((h.comp ((continuous_const (y := x₀)).prodMk continuous_id)).inv.mul
      (continuous_const (y := u₁ x₀))).congr fun y ↦ by simp⟩

open Filter in
open scoped Topology in
/-- If `Tendsto frob l (map j (𝓝 x))`, `c : H → α` is continuous at `x` into a topological additive
group, and for each neighborhood `U` of `0` eventually `c z - a y ∈ U` along `l` for every `z : H`
with `j z = frob y`, then `a` tends to `c x` along `l`. -/
theorem tendsto_of_tendsto_map_nhds {D G H α : Type*} [TopologicalSpace H]
    [AddGroup α] [TopologicalSpace α] [IsTopologicalAddGroup α]
    {l : Filter D} {frob : D → G} {j : H → G} {x : H}
    (hfrob : Tendsto frob l (map j (𝓝 x))) {c : H → α} (hc : ContinuousAt c x) {a : D → α}
    (h_approx : ∀ U ∈ 𝓝 (0 : α), ∀ᶠ y : D in l, ∀ z : H, j z = frob y → c z - a y ∈ U) :
    Tendsto a l (𝓝 (c x)) := by
  rw [Filter.tendsto_def]
  intro V hV
  have hsub : ContinuousAt (fun p : α × α ↦ -p.snd + p.fst) (c x, 0) :=
    ((continuous_neg.comp continuous_snd).add continuous_fst).continuousAt
  rw [ContinuousAt, neg_zero, zero_add] at hsub
  obtain ⟨W, hW, U, hU, hWU⟩ := mem_nhds_prod_iff.mp (hsub hV)
  have h_frob_mem : ∀ᶠ y : D in l, ∃ z ∈ c ⁻¹' W, j z = frob y :=
    hfrob (Filter.image_mem_map (hc hW))
  filter_upwards [h_approx U hU, h_frob_mem] with y h_close ⟨z, hz, hzy⟩
  have h_mem : -(c z - a y) + c z ∈ V :=
    hWU (Set.mk_mem_prod (Set.mem_preimage.mp hz) (h_close z hzy))
  rwa [neg_sub, sub_add_cancel] at h_mem

end TauCeti

open Filter in
open scoped Topology in
/-- If `F + G` is eventually constant and `G` tends to zero, then `F` tends to that constant. -/
theorem Filter.Eventually.tendsto_of_add_eq {α E : Type*} [AddGroup E] [TopologicalSpace E]
    [ContinuousSub E] {l : Filter α} {F G : α → E} {L : E}
    (h : ∀ᶠ x in l, F x + G x = L) (hG : Tendsto G l (𝓝 0)) : Tendsto F l (𝓝 L) := by
  have hL := (tendsto_const_nhds (x := L)).sub hG
  rw [sub_zero] at hL
  exact hL.congr' (h.mono fun x hx ↦ by rw [← hx, add_sub_cancel_right])
