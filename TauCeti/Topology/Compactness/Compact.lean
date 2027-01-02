/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Separation.Hausdorff
public import TauCeti.Topology.Sets.Opens.SubtypeVal
import Mathlib.Topology.Compactness.NhdsKer
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.Separation.InvFunOn

/-!
# Compactness utilities

General lemmas about compact and σ-compact subsets of topological spaces, limits along
ultrafilters of families eventually in a compact set, compact unions of a compact set `L`
with a family of compact sets eventually contained in every open neighbourhood of `L`
(`IsCompact.union_iUnion_of_eventually_subset`), and compact sets containing a whole sequence
that eventually lies in a compact set (`IsCompact.exists_isCompact_forall_mem_of_eventually_mem`),
cluster points over `b` of maps whose graph frequently meets a compact set along a filter
`l ≤ 𝓝 b` (`IsCompact.exists_mem_mapClusterPt_of_frequently_prodMk_mem`), families whose values
tend to the cocompact filter, whose images therefore lie in no fixed compact set, families whose
images under a continuous map converge to a point outside its range, which therefore tend to the
cocompact filter (`Continuous.tendsto_cocompact_of_tendsto_comp`), and passing from
constants valid near each point of a compact set to one constant valid on all of it, also for
eventual bounds along a filter (`IsCompact.exists_eventually_forall_le_of_forall`), for
properties holding eventually along a filter near each point
(`IsCompact.eventually_forall_of_forall_eventually_prod`), and for
positive multipliers `c` with `c * g ≤ h` near each point, one of which then works on a
neighbourhood of the set (`IsCompact.exists_pos_eventually_nhdsSet_mul_le`). A property of
sets that holds for the empty set and passes to unions of two compact sets holds for a compact set
`A` once each point of `A` has a compact neighbourhood within `A` with the property
(`IsCompact.induction_on_isCompact`); this glues local data along a compact set. Maps converging
continuously on a compact set eventually map it into any open set containing the image under the
limit (`IsCompact.eventually_forall_mem_of_tendsto_prod_nhds`), also when the convergence is only
within the compact set (`IsCompact.eventually_forall_mem_of_tendsto_prod_nhdsWithin`), and the
same holds for a family jointly continuous within `P × s` along `{p₀} × K` with `K ⊆ s`
(`IsCompact.eventually_forall_mem_of_continuousWithinAt`). A property that eventually holds
along a filter on a neighbourhood of each point of a compact set eventually holds on one open set
containing it (`IsCompact.exists_isOpen_eventually_forall`). If `F (x, p) → x` along `𝓝 x ×ˢ l`
for each point `x` of a compact set `K`, a single set `V ∈ l` moves every point of `K` within a
member of a given cover by neighbourhoods (`IsCompact.lebesgue_number_lemma_of_tendsto`).
The fibres over `w` of a closed set `C ⊆ P × X` that near `w₀` all lie in a fixed compact set are
eventually contained in every open neighbourhood of the fibre over `w₀`
(`IsClosed.eventually_preimage_prodMk_subset`). For compact `X` and a downward directed family of
closed sets, every open neighbourhood of the fibre over `w₀` of the intersection contains the fibres
over all `w` near `w₀` of some member of the family
(`TauCeti.exists_eventually_preimage_prodMk_subset_of_directed`). A compact set `K` inside an open
set `O ⊆ P × X`, with `P` Hausdorff, has one open `V ⊆ X` lying between the fibres of `K` and of `O`
over all parameters near a given one (`IsCompact.exists_isOpen_eventually_preimage_prodMk_subset`).
Swapping the factors of a product exchanges the compactness of `Prod.swap ⁻¹' s ∩ t ×ˢ u` and of
`s ∩ u ×ˢ t` (`TauCeti.isCompact_preimage_swap_inter_prod_iff`).

A fixed point in the closure of a set `U` lies in `U` when no fixed point lies on the frontier
of `U` (`Function.IsFixedPt.mem_of_mem_closure`). So the fixed points of a self-map of a
Hausdorff space in an open set with compact closure and no fixed point on its frontier form a
compact set (`ContinuousMap.isCompact_setOf_comp_subtypeVal_apply_eq`), as do the solutions of an
equation on such a set for a compact family of maps
(`TauCeti.isCompact_setOf_apply_eq_of_frontier`).

A continuous injection on a compact set `K` with values in a Hausdorff space restricts to a closed
embedding of `K` (`IsCompact.isClosedEmbedding_domRestrict`). So neighbourhoods of a point of `K`
(`IsCompact.exists_mem_nhds_inter_preimage_subset`), convergence to a point of `K` of a family
eventually in `K` (`IsCompact.tendsto_nhds_of_tendsto_comp`) and limits of maps whose values
eventually lie in `K` (`IsCompact.exists_tendsto_of_tendsto_comp`) can be read through it. These
are the versions, for compact sets, of the results for an inducing restriction in
`TauCeti.Topology.Maps.IsInducing`. Without injectivity, the points of `K` mapped near `y` still
lie in any open set containing the points of `K` mapped to `y`
(`IsCompact.exists_mem_nhds_inter_preimage_subset_of_forall_eq`). So convergence of a family
eventually in `K` to a point `x` is still read through `f` when `x` is the only point of `K` with
the value `f x` (`IsCompact.tendsto_nhds_of_unique_preimage`).

A nonempty compact set totally ordered by specialization contains a point specializing all of its
points (`IsCompact.exists_forall_specializes`). A nonempty family of sets that all meet a compact
set `K` has a common point in `K` if, of any two members with distinct indices, one contains the
closure of the other (`IsCompact.exists_forall_mem_of_isChain`).

If two functions agree off a compact set, compactness of a closed sublevel passes from one to the
other (`IsCompact.setOf_le_of_eqOn_compl`). A sublevel set `{x ∈ V | g x ≤ t}` contained in a
compact subset of `V` on which `g` is continuous is compact (`IsCompact.sep_le_of_forall_mem`).

In a space with a locally finite cover by compact open sets, every compact set has compact
closure (`IsCompact.closure_of_locallyFinite_cover`).

The part of a compact set lying in one member of a cover by open sets meeting it in pairwise
disjoint sets is compact (`IsCompact.inter_of_subset_iUnion`); so is the preimage of the compact
set under each member of a family of open embeddings whose ranges form such a cover
(`IsCompact.preimage_of_subset_iUnion_range`).

If a map `G` has an inverse `Φ` continuous on a compact set `A`, with values in `W`, the part of `W`
that `G` sends into `A` is the compact image `Φ '' A`, even when `G` is not continuous
(`IsCompact.inter_preimage_of_continuousOn_inverse`). This reads compact subsets of a coordinate
ball back on a manifold through the inverse chart. If a set `S` is given on a compact set `C` by a
closed condition on the values of a map continuous on `C`, the part of `S` in `C` is compact as a
subset of `S` (`IsCompact.preimage_subtypeVal_of_forall_mem_iff`).

A map with compact fibres preserves nonempty downward directed intersections of closed sets
(`TauCeti.image_iInter_of_isCompact_preimage_singleton`). In particular a continuous map from a
compact space to a T1 space does (`Continuous.image_iInter_of_isClosed`).
-/

public section

namespace TauCeti

open Filter Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- A compact set is finite if each of its points has a finite neighborhood relative to the set. -/
theorem _root_.IsCompact.finite_of_finite_nhdsWithin {s : Set X} (hs : IsCompact s)
    (h : ∀ x ∈ s, ∃ U ∈ 𝓝[s] x, U.Finite) : s.Finite :=
  hs.induction_on (p := Set.Finite) finite_empty (fun _ _ hst ht ↦ ht.subset hst)
    (fun _ _ hu hv ↦ hu.union hv) h

/-- On a compact set, an open set containing the intersection of a family of closed sets
already contains the intersection of a finite subfamily. -/
theorem _root_.IsCompact.exists_finset_inter_iInter_subset {ι : Type*} {C U : Set X}
    (hC : IsCompact C) (hU : IsOpen U) (A : ι → Set X) (hA : ∀ i, IsClosed (A i))
    (h : C ∩ (⋂ i, A i) ⊆ U) :
    ∃ S : Finset ι, C ∩ (⋂ i ∈ S, A i) ⊆ U := by
  obtain ⟨S, hS⟩ := (hC.diff hU).elim_finite_subfamily_closed A hA
    (Set.disjoint_left.2 fun _ hx hA ↦ hx.2 (h ⟨hx.1, hA⟩))
  exact ⟨S, fun _ hx ↦ by_contra fun hxU ↦ Set.disjoint_left.1 hS ⟨hx.1, hxU⟩ hx.2⟩

/-- A map with compact fibres, such as a proper map, takes the intersection of a nonempty downward
directed family of closed sets to the intersection of their images. No topology on the target is
involved. -/
theorem image_iInter_of_isCompact_preimage_singleton {Y ι : Type*} [Nonempty ι] {f : X → Y}
    (hf : ∀ y, IsCompact (f ⁻¹' {y})) (S : ι → Set X) (hS : ∀ i, IsClosed (S i))
    (hdir : Directed (· ⊇ ·) S) : f '' (⋂ i, S i) = ⋂ i, f '' S i := by
  refine (image_iInter_subset S f).antisymm fun y hy ↦ ?_
  by_contra hne
  obtain ⟨i, hi⟩ := (hf y).elim_directed_family_closed S hS
    (disjoint_left.2 fun x hxy hx ↦ hne ⟨x, hx, hxy⟩) hdir
  obtain ⟨x, hx, hxy⟩ := mem_iInter.1 hy i
  exact disjoint_left.1 hi hxy hx

/-- A continuous map from a compact space to a T1 space takes the intersection of a nonempty
downward directed family of closed sets to the intersection of their images. -/
theorem _root_.Continuous.image_iInter_of_isClosed {Y ι : Type*} [CompactSpace X]
    [TopologicalSpace Y] [T1Space Y] [Nonempty ι] {f : X → Y} (hf : Continuous f)
    (S : ι → Set X) (hS : ∀ i, IsClosed (S i)) (hdir : Directed (· ⊇ ·) S) :
    f '' (⋂ i, S i) = ⋂ i, f '' S i :=
  image_iInter_of_isCompact_preimage_singleton
    (fun _ ↦ (isClosed_singleton.preimage hf).isCompact) S hS hdir

/-- Compactness of `U ∩ S` for a compact set `U` may be checked on open pieces of `U` around
each of its points. -/
theorem _root_.IsCompact.inter_of_forall_exists {U S : Set X} (hU : IsCompact U)
    (h : ∀ x ∈ U, ∃ U' ⊆ U, IsOpen U' ∧ x ∈ U' ∧ IsCompact (U' ∩ S)) : IsCompact (U ∩ S) := by
  choose! W hWU hWo hxW hWc using h
  obtain ⟨t, htU, htf, ht⟩ :=
    hU.elim_finite_subcover_image hWo fun x hx ↦ mem_biUnion hx (hxW x hx)
  have heq : U ∩ S = ⋃ x ∈ t, W x ∩ S := by
    rw [← iUnion₂_inter]
    exact subset_antisymm (inter_subset_inter_left S ht)
      (inter_subset_inter_left S (iUnion₂_subset fun x hx ↦ hWU x (htU hx)))
  rw [heq]
  exact htf.isCompact_biUnion fun x hx ↦ hWc x (htU hx)

/-- If compact sets `K i` eventually lie in every open set containing a compact set `L`, along the
cofinite filter, then `L ∪ ⋃ i, K i` is compact. -/
theorem _root_.IsCompact.union_iUnion_of_eventually_subset {ι : Type*}
    {L : Set X} {K : ι → Set X} (hL : IsCompact L) (hK : ∀ i, IsCompact (K i))
    (h : ∀ U, IsOpen U → L ⊆ U → ∀ᶠ i in cofinite, K i ⊆ U) :
    IsCompact (L ∪ ⋃ i, K i) := by
  classical
  refine isCompact_of_finite_subcover fun U hU hcover => ?_
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover U hU (subset_union_left.trans hcover)
  let V : Set X := ⋃ j ∈ t, U j
  have hV : IsOpen V := isOpen_biUnion fun j _ => hU j
  let s : Set ι := {i | ¬K i ⊆ V}
  have hs : s.Finite := eventually_cofinite.mp (h V hV ht)
  choose t' ht' using fun i : ↥hs.toFinset =>
    (hK i).elim_finite_subcover U hU
      ((subset_iUnion K i).trans (subset_union_right.trans hcover))
  refine ⟨t ∪ hs.toFinset.attach.biUnion t', fun x hx => ?_⟩
  rcases hx with hx | hx
  · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_union_left _ hj, hxj⟩
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    by_cases hi : K i ⊆ V
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hi hxi)
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_union_left _ hj, hxj⟩
    · have his : i ∈ hs.toFinset := hs.mem_toFinset.mpr hi
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (ht' ⟨i, his⟩ hxi)
      refine mem_iUnion₂.mpr ⟨j, Finset.mem_union_right _ ?_, hxj⟩
      exact Finset.mem_biUnion.mpr ⟨⟨i, his⟩, Finset.mem_attach _ _, hj⟩

/-- **A locally valid constant is uniform over a compact set.** Let `p a y` be a property of a
constant `a` at a point `y`, preserved when `a` moves up for a directed relation `r`. If near each
point of a compact set `K`, within `K`, some constant works, then one constant works on all of `K`.
-/
theorem _root_.IsCompact.exists_forall_of_forall_exists_eventually {α : Type*}
    {r : α → α → Prop} [IsDirected α r] [Nonempty α] {K : Set X} (hK : IsCompact K)
    {p : α → X → Prop} (hp : ∀ ⦃a b⦄, r a b → ∀ ⦃y⦄, p a y → p b y)
    (h : ∀ y ∈ K, ∃ a, ∀ᶠ z in 𝓝[K] y, p a z) : ∃ a, ∀ y ∈ K, p a y := by
  refine hK.induction_on (p := fun t ↦ ∃ a, ∀ y ∈ t, p a y)
    ⟨Classical.arbitrary α, fun _ h ↦ h.elim⟩ (fun _ _ hst ⟨a, ha⟩ ↦ ⟨a, fun y hy ↦ ha y (hst hy)⟩)
    (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_) fun y hy ↦ ?_
  · obtain ⟨c, hac, hbc⟩ := directed_of r a b
    exact ⟨c, fun y hy ↦ hy.elim (fun hy ↦ hp hac (ha y hy)) fun hy ↦ hp hbc (hb y hy)⟩
  · obtain ⟨a, ha⟩ := h y hy
    exact ⟨_, ha, a, fun _ h ↦ h⟩

/-- **A locally eventual bound is uniform over a compact set.** If near each point of a compact
set `C`, within `C`, the functions `g n` are eventually bounded above by a constant, then they are
eventually bounded above on all of `C` by one constant. -/
theorem _root_.IsCompact.exists_eventually_forall_le_of_forall {ι α : Type*} [Preorder α]
    [IsDirected α (· ≤ ·)] [Nonempty α] {l : Filter ι} {g : ι → X → α} {C : Set X}
    (hC : IsCompact C) (h : ∀ x ∈ C, ∃ s ∈ 𝓝[C] x, ∃ M, ∀ᶠ n in l, ∀ y ∈ s, g n y ≤ M) :
    ∃ M, ∀ᶠ n in l, ∀ y ∈ C, g n y ≤ M := by
  refine hC.induction_on (p := fun s ↦ ∃ M, ∀ᶠ n in l, ∀ y ∈ s, g n y ≤ M)
    ⟨Classical.arbitrary α, by simp⟩
    (fun s t hst ⟨M, hM⟩ ↦ ⟨M, hM.mono fun n hn y hy ↦ hn y (hst hy)⟩)
    (fun s t ⟨M, hM⟩ ⟨M', hM'⟩ ↦ ?_) h
  obtain ⟨N, hMN, hM'N⟩ := directed_of (· ≤ ·) M M'
  refine ⟨N, ?_⟩
  filter_upwards [hM, hM'] with n hn hn' y hy
  exacts [hy.elim (fun hy ↦ (hn y hy).trans hMN) fun hy ↦ (hn' y hy).trans hM'N]

/-- **Induction over a compact set along compact pieces.** Let `P` be a property of sets that
holds for the empty set and passes from compact sets `S` and `T` to `S ∪ T`. If every point of a
compact set `A` has a neighbourhood within `A` which is a compact subset of `A` with property `P`,
then `A` has property `P`. Unlike `IsCompact.induction_on`, `P` need not pass to subsets, and it is
only used along compact sets. -/
theorem _root_.IsCompact.induction_on_isCompact {A : Set X} (hA : IsCompact A) {P : Set X → Prop}
    (hempty : P ∅) (hunion : ∀ S T : Set X, IsCompact S → IsCompact T → P S → P T → P (S ∪ T))
    (hloc : ∀ x ∈ A, ∃ K ∈ 𝓝[A] x, K ⊆ A ∧ IsCompact K ∧ P K) : P A := by
  -- Induct over `A`: the part of `A` in `t` lies in a compact `K ⊆ A` with property `P`.
  obtain ⟨K, -, hAK, hKA, hK⟩ : ∃ K, IsCompact K ∧ A ∩ A ⊆ K ∧ K ⊆ A ∧ P K := by
    refine hA.induction_on (p := fun t ↦ ∃ K, IsCompact K ∧ t ∩ A ⊆ K ∧ K ⊆ A ∧ P K)
      ⟨∅, isCompact_empty, by simp, empty_subset _, hempty⟩
      (fun s t hst ⟨K, hKc, htK, hKA, hK⟩ ↦
        ⟨K, hKc, (inter_subset_inter_left _ hst).trans htK, hKA, hK⟩)
      (fun s t ⟨K, hKc, hsK, hKA, hK⟩ ⟨K', hK'c, htK', hK'A, hK'⟩ ↦
        ⟨K ∪ K', hKc.union hK'c, union_inter_distrib_right s t A ▸ union_subset_union hsK htK',
          union_subset hKA hK'A, hunion K K' hKc hK'c hK hK'⟩) fun x hx ↦ ?_
    obtain ⟨K, hK, hKA, hKc, hPK⟩ := hloc x hx
    exact ⟨K, hK, K, hKc, inter_subset_left, hKA, hPK⟩
  rwa [subset_antisymm hKA (inter_self A ▸ hAK)] at hK

/-- **A positive multiplier valid near each point of a compact set is uniform near the set.** If
`g ≥ 0` near a compact set `K` and near each point of `K` some `c > 0` gives `c * g ≤ h`, then a
single `c > 0` gives `c * g ≤ h` on a neighbourhood of `K`. -/
theorem _root_.IsCompact.exists_pos_eventually_nhdsSet_mul_le {α : Type*} [Mul α] [Zero α] [One α]
    [LinearOrder α] [ZeroLEOneClass α] [NeZero (1 : α)] [MulPosMono α] {K : Set X}
    (hK : IsCompact K) {g h : X → α} (hg : ∀ᶠ y in 𝓝ˢ K, 0 ≤ g y)
    (hloc : ∀ x ∈ K, ∃ c > 0, ∀ᶠ y in 𝓝 x, c * g y ≤ h y) :
    ∃ c > 0, ∀ᶠ y in 𝓝ˢ K, c * g y ≤ h y := by
  -- Shrinking a multiplier keeps it valid where `g ≥ 0`, so the smaller of two multipliers works
  -- wherever either does.
  have : Nonempty (Ioi (0 : α)) := ⟨⟨1, zero_lt_one⟩⟩
  obtain ⟨c, hc⟩ := hK.exists_forall_of_forall_exists_eventually (r := (· ≥ ·))
    (p := fun (c : Ioi (0 : α)) y ↦ ∀ᶠ z in 𝓝 y, 0 ≤ g z ∧ (c : α) * g z ≤ h z)
    (fun _ _ hab _ hy ↦ hy.mono fun _ hz ↦
      ⟨hz.1, (mul_le_mul_of_nonneg_right (Subtype.coe_le_coe.2 hab) hz.1).trans hz.2⟩)
    fun x hx ↦ by
      obtain ⟨c, hc, hx'⟩ := hloc x hx
      exact ⟨⟨c, hc⟩, nhdsWithin_le_nhds
        ((eventually_nhdsSet_iff_forall.1 hg x hx).and hx').eventually_nhds⟩
  exact ⟨c, c.property,
    eventually_nhdsSet_iff_forall.2 fun y hy ↦ (hc y hy).mono fun _ ↦ And.right⟩

/-- **Connected components of a compact set are compact.** The connected component of a compact
set `K` at a point is closed in `K`, hence compact; it is empty at a point outside `K`. -/
protected theorem _root_.IsCompact.connectedComponentIn {K : Set X} (hK : IsCompact K)
    (x : X) : IsCompact (connectedComponentIn K x) := by
  by_cases hx : x ∈ K
  · have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    rw [connectedComponentIn_eq_image hx]
    exact isClosed_connectedComponent.isCompact.image continuous_subtypeVal
  · rw [connectedComponentIn_eq_empty hx]
    exact isCompact_empty

/-- **A continuous injection on a compact set maps components onto components.** If `f` is
continuous and injective on a compact set `K` with values in a Hausdorff space, and `A ⊆ K`, then
`f` maps the connected component of `A` at a point `x ∈ K` onto the connected component of
`f '' A` at `f x`. Both sides are empty when `x ∉ A`. -/
theorem _root_.IsCompact.image_connectedComponentIn {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {K A : Set X} {f : X → Y} (hK : IsCompact K) (hf : ContinuousOn f K) (hinj : InjOn f K)
    (hA : A ⊆ K) {x : X} (hx : x ∈ K) :
    f '' connectedComponentIn A x = connectedComponentIn (f '' A) (f x) := by
  have : Nonempty X := ⟨x⟩
  by_cases hxA : x ∈ A
  · refine ((hf.mono hA).image_connectedComponentIn_subset hxA).antisymm fun v hv => ?_
    -- The inverse is continuous on `f '' K`, so it maps the component at `f x` back into the
    -- component at `x`.
    have hgf : LeftInvOn (Function.invFunOn f K) f K := hinj.leftInvOn_invFunOn
    have hg := ((hf.continuousOn_invFunOn_image_of_isCompact hK subset_rfl hinj (by simp)).mono
      (image_mono hA)).image_connectedComponentIn_subset (mem_image_of_mem f hxA)
    rw [hgf.image_image' hA, hgf hx] at hg
    obtain ⟨w, hwA, rfl⟩ := connectedComponentIn_subset _ _ hv
    refine ⟨w, ?_, rfl⟩
    simpa only [hgf (hA hwA)] using hg (mem_image_of_mem _ hv)
  · have hfx : f x ∉ f '' A := fun ⟨w, hwA, hw⟩ => hxA (hinj (hA hwA) hx hw ▸ hwA)
    rw [connectedComponentIn_eq_empty hxA, connectedComponentIn_eq_empty hfx, image_empty]

/-- **A continuous injection on a compact set embeds it.** If `f` is continuous and injective on
a compact set `K` with values in a Hausdorff space, then its restriction to `K` is a closed
embedding. -/
theorem _root_.IsCompact.isClosedEmbedding_domRestrict {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {K : Set X} {f : X → Y} (hK : IsCompact K) (hf : ContinuousOn f K) (hinj : InjOn f K) :
    IsClosedEmbedding (K.domRestrict f) :=
  have := isCompact_iff_compactSpace.1 hK
  hf.domRestrict.isClosedEmbedding hinj.injective

/-- **Neighbourhoods in a compact set are read through a continuous injection.** Let `f` be
continuous and injective on a compact set `K` with values in a Hausdorff space. For `x ∈ K` and a
neighbourhood `s` of `x` within `K`, there is a neighbourhood `t` of `f x` such that every point of
`K` that `f` maps into `t` lies in `s`. -/
theorem _root_.IsCompact.exists_mem_nhds_inter_preimage_subset {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {K : Set X} {f : X → Y} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hinj : InjOn f K) {x : X} (hx : x ∈ K) {s : Set X} (hs : s ∈ 𝓝[K] x) :
    ∃ t ∈ 𝓝 (f x), K ∩ f ⁻¹' t ⊆ s :=
  (hK.isClosedEmbedding_domRestrict hf hinj).isInducing.exists_mem_nhds_inter_preimage_subset hx hs

/-- **Points of a compact set mapped near `y` stay near the fibre over `y`.** Let `f` be continuous
on a compact set `K` with values in a Hausdorff space. If every point of `K` that `f` maps to `y`
lies in an open set `N`, then there is a neighbourhood `t` of `y` such that every point of `K` that
`f` maps into `t` lies in `N`. -/
theorem _root_.IsCompact.exists_mem_nhds_inter_preimage_subset_of_forall_eq {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] {K : Set X} {f : X → Y} (hK : IsCompact K)
    (hf : ContinuousOn f K) {N : Set X} (hN : IsOpen N) {y : Y} (hy : ∀ x ∈ K, f x = y → x ∈ N) :
    ∃ t ∈ 𝓝 y, K ∩ f ⁻¹' t ⊆ N := by
  -- The image of the compact set `K \ N` is closed and does not contain `y`.
  have hc : IsCompact (f '' (K \ N)) := (hK.diff hN).image_of_continuousOn (hf.mono sdiff_subset)
  refine ⟨(f '' (K \ N))ᶜ, hc.isClosed.isOpen_compl.mem_nhds
    fun ⟨x, ⟨hxK, hxN⟩, hxy⟩ => hxN (hy x hxK hxy), fun x ⟨hxK, hxt⟩ => ?_⟩
  by_contra hxN
  exact hxt ⟨x, ⟨hxK, hxN⟩, rfl⟩

/-- **A value taken only once determines the limit.** Let `f` be continuous on a compact set `K`
with values in a Hausdorff space, and let `x` be the only point of `K` with the value `f x`. If `g`
eventually takes values in `K` and `f ∘ g` tends to `f x`, then `g` tends to `x`. For a real
function with a unique maximiser on `K`, approximate maximisers converge to it.

Adapted from LML (https://github.com/anhhuyalex/LML at commit
f5adb9c714b7b0527d02aa8de8c77786ab12a332, Apache 2.0), file
`LeanMachineLearning/ForMathlib/Topology/UniqueValueConvergence.lean`
(`IsCompact.tendsto_nhds_of_unique_preimage`). -/
theorem _root_.IsCompact.tendsto_nhds_of_unique_preimage {Y ι : Type*} [TopologicalSpace Y]
    [T2Space Y] {K : Set X} {f : X → Y} (hK : IsCompact K) (hf : ContinuousOn f K) {x : X}
    (hx : ∀ y ∈ K, f y = f x → y = x) {l : Filter ι} {g : ι → X} (hg : ∀ᶠ i in l, g i ∈ K)
    (h : Tendsto (f ∘ g) l (𝓝 (f x))) : Tendsto g l (𝓝 x) := by
  refine (nhds_basis_opens x).tendsto_right_iff.2 fun N ⟨hxN, hN⟩ ↦ ?_
  obtain ⟨t, ht, htN⟩ := hK.exists_mem_nhds_inter_preimage_subset_of_forall_eq hf hN
    fun y hy hfy ↦ hx y hy hfy ▸ hxN
  exact (hg.and (h ht)).mono fun i hi ↦ htN hi

/-- **Convergence in a compact set is read through a continuous injection.** Let `f` be continuous
and injective on a compact set `K` with values in a Hausdorff space, and let `g` eventually take
values in `K`. If `f ∘ g` tends to `f x` for some `x ∈ K`, then `g` tends to `x`. This is the case
of `IsCompact.tendsto_nhds_of_unique_preimage` where every value is taken only once. -/
theorem _root_.IsCompact.tendsto_nhds_of_tendsto_comp {Y ι : Type*} [TopologicalSpace Y]
    [T2Space Y] {K : Set X} {f : X → Y} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hinj : InjOn f K) {l : Filter ι} {g : ι → X} (hg : ∀ᶠ i in l, g i ∈ K) {x : X} (hx : x ∈ K)
    (h : Tendsto (f ∘ g) l (𝓝 (f x))) : Tendsto g l (𝓝 x) :=
  hK.tendsto_nhds_of_unique_preimage hf (fun _ hy hfy ↦ hinj hy hx hfy) hg h

/-- **Limits read back through a continuous injection.** Let `f` be continuous and injective on a
compact set `K`, with values in a Hausdorff space, and let `x i` be maps from a space `T` whose
values at each point of a set `Ω ⊆ T` eventually lie in `K` along a nontrivial filter `l`. If the
maps `f ∘ x i` converge along `l` pointwise on `Ω` to a map `g` continuous on `Ω`, then `g = f ∘ y`
on `Ω` for a map `y` that is continuous on `Ω` and maps `Ω` into `K`, and the `x i` converge along
`l` pointwise on `Ω` to `y`. -/
theorem _root_.IsCompact.exists_tendsto_of_tendsto_comp {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K)
    (hinj : InjOn f K) {T : Type*} [TopologicalSpace T] {Ω : Set T} {ι : Type*} {l : Filter ι}
    [l.NeBot] {x : ι → T → X} (hxK : ∀ t ∈ Ω, ∀ᶠ i in l, x i t ∈ K) {g : T → Y}
    (hg : ContinuousOn g Ω) (hlim : ∀ t ∈ Ω, Tendsto (fun i ↦ f (x i t)) l (𝓝 (g t))) :
    ∃ y : T → X, ContinuousOn y Ω ∧ MapsTo y Ω K ∧ EqOn (f ∘ y) g Ω ∧
      ∀ t ∈ Ω, Tendsto (fun i ↦ x i t) l (𝓝 (y t)) :=
  -- The limit takes values in the closed set `f(K)`.
  (hK.isClosedEmbedding_domRestrict hf hinj).isInducing.exists_tendsto_of_tendsto_comp hxK hg
    (fun t ht ↦ (hK.image_of_continuousOn hf).isClosed.mem_of_tendsto (hlim t ht)
      ((hxK t ht).mono fun _ ↦ mem_image_of_mem f)) hlim

/-- A family that eventually lies in a compact set `s` along an ultrafilter converges along it to
a point of `s`. -/
theorem _root_.IsCompact.exists_tendsto_of_eventually_mem {ι : Type*} {s : Set X}
    (hs : IsCompact s) {U : Ultrafilter ι} {u : ι → X} (hu : ∀ᶠ i in U, u i ∈ s) :
    ∃ x ∈ s, Tendsto u U (𝓝 x) := by
  obtain ⟨x, hx, h⟩ := hs.ultrafilter_le_nhds' (U.map u) (Ultrafilter.mem_map.2 hu)
  exact ⟨x, hx, by rwa [Ultrafilter.coe_map] at h⟩

/-- A sequence that eventually lies in a compact set `K` lies, as a whole, in some compact set:
adjoin its finitely many earlier values to `K`. -/
theorem _root_.IsCompact.exists_isCompact_forall_mem_of_eventually_mem {u : ℕ → X} {K : Set X}
    (hK : IsCompact K) (hu : ∀ᶠ n in atTop, u n ∈ K) :
    ∃ B : Set X, IsCompact B ∧ ∀ n, u n ∈ B := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hu
  refine ⟨u '' Iio N ∪ K, ((finite_Iio N).image u).isCompact.union hK, fun n ↦ ?_⟩
  rcases lt_or_ge n N with h | h
  · exact Or.inl (mem_image_of_mem u h)
  · exact Or.inr (hN n h)

/-- If the graph `t ↦ (t, γ t)` frequently meets a compact set `C` along a filter `l ≤ 𝓝 b` on a
Hausdorff space, then `C` contains a point `(b, y)` at which `γ` accumulates along `l`. -/
theorem _root_.IsCompact.exists_mem_mapClusterPt_of_frequently_prodMk_mem [T2Space X]
    {Y : Type*} [TopologicalSpace Y] {C : Set (X × Y)} (hC : IsCompact C) {γ : X → Y}
    {l : Filter X} {b : X} (hl : l ≤ 𝓝 b) (h : ∃ᶠ t in l, (t, γ t) ∈ C) :
    ∃ y, (b, y) ∈ C ∧ MapClusterPt y l γ := by
  obtain ⟨p, hpC, hp⟩ := hC.exists_mapClusterPt_of_frequently h
  -- The cluster point lies over `b`, since the first coordinate tends to `b`.
  have hb : ClusterPt p.1 (𝓝 b) :=
    (hp.continuousAt_comp continuous_fst.continuousAt).clusterPt.mono (tendsto_id.mono_left hl)
  have hp1 : p.1 = b := by_contra fun hne ↦ hb.ne (disjoint_nhds_nhds.2 hne).eq_bot
  exact ⟨p.2, hp1 ▸ hpC, hp.continuousAt_comp (f := Prod.snd) continuous_snd.continuousAt⟩

/-- If the values `u i z` at one point `z ∈ S` tend to the cocompact filter, then no compact set
contains the images `u i '' S` for every `i`. -/
theorem not_exists_isCompact_forall_mapsTo_of_tendsto_cocompact {ι α : Type*} {l : Filter ι}
    [l.NeBot] {u : ι → α → X} {S : Set α} {z : α} (hz : z ∈ S)
    (hu : Tendsto (fun i ↦ u i z) l (cocompact X)) :
    ¬ ∃ K : Set X, IsCompact K ∧ ∀ i, MapsTo (u i) S K := by
  rintro ⟨K, hK, huK⟩
  obtain ⟨i, hi⟩ := (hu.eventually hK.compl_mem_cocompact).exists
  exact hi (huK i hz)

/-- A preconnected noncompact space has no compact connected component: its only component is the
whole space. -/
theorem not_isCompact_connectedComponent [PreconnectedSpace X] [NoncompactSpace X]
    (x : X) : ¬IsCompact (connectedComponent x) := by
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact noncompact_univ X

/-- The component in `Sᶜ` of a point of `S` is empty, so its closure is compact. -/
theorem isCompact_closure_connectedComponentIn_compl_of_mem {S : Set X} {x : X} (hx : x ∈ S) :
    IsCompact (closure (connectedComponentIn Sᶜ x)) := by
  simp [connectedComponentIn_eq_empty (notMem_compl_iff.2 hx)]

/-- A point whose component in `Sᶜ` has noncompact closure lies outside `S`. -/
theorem notMem_of_not_isCompact_closure_connectedComponentIn_compl {S : Set X} {x : X}
    (hx : ¬IsCompact (closure (connectedComponentIn Sᶜ x))) : x ∉ S :=
  fun hxS ↦ hx (isCompact_closure_connectedComponentIn_compl_of_mem hxS)

/-- The union of two σ-compact sets is σ-compact. -/
theorem _root_.IsSigmaCompact.union {s t : Set X} (hs : IsSigmaCompact s)
    (ht : IsSigmaCompact t) : IsSigmaCompact (s ∪ t) := by
  rw [union_eq_iUnion]
  exact isSigmaCompact_iUnion _ (Bool.forall_bool.2 ⟨ht, hs⟩)

/-- **Slices of a map proper on `s ×ˢ I` are proper**: if `(s ×ˢ I) ∩ H ⁻¹' K` is compact for
every compact `K ⊆ U`, then so is `s ∩ H (·, t) ⁻¹' K` for every `t ∈ I`. -/
theorem isCompact_inter_preimage_comp_prodMk_left {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [T1Space Z] {s : Set X} {I : Set Z} {H : X × Z → Y}
    {U : Set Y} (hHp : ∀ K : Set Y, IsCompact K → K ⊆ U → IsCompact ((s ×ˢ I) ∩ H ⁻¹' K))
    {t : Z} (ht : t ∈ I) (K : Set Y) (hK : IsCompact K) (hKU : K ⊆ U) :
    IsCompact (s ∩ (fun x ↦ H (x, t)) ⁻¹' K) := by
  have h : s ∩ (fun x ↦ H (x, t)) ⁻¹' K =
      Prod.fst '' ((s ×ˢ I) ∩ H ⁻¹' K ∩ Prod.snd ⁻¹' {t}) := by
    ext x
    constructor
    · rintro ⟨hx, hxK⟩
      exact ⟨(x, t), ⟨⟨⟨hx, ht⟩, hxK⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨y, t'⟩, ⟨⟨⟨hy, -⟩, hyK⟩, rfl : t' = t⟩, rfl⟩
      exact ⟨hy, hyK⟩
  rw [h]
  exact ((hHp K hK hKU).inter_right (isClosed_singleton.preimage continuous_snd)).image
    continuous_fst

/-- Swapping the factors exchanges the ways a set meets the products `t ×ˢ u` and `u ×ˢ t`
compactly. -/
theorem isCompact_preimage_swap_inter_prod_iff {Y : Type*} [TopologicalSpace Y]
    {s : Set (X × Y)} {t : Set Y} {u : Set X} :
    IsCompact (Prod.swap ⁻¹' s ∩ t ×ˢ u) ↔ IsCompact (s ∩ u ×ˢ t) := by
  rw [← preimage_swap_prod, ← preimage_inter, ← image_swap_eq_preimage_swap]
  refine ⟨fun h ↦ ?_, fun h ↦ h.image continuous_swap⟩
  simpa only [image_image, Prod.swap_swap, image_id'] using h.image continuous_swap

/-- **Coincidences of two maps form a compact set.** For maps `f`, `g` into a Hausdorff space,
continuous on compact sets `s` and `t`, the pairs `(x, y) ∈ s ×ˢ t` with `f x = g y` form a
compact set. -/
theorem _root_.IsCompact.prod_inter_setOf_eq {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] {s : Set X} {t : Set Y} (hs : IsCompact s)
    (ht : IsCompact t) {f : X → Z} {g : Y → Z} (hf : ContinuousOn f s) (hg : ContinuousOn g t) :
    IsCompact (s ×ˢ t ∩ {z | f z.1 = g z.2}) := by
  have : CompactSpace (s ×ˢ t) := isCompact_iff_compactSpace.1 (hs.prod ht)
  have hf' : Continuous fun z : s ×ˢ t ↦ f z.val.1 :=
    (hf.comp continuousOn_fst fun _ hz ↦ (mem_prod.1 hz).1).domRestrict
  have hg' : Continuous fun z : s ×ˢ t ↦ g z.val.2 :=
    (hg.comp continuousOn_snd fun _ hz ↦ (mem_prod.1 hz).2).domRestrict
  convert (isClosed_eq hf' hg').isCompact.image continuous_subtypeVal using 1
  ext z
  exact ⟨fun hz ↦ ⟨⟨z, hz.1⟩, hz.2, rfl⟩, by rintro ⟨z, hz, rfl⟩; exact ⟨z.property, hz⟩⟩

/-- The points of a compact set `C` that a map continuous on `C` sends into a closed set `K` form
a compact set. -/
theorem _root_.IsCompact.inter_preimage {Y : Type*} [TopologicalSpace Y] {C : Set X}
    {K : Set Y} {Φ : X → Y} (hC : IsCompact C) (hΦ : ContinuousOn Φ C) (hK : IsClosed K) :
    IsCompact (C ∩ Φ ⁻¹' K) := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  rw [← Subtype.image_preimage_coe]
  exact (hK.preimage hΦ.domRestrict).isCompact.image continuous_subtypeVal

/-- A sublevel set `{x ∈ V | g x ≤ t}` contained in a compact subset `S` of `V` on which `g` is
continuous is compact. This transfers the compactness of sublevel sets from one function to another
which bounds it. -/
theorem _root_.IsCompact.sep_le_of_forall_mem {α : Type*} [TopologicalSpace α] [Preorder α]
    [ClosedIicTopology α] {S V : Set X} {g : X → α} {t : α} (hS : IsCompact S) (hSV : S ⊆ V)
    (hg : ContinuousOn g S) (h : ∀ x ∈ V, g x ≤ t → x ∈ S) : IsCompact {x ∈ V | g x ≤ t} := by
  convert hS.inter_preimage hg isClosed_Iic using 1
  exact Set.ext fun x ↦ ⟨fun hx ↦ ⟨h x hx.1 hx.2, hx.2⟩, fun hx ↦ ⟨hSV hx.1, hx.2⟩⟩

/-- If a set `S` is given on a compact set `C` by the condition `Φ x ∈ K`, with `Φ` continuous on
`C` and `K` closed, then the part of `S` in `C` is compact, as a subset of `S`. The set `S` need not
be closed. -/
theorem _root_.IsCompact.preimage_subtypeVal_of_forall_mem_iff {Y : Type*} [TopologicalSpace Y]
    {C S : Set X} {K : Set Y} {Φ : X → Y} (hC : IsCompact C) (hΦ : ContinuousOn Φ C)
    (hK : IsClosed K) (hS : ∀ x ∈ C, x ∈ S ↔ Φ x ∈ K) :
    IsCompact ((Subtype.val : S → X) ⁻¹' C) := by
  rw [IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe, inter_comm]
  convert hC.inter_preimage hΦ hK using 1
  ext x
  exact and_congr_right (hS x)

/-- Let `A` be compact and `Φ` continuous on `A` with values in `W`, and let `G` and `Φ` be inverse
to each other, `G ∘ Φ = id` on `A` and `Φ ∘ G = id` on `W ∩ G ⁻¹' A`. Then the part of `W` that
`G` maps into `A` is compact, since it is the image `Φ '' A`. `G` itself need not be continuous. -/
theorem _root_.IsCompact.inter_preimage_of_continuousOn_inverse {Y : Type*} [TopologicalSpace Y]
    {G : X → Y} {W : Set X} {Φ : Y → X} {A : Set Y} (hA : IsCompact A)
    (hΦ : ContinuousOn Φ A) (hΦW : MapsTo Φ A W) (hGΦ : ∀ v ∈ A, G (Φ v) = v)
    (hΦG : ∀ x ∈ W, G x ∈ A → Φ (G x) = x) : IsCompact (W ∩ G ⁻¹' A) := by
  have heq : W ∩ G ⁻¹' A = Φ '' A := by
    ext x
    refine ⟨fun hx ↦ ⟨G x, hx.2, hΦG x hx.1 hx.2⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩
    exact ⟨hΦW hv, by simpa only [mem_preimage, hGΦ v hv] using hv⟩
  rw [heq]
  exact hA.image_of_continuousOn hΦ

/-- If the preimage of `K` under a continuous map is compact, so is the preimage of every closed
`K' ⊆ K`. -/
theorem _root_.IsCompact.preimage_of_isClosed_subset {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    {K K' : Set Y} (h : IsCompact (f ⁻¹' K)) (hf : Continuous f) (hK' : IsClosed K')
    (hsub : K' ⊆ K) : IsCompact (f ⁻¹' K') :=
  h.of_isClosed_subset (hK'.preimage hf) (preimage_mono hsub)

/-- **Solutions on an isolating set are compact.** Let `Φ` be a continuous family of maps
`X → Y` parametrized by a compact space `P`, and let `U` be a set with compact closure on whose
frontier no map of the family takes the value `y`. Then the solutions in `P × U` of
`Φ (p, x) = y` form a compact set. -/
theorem isCompact_setOf_apply_eq_of_frontier {P Y : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace Y] [T1Space Y] {U : Set X} (hU : IsCompact (closure U))
    {Φ : P × X → Y} (hΦc : Continuous Φ) {y : Y} (hΦ : ∀ p, ∀ x ∈ frontier U, Φ (p, x) ≠ y) :
    IsCompact {z : P × U | Φ (z.1, z.2) = y} := by
  have hK : IsCompact ((univ : Set P) ×ˢ closure U ∩ Φ ⁻¹' {y}) :=
    (isCompact_univ.prod hU).inter_right (isClosed_singleton.preimage hΦc)
  let j : P × U → P × X := Prod.map id Subtype.val
  have hj : IsInducing j := IsInducing.id.prodMap IsInducing.subtypeVal
  -- The solutions in `P × closure U` avoid `P × frontier U`, so they lie in `P × U`.
  have hsub : (univ : Set P) ×ˢ closure U ∩ Φ ⁻¹' {y} ⊆ range j := by
    rintro ⟨p, x⟩ ⟨⟨-, hxc⟩, hxy⟩
    have hxU : x ∈ U := by
      by_contra hxU
      exact hΦ p x ⟨hxc, fun h ↦ hxU (interior_subset h)⟩ hxy
    exact ⟨(p, ⟨x, hxU⟩), rfl⟩
  convert (hj.isCompact_preimage_iff hsub).2 hK using 1
  ext ⟨p, x⟩
  simp [j, subset_closure x.property]

/-- **A fixed point in the closure of an isolating set lies in it.** If `f` has no fixed point on
the frontier of a set `U`, then every fixed point of `f` in the closure of `U` lies in `U`. -/
theorem _root_.Function.IsFixedPt.mem_of_mem_closure {f : X → X} {U : Set X} {x : X}
    (hfx : Function.IsFixedPt f x) (hx : x ∈ closure U)
    (hf : ∀ y ∈ frontier U, ¬Function.IsFixedPt f y) : x ∈ U :=
  by_contra fun hxU ↦ hf x ⟨hx, fun h ↦ hxU (interior_subset h)⟩ hfx

/-- **Fixed points on an isolating open set form a compact set.** If a continuous self-map `F` of a
Hausdorff space has no fixed point on the frontier of an open set `U` with compact closure, then its
fixed points in `U` are those in the closure of `U`, and they form a compact set. -/
theorem _root_.ContinuousMap.isCompact_setOf_comp_subtypeVal_apply_eq [T2Space X] {F : C(X, X)}
    {U : TopologicalSpace.Opens X} (hU : IsCompact (closure (U : Set X)))
    (hF : ∀ x ∈ frontier (U : Set X), F x ≠ x) :
    IsCompact {x : U | F.comp U.subtypeVal x = x} := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  convert hU.inter_right (isClosed_eq F.continuous continuous_id) using 1
  ext x
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨subset_closure y.property, hy⟩, fun ⟨hx, hFx⟩ ↦ ?_⟩
  exact ⟨⟨x, Function.IsFixedPt.mem_of_mem_closure hFx hx hF⟩, hFx, rfl⟩

/-- A compact set contains no infinite subset all of whose subsets are closed: such a subset would
be closed, hence compact, and discrete. -/
theorem _root_.IsCompact.finite_of_forall_isClosed {K S : Set X}
    (hK : IsCompact K) (hSK : S ⊆ K) (hS : ∀ T ⊆ S, IsClosed T) : S.Finite := by
  have hd : IsDiscrete S :=
    isDiscrete_iff_forall_mem_exists_isClosed.2 fun T hT ↦
      ⟨T, hS T hT, Set.inter_eq_left.2 hT⟩
  exact (hK.of_isClosed_subset (hS S subset_rfl) hSK).finite hd

/-- In a space with a locally finite cover by quasi-compact open subsets, the closure of
every quasi-compact subset is quasi-compact. -/
theorem _root_.IsCompact.closure_of_locallyFinite_cover {K : Set X} (hK : IsCompact K)
    {ι : Type*} {U : ι → Set X} (hfin : LocallyFinite U) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ i, IsCompact (U i)) (hcover : ⋃ i, U i = univ) : IsCompact (closure K) := by
  refine ((hfin.finite_nonempty_inter_compact hK).isCompact_biUnion
    (fun i _ ↦ hc i)).of_isClosed_subset isClosed_closure ?_
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ x)
  exact mem_biUnion (mem_closure_iff.mp hx (U i) (ho i) hi) hi

/-- If open sets `U i` cover a compact set `K` and meet it in pairwise disjoint sets, then each
`K ∩ U i` is compact: it is `K` minus the open union of the other `U j`. -/
theorem _root_.IsCompact.inter_of_subset_iUnion {ι : Type*} {K : Set X} {U : ι → Set X}
    (hK : IsCompact K) (hU : ∀ i, IsOpen (U i))
    (hdisj : Pairwise fun i j ↦ Disjoint (K ∩ U i) (K ∩ U j)) (hKU : K ⊆ ⋃ i, U i) (i : ι) :
    IsCompact (K ∩ U i) := by
  convert hK.diff (isOpen_iUnion fun j ↦ isOpen_iUnion fun (_ : j ≠ i) ↦ hU j) using 1
  ext z
  refine ⟨fun ⟨hz, hzi⟩ ↦ ⟨hz, fun hzV ↦ ?_⟩, fun ⟨hz, hzV⟩ ↦ ⟨hz, ?_⟩⟩
  · obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hzV
    exact Set.disjoint_left.1 (hdisj hji) ⟨hz, hj⟩ ⟨hz, hzi⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hKU hz)
    obtain rfl | hji := eq_or_ne j i
    · exact hj
    · exact absurd (mem_iUnion₂.2 ⟨j, hji, hj⟩) hzV

/-- A compact set meets only finitely many members of an open cover whose traces on
the compact set are pairwise disjoint. -/
theorem _root_.IsCompact.finite_setOf_inter_nonempty_of_subset_iUnion
    {ι : Type*} {K : Set X} {U : ι → Set X} (hK : IsCompact K) (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise fun i j ↦ Disjoint (K ∩ U i) (K ∩ U j)) (hKU : K ⊆ ⋃ i, U i) :
    {i | (K ∩ U i).Nonempty}.Finite := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hKU
  refine t.finite_toSet.subset ?_
  rintro i ⟨z, hz, hi⟩
  obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp (ht hz)
  have hij : i = j := by
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) ⟨hz, hi⟩ ⟨hz, hzj⟩
  rwa [hij]

/-- If open embeddings `e i` have ranges that cover a compact set `K` and meet it in pairwise
disjoint sets, then each preimage `e i ⁻¹' K` is compact: it is the preimage of the compact set
`K ∩ range (e i)` (`IsCompact.inter_of_subset_iUnion`). -/
theorem _root_.IsCompact.preimage_of_subset_iUnion_range {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] {K : Set X} {e : ∀ i, Y i → X} (hK : IsCompact K)
    (he : ∀ i, IsOpenEmbedding (e i))
    (hdisj : Pairwise fun i j ↦ Disjoint (K ∩ range (e i)) (K ∩ range (e j)))
    (hKe : K ⊆ ⋃ i, range (e i)) (i : ι) :
    IsCompact (e i ⁻¹' K) := by
  rw [← preimage_inter_range]
  exact (he i).isInducing.isCompact_preimage'
    (hK.inter_of_subset_iUnion (fun j ↦ (he j).isOpen_range) hdisj hKe i) inter_subset_right

/-- In a compact Hausdorff space `X`, the punctured space `{x : X // x ≠ x₀}` is compact if and
only if `x₀` is an isolated point (`{x₀}` is open). -/
theorem compactSpace_complSingleton_iff_isOpen_singleton [CompactSpace X] [T2Space X] {x₀ : X} :
    CompactSpace {x : X // x ≠ x₀} ↔ IsOpen ({x₀} : Set X) := by
  refine ⟨fun _ ↦ ?_, fun hx ↦ isCompact_iff_compactSpace.mp hx.isClosed_compl.isCompact⟩
  rw [← isClosed_compl_iff]
  have hrange : range (Subtype.val : {x : X // x ≠ x₀} → X) = {x₀}ᶜ := by ext; simp
  rw [← hrange]
  exact (isCompact_range continuous_subtypeVal).isClosed

/-- **A family whose image converges outside the range leaves every compact set.** Let `f : X → Y`
be a continuous map into a Hausdorff space, and let `g` be a family of points of `X` such that
`f ∘ g` converges to a point that is not in the range of `f`. Then `g` tends to the cocompact filter
of `X`. -/
theorem _root_.Continuous.tendsto_cocompact_of_tendsto_comp {Y ι : Type*}
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) {g : ι → X} {l : Filter ι}
    {y : Y} (hy : y ∉ range f) (h : Tendsto (f ∘ g) l (𝓝 y)) : Tendsto g l (cocompact X) := by
  refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK ↦ ?_
  have hyK : y ∉ f '' K := fun hyK ↦ hy (image_subset_range f K hyK)
  filter_upwards [h ((hK.image hf).isClosed.isOpen_compl.mem_nhds hyK)] with i hi hiK
  exact hi (mem_image_of_mem f hiK)

/-- In a compact space `X`, the inclusion of `{x : X // x ≠ x₀}` into `X` tends to `x₀` along the
cocompact filter. -/
theorem tendsto_subtypeVal_cocompact_nhds [CompactSpace X] (x₀ : X) :
    Tendsto (Subtype.val : {x : X // x ≠ x₀} → X) (cocompact {x : X // x ≠ x₀}) (𝓝 x₀) := by
  rw [hasBasis_cocompact.tendsto_left_iff]
  intro N hN
  obtain ⟨U, hU₁, hU₂, hU₃⟩ := mem_nhds_iff.mp hN
  refine ⟨Subtype.val ⁻¹' Uᶜ, ?_, by simpa using (mapsTo_preimage Subtype.val U).mono_right hU₁⟩
  have hsub : Uᶜ ⊆ range (Subtype.val : {x : X // x ≠ x₀} → X) := fun x hx ↦
    ⟨⟨x, fun h ↦ hx (h ▸ hU₃)⟩, rfl⟩
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_iff.mpr hsub]
  exact hU₂.isClosed_compl.isCompact

/-- In a T₀ space, a compact closed subset `S` is contained in an open subset `U` as soon as every
closed point in `S` belongs to `U`. -/
theorem _root_.IsCompact.subset_of_isClosed_of_forall_isClosed_singleton [T0Space X]
    {S U : Set X} (hSc : IsCompact S) (hS : IsClosed S) (hU : IsOpen U)
    (h : ∀ z ∈ S, IsClosed ({z} : Set X) → z ∈ U) : S ⊆ U := by
  intro z hzS
  by_contra hzU
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  obtain ⟨⟨w, hwS⟩, hwU, hwcl⟩ :=
    (hU.preimage continuous_subtypeVal).isClosed_compl.exists_closed_singleton ⟨⟨z, hzS⟩, hzU⟩
  exact hwU (h w hwS (by simpa [image_singleton] using
    hS.isClosedEmbedding_subtypeVal.isClosedMap _ hwcl))

/-- A nonempty compact set whose points are pairwise comparable for specialization contains a
point that is a specialization of each of its points. This is the analogue of
`IsCompact.exists_isGreatest` for the specialization preorder, which need not be linear and in
which `closure {x}` plays the role of the closed interval `Set.Ici x`. The proof is adapted from
Mathlib's proof of `IsCompact.exists_isLeast` (in `Mathlib/Topology/Order/Compact.lean`), with the
closed sets `closure {y}` in place of the intervals `Set.Iic y`. -/
theorem _root_.IsCompact.exists_forall_specializes {K : Set X} (hK : IsCompact K)
    (hne : K.Nonempty) (hc : IsChain (· ⤳ ·) K) : ∃ x ∈ K, ∀ y ∈ K, y ⤳ x := by
  have : Nonempty K := hne.to_subtype
  suffices (K ∩ ⋂ y : K, closure {y.val}).Nonempty by
    obtain ⟨x, hxK, hx⟩ := this
    exact ⟨x, hxK, fun y hy ↦ specializes_iff_mem_closure.2 (mem_iInter.1 hx ⟨y, hy⟩)⟩
  by_contra H
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at H
  have hdir : Directed (· ⊇ ·) fun y : K ↦ closure {y.val} := fun y z ↦ by
    rcases hc.total y.property z.property with h | h
    · exact ⟨z, specializes_iff_closure_subset.1 h, subset_rfl⟩
    · exact ⟨y, subset_rfl, specializes_iff_closure_subset.1 h⟩
  obtain ⟨y, hy⟩ := hK.elim_directed_family_closed _ (fun _ ↦ isClosed_closure) H hdir
  exact disjoint_left.1 hy y.property (subset_closure rfl)

/-- A set is compact if one of its points is a specialization of every point of the set.
No comparability among the other points is required. -/
theorem _root_.IsCompact.of_forall_specializes {K : Set X} {y : X} (hy : y ∈ K)
    (h : ∀ z ∈ K, z ⤳ y) : IsCompact K :=
  isCompact_singleton.nhdsKer.of_subset_of_specializes
    (fun _ hz ↦ mem_nhdsKer_singleton.2 (h _ hz))
    fun _ hz ↦ ⟨y, hy, mem_nhdsKer_singleton.1 hz⟩

/-- A nonempty specialization chain is compact exactly when it has a last point. -/
theorem isCompact_iff_exists_forall_specializes {K : Set X} (hne : K.Nonempty)
    (hc : IsChain (· ⤳ ·) K) : IsCompact K ↔ ∃ y ∈ K, ∀ z ∈ K, z ⤳ y :=
  ⟨fun h ↦ h.exists_forall_specializes hne hc,
    fun ⟨_, hy, h⟩ ↦ IsCompact.of_forall_specializes hy h⟩

/-- Let the sets `a i`, for `i` in a nonempty set `C` of indices, all meet a compact set `K`. If for
any two distinct members of `C` the closure of one of the two sets is contained in the other set,
then the sets `a i` with `i ∈ C` have a common point in `K`. The sets `a i` need not be closed. -/
theorem _root_.IsCompact.exists_forall_mem_of_isChain {ι : Type*} {K : Set X} (hK : IsCompact K)
    {a : ι → Set X} {C : Set ι} (haK : ∀ i ∈ C, (K ∩ a i).Nonempty)
    (hC : IsChain (fun i j ↦ closure (a j) ⊆ a i) C) (hCn : C.Nonempty) :
    ∃ x ∈ K, ∀ i ∈ C, x ∈ a i := by
  by_cases hlast : ∃ j ∈ C, ∀ i ∈ C, i ≠ j → closure (a j) ⊆ a i
  · -- If there is a last index `j`, every point of `a j` lies in all the sets.
    obtain ⟨j, hj, hlast⟩ := hlast
    obtain ⟨x, hxK, hx⟩ := haK j hj
    refine ⟨x, hxK, fun i hi ↦ ?_⟩
    obtain rfl | hij := eq_or_ne i j
    · exact hx
    · exact hlast i hi hij (subset_closure hx)
  · -- Otherwise, by compactness, the closures have a common point in `K`, and it lies in all the
    -- sets.
    push Not at hlast
    have := hCn.to_subtype
    have hdir : Directed (· ⊇ ·) fun i : C ↦ closure (a i) :=
      IsChain.directed (α := Set X) (r := (· ⊇ ·)) (f := fun i ↦ closure (a i))
        (hC.mono_rel fun _ _ h ↦ h.trans subset_closure)
    have hmeet : ¬ Disjoint K (⋂ i : C, closure (a i)) := fun hdisj ↦ by
      obtain ⟨i, hi⟩ := hK.elim_directed_family_closed _ (fun _ ↦ isClosed_closure) hdisj hdir
      exact not_disjoint_iff_nonempty_inter.2 (haK i i.property) (hi.mono_right subset_closure)
    obtain ⟨x, hxK, hx⟩ := not_disjoint_iff.1 hmeet
    refine ⟨x, hxK, fun j hj ↦ ?_⟩
    obtain ⟨i, hi, hij, hji⟩ := hlast j hj
    exact (hC hi hj hij).resolve_left hji (mem_iInter.1 hx ⟨i, hi⟩)

/-- **Tube lemma along a filter.** If for every point `y` of a compact set `K` the property `P i x`
holds for `i` near the filter `l` and `x` near `y`, then for `i` near `l` it holds at all points of
`K`. For `l = 𝓝 x₀` this is Mathlib's `IsCompact.eventually_forall_of_forall_eventually`. -/
theorem _root_.IsCompact.eventually_forall_of_forall_eventually_prod {ι : Type*} {l : Filter ι}
    {K : Set X} (hK : IsCompact K) {P : ι → X → Prop}
    (hP : ∀ y ∈ K, ∀ᶠ z : ι × X in l ×ˢ 𝓝 y, P z.1 z.2) : ∀ᶠ i in l, ∀ y ∈ K, P i y :=
  (Filter.Eventually.curry (hK.mem_prod_nhdsSet_of_forall hP)).mono
    fun _ hi ↦ hi.self_of_nhdsSet

/-- If maps `f i` converge to `g` continuously within a compact set `A` at every point of `A`,
that is `f p.1 p.2 → g a` as `p → (l, a)` with the second coordinate in `A`, and `g` maps `A` into
an open set `t`, then eventually along `l` the map `f i` maps `A` into `t`. -/
theorem _root_.IsCompact.eventually_forall_mem_of_tendsto_prod_nhdsWithin {Y ι : Type*}
    [TopologicalSpace Y] {l : Filter ι} {f : ι → X → Y} {g : X → Y} {A : Set X} {t : Set Y}
    (hA : IsCompact A) (ht : IsOpen t)
    (hconv : ∀ a ∈ A, Tendsto (fun p : ι × X ↦ f p.1 p.2) (l ×ˢ 𝓝[A] a) (𝓝 (g a)))
    (hmem : ∀ a ∈ A, g a ∈ t) : ∀ᶠ i in l, ∀ a ∈ A, f i a ∈ t := by
  have h := hA.eventually_forall_of_forall_eventually_prod (l := l)
    (P := fun i x ↦ x ∈ A → f i x ∈ t) fun a ha ↦ by
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1
        ((hconv a ha).eventually (ht.mem_nhds (hmem a ha)))
      exact mem_of_superset (prod_mem_prod hP (eventually_nhdsWithin_iff.1 hQ))
        fun p hp hpA ↦ hPQ hp.1 (hp.2 hpA)
  exact h.mono fun _ hi a ha ↦ hi a ha ha

/-- If maps `f i` converge to `g` continuously at every point of a compact set `A`, that is
`f p.1 p.2 → g a` as `p → (l, a)`, and `g` maps `A` into an open set `t`, then eventually along
`l` the map `f i` maps `A` into `t`. -/
theorem _root_.IsCompact.eventually_forall_mem_of_tendsto_prod_nhds {Y ι : Type*}
    [TopologicalSpace Y] {l : Filter ι} {f : ι → X → Y} {g : X → Y} {A : Set X} {t : Set Y}
    (hA : IsCompact A) (ht : IsOpen t)
    (hconv : ∀ a ∈ A, Tendsto (fun p : ι × X ↦ f p.1 p.2) (l ×ˢ 𝓝 a) (𝓝 (g a)))
    (hmem : ∀ a ∈ A, g a ∈ t) : ∀ᶠ i in l, ∀ a ∈ A, f i a ∈ t :=
  hA.eventually_forall_mem_of_tendsto_prod_nhdsWithin ht
    (fun a ha ↦ (hconv a ha).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)) hmem

/-- **Tube lemma within a set.** If a family `F` is jointly continuous within `P × s` at every
point of `{p₀} × K`, for a compact `K ⊆ s`, and `F p₀` maps `K` into an open set `O`, then `F p`
maps `K` into `O` for every `p` near `p₀`. -/
theorem _root_.IsCompact.eventually_forall_mem_of_continuousWithinAt {P Y : Type*}
    [TopologicalSpace P] [TopologicalSpace Y] {F : P → X → Y} {p₀ : P} {s K : Set X} {O : Set Y}
    (hK : IsCompact K) (hKs : K ⊆ s) (hO : IsOpen O)
    (hF : ∀ t ∈ K, ContinuousWithinAt (Function.uncurry F) (univ ×ˢ s) (p₀, t))
    (hFK : ∀ t ∈ K, F p₀ t ∈ O) : ∀ᶠ p in 𝓝 p₀, ∀ t ∈ K, F p t ∈ O := by
  have h := hK.eventually_forall_of_forall_eventually (x₀ := p₀)
    (P := fun p t ↦ t ∈ s → F p t ∈ O) fun t ht ↦
      (eventually_nhdsWithin_iff.1 ((hF t ht).preimage_mem_nhdsWithin
        (hO.mem_nhds (hFK t ht)))).mono fun y hy hy₂ ↦ hy ⟨mem_univ _, hy₂⟩
  exact h.mono fun p hp t ht ↦ hp t ht (hKs ht)

/-- If every point of a compact set `K` has a neighbourhood on which `P i` eventually holds along
`l`, then some open set containing `K` has the same property. -/
theorem _root_.IsCompact.exists_isOpen_eventually_forall {ι : Type*} {l : Filter ι}
    {P : ι → X → Prop} {K : Set X} (hK : IsCompact K)
    (h : ∀ y ∈ K, ∃ U ∈ 𝓝 y, ∀ᶠ i in l, ∀ x ∈ U, P i x) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ᶠ i in l, ∀ x ∈ U, P i x := by
  have hs : {p : ι × X | P p.1 p.2} ∈ l ×ˢ 𝓝ˢ K :=
    hK.mem_prod_nhdsSet_of_forall fun y hy ↦ by
      obtain ⟨U, hU, hi⟩ := h y hy
      exact mem_of_superset (prod_mem_prod hi hU) fun p hp ↦ hp.1 p.2 hp.2
  obtain ⟨t, ht, V, hV, htV⟩ := mem_prod_iff.1 hs
  obtain ⟨U, hUo, hKU, hUV⟩ := mem_nhdsSet_iff_exists.1 hV
  exact ⟨U, hUo, hKU, mem_of_superset ht fun i hi x hx ↦ @htV (i, x) ⟨hi, hUV hx⟩⟩

/-- **The Lebesgue number lemma along a parameter filter.** Let `F : X × P → X` satisfy
`F (x, p) → x` along `𝓝 x ×ˢ l` for every point `x` of a compact set `K`. If every `x ∈ K`
has a neighbourhood `U x`, then a single set `V ∈ l` works for all of `K`: for each `x ∈ K` the
points `F (x, v)`, `v ∈ V`, lie in `U y` for some `y ∈ K`. -/
theorem _root_.IsCompact.lebesgue_number_lemma_of_tendsto {P : Type*} {l : Filter P}
    {F : X × P → X} {K : Set X} (hK : IsCompact K) (hF : ∀ x ∈ K, Tendsto F (𝓝 x ×ˢ l) (𝓝 x))
    {U : X → Set X} (hU : ∀ x ∈ K, U x ∈ 𝓝 x) :
    ∃ V ∈ l, ∀ x ∈ K, ∃ y ∈ K, ∀ v ∈ V, F (x, v) ∈ U y := by
  -- Around each `y ∈ K` a rectangle `A × B` is mapped by `F` into `U y`, so the property holds
  -- on `A` for every subset of `B`, that is, eventually along `l.smallSets`.
  obtain ⟨O, -, hKO, h⟩ := hK.exists_isOpen_eventually_forall (l := l.smallSets)
    (P := fun V x ↦ ∃ y ∈ K, ∀ v ∈ V, F (x, v) ∈ U y) fun y hy ↦ by
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 (hF y hy (hU y hy))
      exact ⟨A, hA, (eventually_smallSets_subset.2 hB).mono fun V hV x hx ↦
        ⟨y, hy, fun v hv ↦ hAB ⟨hx, hV hv⟩⟩⟩
  obtain ⟨V, hV, hVP⟩ := eventually_smallSets.1 h
  exact ⟨V, hV, fun x hx ↦ hVP V subset_rfl x (hKO hx)⟩

/-- **Fibres of a closed set vary upper semicontinuously.** Let `C ⊆ P × X` be closed, and suppose
that for `w` near `w₀` the fibre `{x | (w, x) ∈ C}` lies in a fixed compact set `K`. Then every
open set `U` containing the fibre over `w₀` contains the fibres over all `w` near `w₀`. -/
theorem _root_.IsClosed.eventually_preimage_prodMk_subset {P : Type*} [TopologicalSpace P]
    {C : Set (P × X)} (hC : IsClosed C) {K : Set X} (hK : IsCompact K) {w₀ : P}
    (hKC : ∀ᶠ w in 𝓝 w₀, Prod.mk w ⁻¹' C ⊆ K) {U : Set X} (hU : IsOpen U)
    (hCU : Prod.mk w₀ ⁻¹' C ⊆ U) : ∀ᶠ w in 𝓝 w₀, Prod.mk w ⁻¹' C ⊆ U := by
  -- On the compact set `K \ U` the fibre over `w₀` is empty, hence so are nearby fibres.
  have hev : ∀ᶠ w in 𝓝 w₀, ∀ x ∈ K \ U, (w, x) ∉ C :=
    (hK.diff hU).eventually_forall_of_forall_eventually fun x hx ↦
      hC.isOpen_compl.mem_nhds fun h ↦ hx.2 (hCU h)
  filter_upwards [hKC, hev] with w hwK hwU x hx
  by_contra hxU
  exact hwU x ⟨hwK hx, hxU⟩ hx

/-- **Fibres of a directed family of closed sets.** For a downward directed family of closed subsets
`C i` of `P × X`, with `X` compact, if the fibre over `w₀` of `⋂ i, C i` lies in an open set `U`,
then for some `i` the fibres of `C i` over all points near `w₀` lie in `U`. -/
theorem exists_eventually_preimage_prodMk_subset_of_directed [CompactSpace X] {P ι : Type*}
    [TopologicalSpace P] [Nonempty ι] {C : ι → Set (P × X)} (hdir : Directed (· ⊇ ·) C)
    (hC : ∀ i, IsClosed (C i)) {U : Set X} (hU : IsOpen U) {w₀ : P}
    (hCU : Prod.mk w₀ ⁻¹' ⋂ i, C i ⊆ U) :
    ∃ i, ∀ᶠ w in 𝓝 w₀, Prod.mk w ⁻¹' C i ⊆ U := by
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_compactSpace (V := fun i ↦ Prod.mk w₀ ⁻¹' C i)
    (fun i j ↦ (hdir i j).imp fun _ h ↦ h.imp (preimage_mono ·) (preimage_mono ·))
    (fun i ↦ (hC i).preimage (by fun_prop))
    (hU.mem_nhdsSet.2 (by simpa only [preimage_iInter] using hCU))
  exact ⟨i, (hC i).eventually_preimage_prodMk_subset isCompact_univ
    (.of_forall fun _ ↦ subset_univ _) hU hi⟩

/-- **A tube between the fibres of a compact set and of an open set.** Let `K` be a compact subset
of an open set `O ⊆ P × X`, with `P` Hausdorff. Then some open set `V ⊆ X` contains the fibre
`{x | (w, x) ∈ K}` and lies in the fibre `{x | (w, x) ∈ O}` for every `w` near `w₀`. -/
theorem _root_.IsCompact.exists_isOpen_eventually_preimage_prodMk_subset {P : Type*}
    [TopologicalSpace P] [T2Space P] {O K : Set (P × X)} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) (w₀ : P) :
    ∃ V, IsOpen V ∧ ∀ᶠ w in 𝓝 w₀, Prod.mk w ⁻¹' K ⊆ V ∧ V ⊆ Prod.mk w ⁻¹' O := by
  -- A product neighbourhood `u × V ⊆ O` of the fibre of `K` over `w₀`.
  have hK₀ : IsCompact (Prod.snd '' (K ∩ {p | p.1 = w₀})) :=
    (hK.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  obtain ⟨u, V, hu, hV, hw₀u, hK₀V, huV⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := w₀)) hK₀ hO (by
      rintro ⟨w, x⟩ ⟨hw, p, ⟨hpK, hp₁⟩, rfl⟩
      rw [mem_singleton_iff] at hw
      simp only at hw ⊢
      rw [hw, ← hp₁]
      exact hKO hpK)
  -- The parameters over which a point of `K` lies outside `V` form a closed set missing `w₀`.
  have hB : IsClosed (Prod.fst '' (K ∩ {p | p.2 ∉ V})) :=
    ((hK.inter_right (hV.isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed
  have hw₀B : w₀ ∉ Prod.fst '' (K ∩ {p | p.2 ∉ V}) := by
    rintro ⟨p, ⟨hpK, hpV⟩, rfl⟩
    exact hpV (hK₀V ⟨p, ⟨hpK, rfl⟩, rfl⟩)
  refine ⟨V, hV, ?_⟩
  filter_upwards [hu.mem_nhds (hw₀u (mem_singleton w₀)), hB.isOpen_compl.mem_nhds hw₀B]
    with w hwu hwB
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ huV ⟨hwu, hx⟩⟩
  by_contra hxV
  exact hwB ⟨(w, x), ⟨hx, hxV⟩, rfl⟩

section TubeLemma

variable {α E P : Type*} [TopologicalSpace α] [CompactSpace α] [TopologicalSpace E]
  [TopologicalSpace P] {ι : α → P} {W : Set (E × P)}

/-- If `W` is open and `ι` is continuous on a compact space, the set of parameters `x` with
`{x} × ι(α) ⊆ W` is open. -/
theorem isOpen_forall_prodMk_mem (hι : Continuous ι) (hW : IsOpen W) :
    IsOpen {x : E | ∀ y, (x, ι y) ∈ W} :=
  isOpen_iff_eventually.2 fun _ hx₀ ↦
    ((isCompact_range hι).eventually_forall_of_forall_eventually (P := fun x p ↦ (x, p) ∈ W)
      (Set.forall_mem_range.2 fun y ↦ hW.mem_nhds (hx₀ y))).mono
        fun _ h y ↦ h _ (Set.mem_range_self y)

end TubeLemma

/-- **Compact sublevels survive modification on a compact set.** If `g` agrees with `f` off a
compact set `K`, the sublevel of `f` at `c` is compact and the sublevel of `g` at `c` is closed,
then the sublevel of `g` at `c` is compact: it lies in the union of the sublevel of `f` and `K`. -/
theorem _root_.IsCompact.setOf_le_of_eqOn_compl {α : Type*} [LE α] {f g : X → α} {K : Set X}
    {c : α} (hf : IsCompact {x | f x ≤ c}) (hK : IsCompact K) (hfg : EqOn f g Kᶜ)
    (hg : IsClosed {x | g x ≤ c}) : IsCompact {x | g x ≤ c} := by
  refine (hf.union hK).of_isClosed_subset hg fun x hx ↦ ?_
  by_cases hxK : x ∈ K
  · exact Or.inr hxK
  · refine Or.inl ?_
    rw [mem_ofPred_eq, hfg hxK]
    exact hx

end TauCeti

end
