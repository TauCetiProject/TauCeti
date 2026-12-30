/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.ShrinkingLemma

/-!
# Locally finite families

Given a locally finite family `f` and, for each `i`, a locally finite family `k ↦ g i k` of
subsets of `f i`, all the members `g i k`, indexed by `Σ i, κ i`, form a locally finite family
(`LocallyFinite.sigma`). In particular a locally finite family of sets stays locally finite when it
is reindexed along `(Σ i, κ i) → ι` with every `κ i` finite (`LocallyFinite.comp_sigma_fst`), or
along the first projection `ι × κ → ι` with `κ` finite (`LocallyFinite.comp_fst`). Together with
`LocallyFinite.subset`, this makes a family indexed by `ι × κ` whose `(i, k)`-th member lies in
the `i`-th member of a locally finite family locally finite. Dually, the pointwise union of
finitely many locally finite families is locally finite (`LocallyFinite.iUnion`), as is the family
of all pairwise intersections of two locally finite families (`LocallyFinite.inter`), and so is
the family of all products of the members of two locally finite families (`LocallyFinite.prod`).
If each index is related to only finitely many others on either side, the unions of the members
over the related pairs form a locally finite family (`LocallyFinite.setOf_mem_union_and`). A compact
set has a neighbourhood meeting only finitely many members of a locally finite family
(`LocallyFinite.exists_mem_nhdsSet_finite`), so the images of the members under a closed map with
compact fibres, such as a proper map, again form a locally finite family
(`LocallyFinite.image_of_isClosedMap`). The topological support of a locally finite sum of
functions lies in the union of their topological supports (`LocallyFinite.tsupport_finsum_subset`).
A locally finite union of nowhere dense sets is nowhere dense
(`LocallyFinite.isNowhereDense_iUnion`). A point of one member of a locally finite family of closed,
pairwise disjoint sets has an open neighbourhood disjoint from all the other members
(`LocallyFinite.exists_isOpen_mem_forall_ne_disjoint`).

An open cover of a paracompact normal space has a locally finite refinement by closed sets with
the same index set (`TauCeti.precise_closed_refinement`), obtained by shrinking Mathlib's
`precise_refinement`.

In a pseudometric space, a locally finite family of closed sets has the following useful local
description: around each point there is a ball such that every member of the family meeting the
ball contains the centre.

On a normal paracompact space, positive continuous functions on the members of a locally finite
closed family admit a single positive continuous strict minorant. This allows local error
tolerances to be assembled without a uniform lower bound on a noncompact space. The minorant is
constructed with Mathlib's `exists_continuous_forall_mem_convex_of_local_const`.
-/

public section

open Set Topology

namespace LocallyFinite

variable {ι κ X : Type*} [TopologicalSpace X] {f : ι → Set X}

/-- A locally finite union of nowhere dense sets is nowhere dense. -/
theorem isNowhereDense_iUnion (hf : LocallyFinite f) (hn : ∀ i, IsNowhereDense (f i)) :
    IsNowhereDense (⋃ i, f i) := by
  rw [IsNowhereDense, hf.closure_iUnion, interior_eq_empty_iff_dense_compl]
  let s := fun i ↦ closure (f i)
  have hc (i) : IsClosed (s i) := isClosed_closure
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  let I := {i | x ∈ s i}
  have : Finite I := (hf.closure.point_finite x).to_subtype
  have hD : Dense (⋃ i : I, s i)ᶜ :=
    (isClosed_isNowhereDense_iff_compl.mp
      ⟨isClosed_iUnion_of_finite fun i : I ↦ hc i,
        IsNowhereDense.iUnion fun i : I ↦ (hn i).closure⟩).2
  obtain ⟨y, hy, hyU, hy'⟩ :=
    hD.inter_nhds_nonempty (Filter.inter_mem hU (hf.closure.eventually_subset hc x))
  refine ⟨y, hyU, ?_⟩
  rintro h
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
  exact hy (Set.mem_iUnion.mpr ⟨⟨i, hy' hi⟩, hi⟩)

open scoped Function in
/-- A point of one member of a locally finite family of closed, pairwise disjoint sets has an open
neighbourhood disjoint from all the other members. -/
theorem exists_isOpen_mem_forall_ne_disjoint (hf : LocallyFinite f) (hc : ∀ i, IsClosed (f i))
    (hd : Pairwise (Disjoint on f)) {i : ι} {x : X} (hx : x ∈ f i) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ j ≠ i, Disjoint W (f j) := by
  obtain ⟨W, hWf, hW, hxW⟩ := mem_nhds_iff.1 (hf.iInter_compl_mem_nhds hc x)
  exact ⟨W, hW, hxW, fun j hj ↦ subset_compl_iff_disjoint_right.1 <|
    hWf.trans (iInter₂_subset j ((hd hj.symm).notMem_of_mem_left hx))⟩

/-- Let `f` be a locally finite family and, for each `i`, let `g i` be a locally finite family of
subsets of `f i`. Then all the members `g i k`, indexed by `Σ i, κ i`, form a locally finite
family. Neither the base nor the fibres need be finite. -/
protected theorem sigma {κ : ι → Type*} {g : ∀ i, κ i → Set X} (hf : LocallyFinite f)
    (hg : ∀ i, LocallyFinite (g i)) (hgf : ∀ i k, g i k ⊆ f i) :
    LocallyFinite fun p : (Σ i, κ i) ↦ g p.1 p.2 := by
  intro x
  obtain ⟨U, hU, hfin⟩ := hf x
  choose V hV hVfin using fun i ↦ hg i x
  -- Near `x`, only the finitely many `i` with `f i` meeting `U` contribute, and for each of them
  -- only the finitely many `k` with `g i k` meeting `V i`.
  refine ⟨U ∩ ⋂ i ∈ {i | (f i ∩ U).Nonempty}, V i,
    Filter.inter_mem hU ((Filter.biInter_mem hfin).mpr fun i _ ↦ hV i),
    (hfin.biUnion fun i _ ↦ (hVfin i).image (Sigma.mk i)).subset ?_⟩
  rintro ⟨i, k⟩ ⟨y, hyg, hyU, hyV⟩
  have hi : (f i ∩ U).Nonempty := ⟨y, hgf i k hyg, hyU⟩
  exact mem_biUnion hi ⟨k, ⟨y, hyg, mem_iInter₂.mp hyV i hi⟩, rfl⟩

/-- A locally finite family stays locally finite when reindexed along the first projection
`(Σ i, κ i) → ι`, for finite fibres `κ i`. -/
theorem comp_sigma_fst {κ : ι → Type*} [∀ i, Finite (κ i)] (hf : LocallyFinite f) :
    LocallyFinite fun p : (Σ i, κ i) ↦ f p.1 :=
  hf.sigma (g := fun i (_ : κ i) ↦ f i) (fun _ ↦ locallyFinite_of_finite _)
    fun _ _ ↦ subset_rfl

/-- A locally finite family stays locally finite when reindexed along the first projection
`ι × κ → ι`, for `κ` finite. -/
theorem comp_fst [Finite κ] (hf : LocallyFinite f) : LocallyFinite fun p : ι × κ ↦ f p.1 :=
  (Equiv.locallyFinite_comp_iff (Equiv.sigmaEquivProd ι κ).symm).mpr
    (hf.comp_sigma_fst (κ := fun _ ↦ κ))

/-- The pairwise intersections of two locally finite families form a locally finite family.
The index set includes all pairs, whether or not the two families are the same. -/
protected theorem inter {s : ι → Set X} {t : κ → Set X}
    (hs : LocallyFinite s) (ht : LocallyFinite t) :
    LocallyFinite fun p : ι × κ ↦ s p.1 ∩ t p.2 := by
  intro x
  obtain ⟨U, hU, hsU⟩ := hs x
  obtain ⟨V, hV, htV⟩ := ht x
  refine ⟨U ∩ V, Filter.inter_mem hU hV, (hsU.prod htV).subset ?_⟩
  rintro ⟨i, j⟩ ⟨y, ⟨hys, hyt⟩, hyU, hyV⟩
  exact ⟨⟨y, hys, hyU⟩, ⟨y, hyt, hyV⟩⟩

/-- The products `s i ×ˢ t j` of the members of two locally finite families form a locally finite
family, indexed by all pairs `(i, j)`. -/
protected theorem prod {Y : Type*} [TopologicalSpace Y] {s : ι → Set X} {t : κ → Set Y}
    (hs : LocallyFinite s) (ht : LocallyFinite t) :
    LocallyFinite fun p : ι × κ ↦ s p.1 ×ˢ t p.2 := by
  simpa only [prod_eq] using
    (hs.preimage_continuous continuous_fst).inter (ht.preimage_continuous continuous_snd)

/-- If each index is related by `T` to only finitely many indices on either side, the unions
`f i ∪ f j` over the related pairs `(i, j)` form a locally finite family. -/
theorem setOf_mem_union_and {T : ι → ι → Prop} (hf : LocallyFinite f)
    (hl : ∀ i, {j | T i j}.Finite) (hr : ∀ j, {i | T i j}.Finite) :
    LocallyFinite fun p : ι × ι ↦ {x | x ∈ f p.1 ∪ f p.2 ∧ T p.1 p.2} := by
  intro x
  obtain ⟨U, hU, hUf⟩ := hf x
  -- A pair whose set meets `U` has a first or second index among the finitely many with `f i`
  -- meeting `U`, and then finitely many choices of the other index.
  refine ⟨U, hU, ((hUf.biUnion fun i _ ↦ (hl i).image fun j ↦ (i, j)).union
    (hUf.biUnion fun j _ ↦ (hr j).image fun i ↦ (i, j))).subset ?_⟩
  rintro ⟨i, j⟩ ⟨y, ⟨hyf | hyf, hT⟩, hyU⟩
  · exact Or.inl (mem_biUnion ⟨y, hyf, hyU⟩ ⟨j, hT, rfl⟩)
  · exact Or.inr (mem_biUnion ⟨y, hyf, hyU⟩ ⟨i, hT, rfl⟩)

/-- Positive continuous tolerances on a locally finite family of closed sets admit a positive
continuous strict minorant on the whole space. No covering or compactness assumption is needed. -/
theorem exists_continuous_pos_lt [NormalSpace X] [ParacompactSpace X]
    (hf : LocallyFinite f) (hclosed : ∀ i, IsClosed (f i)) {ε : ι → X → ℝ}
    (hε : ∀ i, ContinuousOn (ε i) (f i)) (hpos : ∀ i, ∀ x ∈ f i, 0 < ε i x) :
    ∃ δ : C(X, ℝ), (∀ x, 0 < δ x) ∧ ∀ i, ∀ x ∈ f i, δ x < ε i x := by
  classical
  let t (x : X) : Set ℝ := Ioi 0 ∩ ⋂ i, ⋂ (_ : x ∈ f i), Iio (ε i x)
  have hconv (x : X) : Convex ℝ (t x) :=
    (convex_Ioi (0 : ℝ)).inter (convex_iInter fun i ↦
      convex_iInter fun _ ↦ convex_Iio (ε i x))
  have hlocal (x : X) : ∃ c : ℝ, ∀ᶠ y in nhds x, c ∈ t y := by
    -- Finitely many constraints are active at x. Each admits a local positive constant.
    have hi (i : ι) (hx : x ∈ f i) :
        ∃ c > 0, ∀ᶠ y in nhds x, y ∈ f i → c < ε i y := by
      refine ⟨ε i x / 2, half_pos (hpos i x hx), ?_⟩
      have := (hε i x hx).eventually (Ioi_mem_nhds (half_lt_self (hpos i x hx)))
      exact eventually_nhdsWithin_iff.mp this
    have hfinite (s : Finset ι) (hs : ∀ i ∈ s, x ∈ f i) :
        ∃ c > 0, ∀ᶠ y in nhds x, ∀ i ∈ s, y ∈ f i → c < ε i y := by
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_pos, Filter.Eventually.of_forall (by simp)⟩
      | @insert i s his ih =>
        obtain ⟨a, ha, hya⟩ := hi i (hs i (by simp))
        obtain ⟨b, hb, hyb⟩ := ih (fun j hj ↦ hs j (by simp [hj]))
        refine ⟨min a b, lt_min ha hb, ?_⟩
        filter_upwards [hya, hyb] with y hya hyb j hj hy
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (min_le_left _ _).trans_lt (hya hy)
        · exact (min_le_right _ _).trans_lt (hyb j hj hy)
    obtain ⟨c, hc, hyc⟩ := hfinite (hf.point_finite x).toFinset (by simp)
    refine ⟨c, ?_⟩
    filter_upwards [hyc, hf.eventually_subset hclosed x] with y hy hsub
    exact ⟨hc, by simpa only [mem_iInter, mem_Iio] using
      (fun i hi ↦ hy i (by simpa using hsub hi) hi)⟩
  obtain ⟨δ, hδ⟩ := exists_continuous_forall_mem_convex_of_local_const hconv hlocal
  refine ⟨δ, fun x ↦ (hδ x).1, fun i x hx ↦ ?_⟩
  exact mem_iInter.mp (mem_iInter.mp (hδ x).2 i) hx

/-- The pointwise union of finitely many locally finite families is locally finite. -/
protected theorem iUnion [Finite κ] {f : κ → ι → Set X} (hf : ∀ k, LocallyFinite (f k)) :
    LocallyFinite fun i ↦ ⋃ k, f k i := by
  simp_rw [locallyFinite_iff_smallSets] at hf ⊢
  intro x
  filter_upwards [Filter.eventually_all.2 fun k ↦ hf k x] with t ht
  simpa only [iUnion_inter, nonempty_iUnion, ofPred_exists] using finite_iUnion ht

/-- A locally finite family has, around every compact set, a neighbourhood meeting only finitely
many of its members. -/
theorem exists_mem_nhdsSet_finite (hf : LocallyFinite f) {K : Set X} (hK : IsCompact K) :
    ∃ W ∈ 𝓝ˢ K, {i | (f i ∩ W).Nonempty}.Finite := by
  refine hK.induction_on ⟨∅, by simp, by simp⟩ (fun s t hst ⟨W, hW, hfin⟩ ↦
    ⟨W, nhdsSet_mono hst hW, hfin⟩) (fun s t ⟨W, hW, hfin⟩ ⟨W', hW', hfin'⟩ ↦
    ⟨W ∪ W', union_mem_nhdsSet hW hW', (hfin.union hfin').subset fun i ↦ by
      simp [inter_union_distrib_left]⟩)
    fun x _ ↦ ?_
  obtain ⟨U, hU, hfin⟩ := hf x
  exact ⟨interior U, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hU), interior U,
    isOpen_interior.mem_nhdsSet.2 subset_rfl,
    hfin.subset fun i ⟨y, hyi, hyU⟩ ↦ ⟨y, hyi, interior_subset hyU⟩⟩

/-- The image of a locally finite family under a closed map with compact fibres is locally finite.
This applies in particular to proper maps. -/
theorem image_of_isClosedMap {Y : Type*} [TopologicalSpace Y] {g : X → Y} (hf : LocallyFinite f)
    (hg : IsClosedMap g) (hfib : ∀ y, IsCompact (g ⁻¹' {y})) :
    LocallyFinite fun i ↦ g '' f i := by
  intro y
  obtain ⟨W, hW, hfin⟩ := hf.exists_mem_nhdsSet_finite (hfib y)
  obtain ⟨V, hV, hVW⟩ := Filter.mem_comap.1 (hg.comap_nhds_le hW)
  exact ⟨V, hV, hfin.subset fun i ⟨_, ⟨x, hx, rfl⟩, hxV⟩ ↦ ⟨x, hx, hVW hxV⟩⟩

/-- The topological multiplicative support of a product of functions with locally finite
multiplicative supports lies in the union of their topological multiplicative supports. -/
@[to_additive /-- The topological support of a sum of functions with locally finite supports lies
in the union of their topological supports. -/]
theorem mulTSupport_finprod_subset {M : Type*} [CommMonoid M] {b : ι → X → M}
    (hb : LocallyFinite fun i ↦ Function.mulSupport (b i)) :
    mulTSupport (fun x ↦ ∏ᶠ i, b i x) ⊆ ⋃ i, mulTSupport (b i) := by
  refine (closure_mono fun x hx ↦ ?_).trans hb.closure_iUnion.subset
  by_contra h
  exact hx (finprod_eq_one_of_forall_eq_one fun i ↦
    Function.notMem_mulSupport.1 fun hi ↦ h (mem_iUnion.2 ⟨i, hi⟩))

end LocallyFinite

namespace TauCeti

open Metric Set

/-- **Closed precise refinement.** An open cover of a paracompact normal space has a locally finite
refinement by closed sets, indexed by the same type, whose `i`-th member lies in the `i`-th open
set. -/
theorem precise_closed_refinement {X ι : Type*} [TopologicalSpace X] [ParacompactSpace X]
    [NormalSpace X] (u : ι → Set X) (uo : ∀ i, IsOpen (u i)) (uc : ⋃ i, u i = univ) :
    ∃ K : ι → Set X, (∀ i, IsClosed (K i)) ∧ ⋃ i, K i = univ ∧ LocallyFinite K ∧
      ∀ i, K i ⊆ u i := by
  obtain ⟨v, hvo, hvc, hvlf, hvu⟩ := precise_refinement u uo uc
  obtain ⟨K, hKc, hKcl, hKv⟩ :=
    exists_iUnion_eq_closed_subset hvo (fun x ↦ hvlf.point_finite x) hvc
  exact ⟨K, hKcl, hKc, hvlf.subset hKv, fun i ↦ (hKv i).trans (hvu i)⟩

/-- Around each point there is a ball such that every member of a locally finite family of closed
sets that meets the ball contains the centre. -/
theorem exists_pos_forall_mem_of_mem_ball {X ι : Type*} [PseudoMetricSpace X]
    {s : ι → Set X} (hs : ∀ i, IsClosed (s i)) (hlf : LocallyFinite s) (x : X) :
    ∃ r > 0, ∀ i, ∀ y ∈ ball x r, y ∈ s i → x ∈ s i := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hlf.eventually_subset hs x)
  exact ⟨r, hr, fun i y hy hys ↦ hball y hy hys⟩

end TauCeti
