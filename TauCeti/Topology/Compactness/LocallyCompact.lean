/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Topology.Constructions.SumProd
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff

/-!
# Local compactness from local data, and lifting compact sets along open maps

A space in which every point has a locally compact neighbourhood is locally compact
(`TauCeti.locallyCompactSpace_of_forall_exists_mem_nhds`). A space admitting a continuous
retraction (left inverse) from a locally compact space is locally compact
(`TauCeti.locallyCompactSpace_of_leftInverse`).

In a locally compact subspace `S`, every neighbourhood within `S` of a compact set contains a
compact one (`TauCeti.exists_mem_nhdsSetWithin_isCompact_subset`), and the tube lemma
`generalized_tube_lemma'` holds with compact neighbourhoods
(`TauCeti.exists_mem_nhdsSetWithin_isCompact_prod_subset`).

In a locally compact, second-countable space there is a countable family of compact sets such that
every compact set `C` and every open set `W ⊇ C` have a member `K` of the family with
`C ⊆ K ⊆ W` (`TauCeti.exists_countable_compact_between`; compare Mathlib's single-set
`exists_compact_between`, which also gives `C ⊆ interior K`). This is what makes hyperspace
topologies defined through compact sets, such as the Fell topology on the closed sets, second
countable. No separation axiom is needed. Combined with `exists_compact_between`, the family can
be chosen so that also `C ⊆ interior K` (`TauCeti.exists_countable_compact_interior_between`).
In a Hausdorff space, every compact set `C` is then the intersection of a decreasing sequence of
members of such a family, each with `C` in its interior (`IsCompact.exists_antitone_iInter_eq`).

On an open subset of a locally compact space, functions eventually bounded above on every compact
subset are eventually bounded above near each point
(`TauCeti.forall_exists_mem_nhds_eventually_forall_le_of_isCompact`). Along an open map `g`, bounds
on compact sets of the products `J x * Gᵢ (g x)` with a continuous positive weight `J` give such
local bounds on the `Gᵢ` near the image
(`TauCeti.forall_mem_image_exists_mem_nhds_eventually_forall_le_of_isCompact_mul`).

Along an open map out of a weakly locally compact space, every compact subset of the range lies in
the image of a compact set (`IsOpenMap.exists_isCompact_subset_image`); if the map is continuous,
every closed compact subset of the range is exactly such an image
(`IsOpenMap.exists_isCompact_image_eq`). This is how a compactness statement about a quotient, such
as a group modulo a kernel, is pulled back to the group.

If a family `g i` converges jointly to `a₀` near `z` along a filter `l` and the target is locally
compact, then each neighbourhood of `a₀` contains a compact neighbourhood `B` of `a₀` and there is
an open neighbourhood of `z` that `g i` maps into `B` for all `i` eventually along `l`
(`Filter.Tendsto.exists_isCompact_eventually_mapsTo`). For a second family `f i` converging
jointly to `q` near `a₀`, there is one open neighbourhood `O` of `z` and compact neighbourhoods
`B` of `a₀` and `C` of `q` such that, for all `i` eventually along `l`, `g i` maps `O` into `B`
and `f i ∘ g i` maps `O` into `C` (`Filter.Tendsto.exists_isCompact_eventually_mapsTo_comp`).

A continuous injection out of a weakly locally compact space into a Hausdorff space is a
topological embedding on an open neighbourhood of any compact set
(`Continuous.exists_opens_isEmbedding_restrict`). Removing a point from a locally compact `T₁`
space yields a locally compact subspace (`Subtype.instLocallyCompactSpaceNe`).

In a locally compact Hausdorff space, let `q` be continuous, above `a` off a compact set `Z`, and
such that every point is joined to `Z` by a preconnected set on which `q` does not increase. Then
for each open neighbourhood `U` of `Z`, the sublevels of `q` just above `a` lie in `U`, and their
closed versions are compact (`TauCeti.exists_gt_setOf_lt_subset_and_isCompact`). In particular
this holds for the sublevels of `q` just above `0` when `q ≤ 0` only on `Z` and rays
`a ↦ σ a x`, `a ∈ [0, 1]`, along which `q` does not increase, join every point to `Z`
(`TauCeti.exists_pos_setOf_lt_subset_and_isCompact`).
-/

public section

open Filter Set Topology

namespace TauCeti

/-- A space in which every point has a locally compact neighbourhood is locally compact. -/
theorem locallyCompactSpace_of_forall_exists_mem_nhds {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, LocallyCompactSpace U) : LocallyCompactSpace X := by
  refine ⟨fun x W hW ↦ ?_⟩
  obtain ⟨U, hU, _⟩ := h x
  have hmap := IsInducing.subtypeVal.map_nhds_of_mem (⟨x, mem_of_mem_nhds hU⟩ : U)
    (by simpa using hU)
  rw [← hmap] at hW ⊢
  obtain ⟨K, hKx, hKW, hKc⟩ := local_compact_nhds hW
  exact ⟨(↑) '' K, Filter.image_mem_map hKx, image_subset_iff.mpr hKW,
    hKc.image continuous_subtypeVal⟩

/-- A space with a continuous left-inverse retraction from a locally compact space is locally
compact. -/
theorem locallyCompactSpace_of_leftInverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace Y] {f : X → Y} {r : Y → X} (hf : Continuous f) (hr : Continuous r)
    (h : Function.LeftInverse r f) : LocallyCompactSpace X := by
  refine ⟨fun x n hn ↦ ?_⟩
  obtain ⟨K, hK_nhds, hKn, hK_comp⟩ := local_compact_nhds
    ((hr.continuousAt (x := f x)).preimage_mem_nhds (by simpa [h x] using hn))
  exact ⟨r '' K, Filter.mem_of_superset (hf.continuousAt.preimage_mem_nhds hK_nhds)
    fun y hy ↦ ⟨f y, hy, h y⟩, image_subset_iff.mpr hKn, hK_comp.image hr⟩

/-- **Compact neighbourhoods in a locally compact subspace.** If `S` is locally compact, every
neighbourhood `u` within `S` of a compact set `K ⊆ S` contains a compact neighbourhood `L ⊆ S` of
`K` within `S`. This is `exists_compact_between` in the subspace `S`, read in `X`. -/
theorem exists_mem_nhdsSetWithin_isCompact_subset {X : Type*} [TopologicalSpace X]
    {S K u : Set X} [LocallyCompactSpace S] (hK : IsCompact K) (hKS : K ⊆ S) (hu : u ∈ 𝓝ˢ[S] K) :
    ∃ L ∈ 𝓝ˢ[S] K, IsCompact L ∧ L ⊆ S ∩ u := by
  obtain ⟨v, hv, hKv, hvu⟩ := mem_nhdsSetWithin.1 hu
  have hK' : IsCompact ((↑) ⁻¹' K : Set S) := by
    rwa [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKS]
  obtain ⟨L, hL, hKL, hLv⟩ :=
    exists_compact_between hK' (hv.preimage continuous_subtypeVal) (preimage_mono hKv)
  have hLK := mem_nhdsSet_subtype_iff_nhdsSetWithin.1 (subset_interior_iff_mem_nhdsSet.1 hKL)
  rw [Subtype.image_preimage_coe, inter_eq_right.2 hKS] at hLK
  refine ⟨(↑) '' L, hLK, hL.image continuous_subtypeVal, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z.property, hvu ⟨hLv hz, z.property⟩⟩

/-- **A countable family of compact sets between compact and open sets.** In a locally compact,
second-countable space there is a countable family of compact sets such that every compact set
`C` and every open set `W` containing it have a member `K` of the family with `C ⊆ K ⊆ W`. -/
theorem exists_countable_compact_between (X : Type*) [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] :
    ∃ 𝒦 : Set (Set X), 𝒦.Countable ∧ (∀ K ∈ 𝒦, IsCompact K) ∧
      ∀ C W, IsCompact C → IsOpen W → C ⊆ W → ∃ K ∈ 𝒦, C ⊆ K ∧ K ⊆ W := by
  classical
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis X
  have := hBc.to_subtype
  let P : B × B → Set X → Prop := fun p K ↦ IsCompact K ∧ (p.1 : Set X) ⊆ K ∧ K ⊆ p.2
  -- For each pair of basic sets `(b, b')`, a compact `K` with `b ⊆ K ⊆ b'` if there is one.
  have hchoice (p : B × B) : ∃ K, IsCompact K ∧ ((∃ K', P p K') → P p K) := by
    by_cases h : ∃ K', P p K'
    · exact ⟨h.choose, h.choose_spec.1, fun _ ↦ h.choose_spec⟩
    · exact ⟨∅, isCompact_empty, fun h' ↦ absurd h' h⟩
  choose K hK hKP using hchoice
  -- The family consists of the finite unions of these compact sets.
  refine ⟨range fun s : Finset (B × B) ↦ ⋃ p ∈ s, K p, countable_range _,
    forall_mem_range.2 fun s ↦ s.isCompact_biUnion fun p _ ↦ hK p, fun C W hC hW hCW ↦ ?_⟩
  -- Every point of `C` lies in a basic set `b` with `b ⊆ K ⊆ b' ⊆ W` for a compact `K`.
  have hloc (x : X) (hx : x ∈ C) :
      ∃ p : B × B, x ∈ (p.1 : Set X) ∧ (∃ K, P p K) ∧ (p.2 : Set X) ⊆ W := by
    obtain ⟨b', hb', hxb', hb'W⟩ := hB.exists_subset_of_mem_open (hCW hx) hW
    obtain ⟨N, hN, hNb', hNc⟩ := local_compact_nhds ((hB.isOpen hb').mem_nhds hxb')
    obtain ⟨b, hb, hxb, hbN⟩ := hB.mem_nhds_iff.1 hN
    exact ⟨(⟨b, hb⟩, ⟨b', hb'⟩), hxb, ⟨N, hNc, hbN, hNb'⟩, hb'W⟩
  choose p hxp hpK hpW using hloc
  obtain ⟨t, ht⟩ := hC.elim_nhds_subcover' (fun x hx ↦ ((p x hx).1 : Set X))
    fun x hx ↦ (hB.isOpen (p x hx).1.property).mem_nhds (hxp x hx)
  refine ⟨_, ⟨t.image fun x : C ↦ p x x.property, rfl⟩, fun y hy ↦ ?_, iUnion₂_subset fun q hq ↦ ?_⟩
  · obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_biUnion (Finset.mem_image_of_mem _ hxt) ((hKP _ (hpK x x.property)).2.1 hyx)
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
    exact (hKP _ (hpK x x.property)).2.2.trans (hpW x x.property)

/-- **A countable family of compact neighbourhoods between compact and open sets.** In a locally
compact, second-countable space there is a countable family of compact sets such that every
compact set `C` and every open set `W` containing it have a member `K` of the family with
`C ⊆ interior K` and `K ⊆ W`. -/
theorem exists_countable_compact_interior_between (X : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] :
    ∃ 𝒦 : Set (Set X), 𝒦.Countable ∧ (∀ K ∈ 𝒦, IsCompact K) ∧
      ∀ C W, IsCompact C → IsOpen W → C ⊆ W → ∃ K ∈ 𝒦, C ⊆ interior K ∧ K ⊆ W := by
  obtain ⟨𝒦, h𝒦c, h𝒦, hbetween⟩ := exists_countable_compact_between X
  refine ⟨𝒦, h𝒦c, h𝒦, fun C W hC hW hCW ↦ ?_⟩
  -- A compact neighbourhood `L` of `C` inside `W`, then a member of the family between `L` and `W`.
  obtain ⟨L, hL, hCL, hLW⟩ := exists_compact_between hC hW hCW
  obtain ⟨K, hK, hLK, hKW⟩ := hbetween L W hL hW hLW
  exact ⟨K, hK, hCL.trans (interior_mono hLK), hKW⟩

/-- **The tube lemma with compact neighbourhoods.** If `S` and `T` are locally compact and `U` is
a neighbourhood within `S ×ˢ T` of the product of compact sets `P ⊆ S` and `Q ⊆ T`, then `P` and
`Q` have compact neighbourhoods `P' ⊆ S` and `Q' ⊆ T` within `S` and `T` with `P' ×ˢ Q' ⊆ U`.
This refines `generalized_tube_lemma'`. -/
theorem exists_mem_nhdsSetWithin_isCompact_prod_subset {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {S : Set X} {T : Set Y} [LocallyCompactSpace S] [LocallyCompactSpace T]
    {P : Set X} {Q : Set Y} (hP : IsCompact P) (hQ : IsCompact Q) (hPS : P ⊆ S) (hQT : Q ⊆ T)
    {U : Set (X × Y)} (hU : U ∈ 𝓝ˢ[S ×ˢ T] (P ×ˢ Q)) :
    ∃ P' ∈ 𝓝ˢ[S] P, ∃ Q' ∈ 𝓝ˢ[T] Q,
      IsCompact P' ∧ IsCompact Q' ∧ P' ⊆ S ∧ Q' ⊆ T ∧ P' ×ˢ Q' ⊆ U := by
  obtain ⟨u, hu, v, hv, huv⟩ := generalized_tube_lemma' hP hQ hU
  obtain ⟨P', hP'P, hP', hP'S⟩ := exists_mem_nhdsSetWithin_isCompact_subset hP hPS hu
  obtain ⟨Q', hQ'Q, hQ', hQ'T⟩ := exists_mem_nhdsSetWithin_isCompact_subset hQ hQT hv
  exact ⟨P', hP'P, Q', hQ'Q, hP', hQ', fun a ha ↦ (hP'S ha).1, fun b hb ↦ (hQ'T hb).1,
    (prod_mono (fun a ha ↦ (hP'S ha).2) fun b hb ↦ (hQ'T hb).2).trans huv⟩

/-- **Local bounds from bounds on compact sets.** On an open subset `O` of a locally compact
space, if functions `gᵢ` are eventually bounded above on every compact subset of `O` along `l`,
then they are eventually bounded above on a neighbourhood of every point of `O`. -/
theorem forall_exists_mem_nhds_eventually_forall_le_of_isCompact {X ι β : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [Preorder β] {O : Set X} (hO : IsOpen O)
    {l : Filter ι} {g : ι → X → β}
    (hbd : ∀ K, IsCompact K → K ⊆ O → ∃ A, ∀ᶠ i in l, ∀ y ∈ K, g i y ≤ A) :
    ∀ y ∈ O, ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ i in l, ∀ x ∈ N, g i x ≤ A := fun y hy ↦ by
  obtain ⟨N, hN, hNO, hNc⟩ := local_compact_nhds (hO.mem_nhds hy)
  exact ⟨N, hN, hbd N hNc hNO⟩

/-- **Local bounds on the image of an open map, through a positive weight.** Let `g` be an open
map out of a locally compact space, `O` an open set and `J` a weight, continuous and positive on
`O`. If the products `J x * Gᵢ (g x)` are eventually bounded above on every compact subset of `O`
along `l`, then the functions `Gᵢ` are eventually bounded above on a neighbourhood of every point
of `g(O)`: on a compact set `J` is bounded below by a positive constant. -/
theorem forall_mem_image_exists_mem_nhds_eventually_forall_le_of_isCompact_mul {X Y ι 𝕜 : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace Y] [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [ClosedIicTopology 𝕜] {O : Set X} (hO : IsOpen O)
    {g : X → Y} (hg : IsOpenMap g) {J : X → 𝕜} (hJ : ContinuousOn J O) (hJ₀ : ∀ x ∈ O, 0 < J x)
    {l : Filter ι} {G : ι → Y → 𝕜}
    (hbd : ∀ K, IsCompact K → K ⊆ O → ∃ A, ∀ᶠ i in l, ∀ x ∈ K, J x * G i (g x) ≤ A) :
    ∀ y ∈ g '' O, ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ i in l, ∀ x ∈ N, G i x ≤ A := by
  -- On a compact set the weight is bounded below by its minimum, which is positive.
  have hbd' (K : Set X) (hK : IsCompact K) (hKO : K ⊆ O) :
      ∃ A, ∀ᶠ i in l, ∀ x ∈ K, G i (g x) ≤ A := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, .of_forall fun _ _ h ↦ h.elim⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne (hJ.mono hKO)
    have hc := hJ₀ x₀ (hKO hx₀)
    obtain ⟨A, hA⟩ := hbd K hK hKO
    refine ⟨max A 0 / J x₀, hA.mono fun i hi y hy ↦ ?_⟩
    rcases lt_or_ge (G i (g y)) 0 with h0 | h0
    · exact h0.le.trans (div_nonneg (le_max_right _ _) hc.le)
    · rw [le_div_iff₀ hc, mul_comm]
      exact (mul_le_mul_of_nonneg_right (hmin hy) h0).trans ((hi y hy).trans (le_max_left _ _))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨N, hN, A, hA⟩ := forall_exists_mem_nhds_eventually_forall_le_of_isCompact hO hbd' x hx
  exact ⟨g '' N, hg.image_mem_nhds hN, A, hA.mono fun i hi ↦ forall_mem_image.2 hi⟩

/-- Let `q` be a continuous function which is above `a` off a compact set `Z`, and suppose every
point `x` lies in a preconnected set meeting `Z` on which `q ≤ q x`. Then for every open
neighbourhood `U` of `Z` there is `m > a` such that the sublevel `{q < m}` lies in `U` and the
closed sublevels `{q ≤ δ}`, `δ < m`, are compact: they lie in a compact neighbourhood of `Z`
inside `U`, on whose boundary `q ≥ m`. -/
theorem exists_gt_setOf_lt_subset_and_isCompact {X α : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [NoMaxOrder α] {Z U : Set X} (hZ : IsCompact Z) (hU : IsOpen U)
    (hZU : Z ⊆ U) {q : X → α} (hq : Continuous q) {a : α} (hqZ : ∀ x, q x ≤ a → x ∈ Z)
    (hpath : ∀ x, ∃ C : Set X, IsPreconnected C ∧ x ∈ C ∧ (C ∩ Z).Nonempty ∧ ∀ y ∈ C, q y ≤ q x) :
    ∃ m, a < m ∧ {x | q x < m} ⊆ U ∧ ∀ δ < m, IsCompact {x | q x ≤ δ} := by
  obtain ⟨N, hNc, hZN, hNU⟩ := exists_compact_between hZ hU hZU
  obtain ⟨m, hm, hmN⟩ : ∃ m, a < m ∧ ∀ x ∈ N \ interior N, m ≤ q x :=
    (hNc.diff isOpen_interior).exists_forall_le' hq.continuousOn fun x hx ↦
      not_le.1 fun hle ↦ hx.2 (hZN (hqZ x hle))
  -- A point with `q < m` is joined to `Z` without crossing the boundary of `N`.
  have hqN (x : X) (hx : q x < m) : x ∈ interior N := by
    obtain ⟨C, hC, hxC, hCZ, hCq⟩ := hpath x
    refine hC.subset_left_of_subset_union isOpen_interior hNc.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) (fun y hy ↦ ?_)
      (hCZ.mono (inter_subset_inter_right _ hZN)) hxC
    by_cases hyN : y ∈ N
    · exact Or.inl (by_contra fun hint ↦ (hmN y ⟨hyN, hint⟩).not_gt ((hCq y hy).trans_lt hx))
    · exact Or.inr hyN
  refine ⟨m, hm, fun x hx ↦ hNU (interior_subset (hqN x hx)), fun δ hδ ↦ ?_⟩
  exact hNc.of_isClosed_subset (isClosed_le hq continuous_const) fun x hx ↦
    interior_subset (hqN x (lt_of_le_of_lt hx hδ))

/-- Let `q` be a continuous real function on a locally compact Hausdorff space with `q ≤ 0` only
on a compact set `Z`, and let the rays `a ↦ σ a x`, continuous on `[0, 1]`, start in `Z` at
`a = 0`, end at `x` for `a = 1`, and not increase `q` beyond `q x`. Then for every open
neighbourhood `U` of `Z` there is `m > 0` such that `{q < m}` lies in `U` and the closed sublevels
`{q ≤ δ}`, `δ < m`, are compact. -/
theorem exists_pos_setOf_lt_subset_and_isCompact {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] {Z U : Set X} (hZ : IsCompact Z) (hU : IsOpen U)
    (hZU : Z ⊆ U) {q : X → ℝ} (hq : Continuous q) (hqZ : ∀ x, q x ≤ 0 → x ∈ Z)
    (σ : ℝ → X → X) (hσ : ∀ x, ContinuousOn (fun a ↦ σ a x) (Icc 0 1))
    (hσq : ∀ a ∈ Icc (0 : ℝ) 1, ∀ x, q (σ a x) ≤ q x) (hσ₁ : ∀ x, σ 1 x = x)
    (hσZ : ∀ x, σ 0 x ∈ Z) :
    ∃ m > 0, {x | q x < m} ⊆ U ∧ ∀ δ < m, IsCompact {x | q x ≤ δ} :=
  exists_gt_setOf_lt_subset_and_isCompact hZ hU hZU hq hqZ fun x ↦
    ⟨(fun a ↦ σ a x) '' Icc 0 1, isPreconnected_Icc.image _ (hσ x),
      ⟨1, ⟨zero_le_one, le_rfl⟩, hσ₁ x⟩, ⟨σ 0 x, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hσZ x⟩, by
        rintro _ ⟨a, ha, rfl⟩
        exact hσq a ha x⟩

end TauCeti

/-- Along an open map out of a weakly locally compact space, every compact subset of the range is
contained in the image of a compact set. -/
theorem IsOpenMap.exists_isCompact_subset_image {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [WeaklyLocallyCompactSpace X] {f : X → Y} (hf : IsOpenMap f)
    {K : Set Y} (hK : IsCompact K) (hKf : K ⊆ range f) :
    ∃ L : Set X, IsCompact L ∧ K ⊆ f '' L := by
  choose s hc hmem using fun x : X ↦ exists_compact_mem_nhds x
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x ↦ f '' interior (s x))
    (fun x ↦ hf _ isOpen_interior) fun _ hy ↦ by
      obtain ⟨x, rfl⟩ := hKf hy
      exact mem_iUnion.2 ⟨x, mem_image_of_mem f (mem_interior_iff_mem_nhds.2 (hmem x))⟩
  refine ⟨⋃ x ∈ t, s x, t.isCompact_biUnion fun x _ ↦ hc x, ht.trans ?_⟩
  rw [image_iUnion₂]
  exact iUnion₂_mono fun x _ ↦ image_mono interior_subset

/-- Along a continuous open map out of a weakly locally compact space, every closed compact subset
of the range is the image of a compact set: the intersection of its preimage with a compact set
whose image covers it. -/
theorem IsOpenMap.exists_isCompact_image_eq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [WeaklyLocallyCompactSpace X] {f : X → Y} (hf : IsOpenMap f)
    (hfc : Continuous f) {K : Set Y} (hK : IsCompact K) (hKc : IsClosed K) (hKf : K ⊆ range f) :
    ∃ L : Set X, IsCompact L ∧ f '' L = K := by
  obtain ⟨L, hL, hKL⟩ := hf.exists_isCompact_subset_image hK hKf
  refine ⟨L ∩ f ⁻¹' K, hL.inter_right (hKc.preimage hfc), ?_⟩
  rw [image_inter_preimage, inter_eq_right.2 hKL]

/-- A continuous injection from a weakly locally compact space into a Hausdorff space restricts
to a topological embedding on some open neighbourhood of any compact set. -/
theorem Continuous.exists_opens_isEmbedding_restrict {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [WeaklyLocallyCompactSpace X] [T2Space Y] {f : X → Y}
    (hf : Continuous f) (hinj : Function.Injective f) {K : Set X} (hK : IsCompact K) :
    ∃ W : TopologicalSpace.Opens X, K ⊆ W ∧ IsEmbedding fun q : W => f q := by
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have h : IsEmbedding fun q : L => f q :=
    ((hf.comp continuous_subtypeVal).isClosedEmbedding
      (hinj.comp Subtype.val_injective)).isEmbedding
  exact ⟨⟨interior L, isOpen_interior⟩, hKL, h.comp (IsEmbedding.inclusion interior_subset)⟩

/-- Removing a point from a locally compact `T₁` space yields a locally compact subspace. -/
instance Subtype.instLocallyCompactSpaceNe {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T1Space X] {x₀ : X} : LocallyCompactSpace {x : X // x ≠ x₀} :=
  isClosed_singleton.isOpen_compl.locallyCompactSpace

/-- In a Hausdorff space, let `K n` be closed sets, for instance compact ones, such that every
compact set `C` inside an open set `W` has some `K n` with `C ⊆ interior (K n)` and `K n ⊆ W`.
Then every compact set `C` is the intersection of a decreasing sequence of members `K (D n)` of
the family, each with `C` in its interior. -/
theorem IsCompact.exists_antitone_iInter_eq {E : Type*} [TopologicalSpace E] [T2Space E]
    {C : Set E} (hC : IsCompact C) {K : ℕ → Set E} (hK : ∀ i, IsClosed (K i))
    (hB : ∀ C W, IsCompact C → IsOpen W → C ⊆ W → ∃ n, C ⊆ interior (K n) ∧ K n ⊆ W) :
    ∃ D : ℕ → ℕ, Antitone (K ∘ D) ∧ (∀ n, C ⊆ interior (K (D n))) ∧ ⋂ n, K (D n) = C := by
  classical
  -- The open sets `V m` containing `C` have intersection `C`.
  let V (m : ℕ) : Set E := if Disjoint (K m) C then (K m)ᶜ else univ
  have hVo (m : ℕ) : IsOpen (V m) := by
    by_cases h : Disjoint (K m) C <;> simp [V, h, (hK m).isOpen_compl]
  have hVC (m : ℕ) : C ⊆ V m := by
    by_cases h : Disjoint (K m) C
    · simpa [V, h] using h.symm.subset_compl_right
    · simp [V, h]
  choose f hf₁ hf₂ using fun W (hW : IsOpen W) (hCW : C ⊆ W) ↦ hB C W hC hW hCW
  let S := {n : ℕ // C ⊆ interior (K n)}
  let next (m : ℕ) (n : S) : S :=
    ⟨f _ ((hVo m).inter isOpen_interior) (subset_inter (hVC m) n.property), hf₁ _ _ _⟩
  let D : ℕ → S := fun m ↦ Nat.rec ⟨f _ (hVo 0) (hVC 0), hf₁ _ _ _⟩ (fun m n ↦ next (m + 1) n) m
  have hDV (m : ℕ) : K (D m).val ⊆ V m := by
    cases m with
    | zero => exact hf₂ _ _ _
    | succ m => exact (hf₂ _ _ _).trans inter_subset_left
  refine ⟨fun m ↦ (D m).val, antitone_nat_of_succ_le fun m ↦
    (hf₂ _ _ _).trans (inter_subset_right.trans interior_subset), fun m ↦ (D m).property,
    Subset.antisymm (fun x hx ↦ ?_) (subset_iInter fun m ↦ (D m).property.trans interior_subset)⟩
  by_contra hxC
  obtain ⟨m, hxm, hmC⟩ := hB {x} Cᶜ isCompact_singleton hC.isClosed.isOpen_compl
    (singleton_subset_iff.2 hxC)
  have hV : V m = (K m)ᶜ := by simp [V, subset_compl_iff_disjoint_right.1 hmC]
  have hxV := hDV m (mem_iInter.1 hx m)
  rw [hV] at hxV
  exact hxV (interior_subset (hxm rfl))

section Tendsto

variable {κ Z A F : Type*} [TopologicalSpace Z] [TopologicalSpace A] [TopologicalSpace F]
  {l : Filter κ} {z : Z} {a₀ : A} {q : F}

/-- If `g i : Z → A` converges jointly to `a₀` at `z` along `l` and `A` is locally compact, then
inside any neighbourhood `S` of `a₀` there is a compact neighbourhood `B` of `a₀` and an open
neighbourhood `O` of `z` that `g i` maps into `B`, for all `i` eventually along `l`. -/
theorem Filter.Tendsto.exists_isCompact_eventually_mapsTo [LocallyCompactSpace A]
    {g : κ → Z → A} (hg : Tendsto (fun x : κ × Z ↦ g x.1 x.2) (l ×ˢ 𝓝 z) (𝓝 a₀)) {S : Set A}
    (hS : S ∈ 𝓝 a₀) :
    ∃ (O : Set Z) (B : Set A), IsOpen O ∧ z ∈ O ∧ IsCompact B ∧ B ∈ 𝓝 a₀ ∧ B ⊆ S ∧
      ∀ᶠ i in l, MapsTo (g i) O B := by
  obtain ⟨B, ⟨hBn, hB⟩, hBS⟩ := (compact_basis_nhds a₀).mem_iff.1 hS
  obtain ⟨O, hOo, hzO, hO⟩ := hg.exists_isOpen_eventually_mapsTo hBn
  exact ⟨O, B, hOo, hzO, hB, hBn, hBS, hO⟩

/-- Let `g i : Z → A` converge jointly to `a₀` at `z` and `f i : A → F` converge jointly to `q`
at `a₀`, along the filter `l` on the indices. Then there are an open `O ∋ z` and compact
neighbourhoods `B ⊆ S` of `a₀` and `C ⊆ T` of `q` such that, for all `i` eventually along `l`,
`g i` maps `O` into `B` and `f i ∘ g i` maps `O` into `C`. -/
theorem Filter.Tendsto.exists_isCompact_eventually_mapsTo_comp [LocallyCompactSpace A]
    [LocallyCompactSpace F]
    {g : κ → Z → A} {f : κ → A → F}
    (hg : Tendsto (fun x : κ × Z ↦ g x.1 x.2) (l ×ˢ 𝓝 z) (𝓝 a₀))
    (hf : Tendsto (fun x : κ × A ↦ f x.1 x.2) (l ×ˢ 𝓝 a₀) (𝓝 q))
    {S : Set A} (hS : S ∈ 𝓝 a₀) {T : Set F} (hT : T ∈ 𝓝 q) :
    ∃ (O : Set Z) (B : Set A) (C : Set F), IsOpen O ∧ z ∈ O ∧
      IsCompact B ∧ B ∈ 𝓝 a₀ ∧ B ⊆ S ∧ IsCompact C ∧ C ∈ 𝓝 q ∧ C ⊆ T ∧
      ∀ᶠ i in l, MapsTo (g i) O B ∧ MapsTo (f i ∘ g i) O C := by
  obtain ⟨D, C, hDo, hqD, hC, hCn, hCT, hD⟩ := hf.exists_isCompact_eventually_mapsTo hT
  obtain ⟨O, B, hOo, hzO, hB, hBn, hBS, hO⟩ :=
    hg.exists_isCompact_eventually_mapsTo (inter_mem hS (hDo.mem_nhds hqD))
  refine ⟨O, B, C, hOo, hzO, hB, hBn, hBS.trans inter_subset_left, hC, hCn, hCT, ?_⟩
  filter_upwards [hO, hD] with i hiO hiD
  exact ⟨hiO, hiD.comp (hiO.mono_right (hBS.trans inter_subset_right))⟩

end Tendsto
