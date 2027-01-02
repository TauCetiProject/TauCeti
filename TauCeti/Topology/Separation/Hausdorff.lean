/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# Closed equalizers, limits of coincidences, compact sets and closed covers in Hausdorff spaces

Mathlib's `isClosed_eq` shows that the locus `{ x : X | f x = g x }` where two continuous maps into
a Hausdorff space agree is closed. Intersecting over one or two arbitrary index types (possibly
propositions, for bounded quantifiers) shows that the simultaneous agreement locus of a singly or
doubly indexed family of pairs of continuous maps into Hausdorff spaces is closed. In the same
vein, if the values of a map `g` near `b` keep meeting the image under a map `f` of every
neighbourhood of `a`, then `g b = f a` when both maps are continuous there and the target is
Hausdorff. The points where a continuous map avoids finitely many continuously varying values
form an open set; so if a continuous map `f` avoids at `x` the limits of finitely many converging
values, it avoids the values themselves, eventually, on a whole neighbourhood of `x`, since the
pairs `(c, y)` with `f y` off every `c i` form an open set. For the same reason, finitely many
maps continuous at a point and taking pairwise distinct values there stay pairwise distinct near
that point. Mathlib's `Set.EqOn.of_subset_closure` says that two maps continuous on `t` which
agree on a subset `s` of `t` dense in `t` agree on `t`; likewise, if at every point of `s` a map
takes the value of one of finitely many maps, the index depending on the point, the same holds at
every point of `t`, since the locus where it agrees with some one of them is closed.

Mathlib's `image_closure_of_isCompact` identifies the image of a compact closure with the closure
of the image, for a map into a Hausdorff space that is continuous on that closure. If the target is
only an R₁ space, such as a topological group that need not be Hausdorff, a map that is continuous
on the closure of a relatively compact set still sends it to a relatively compact set
(`IsCompact.closure_image`).
A compact set `K` need not be a neighbourhood of any of its points, but near a point `x ≠ a` it can
be replaced by a compact set that misses `a` (`IsCompact.exists_isCompact_notMem_eventually`). No
local compactness is assumed.

Mathlib's `ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE` upgrades agreement on a punctured
neighbourhood of a non-isolated point to agreement on a neighbourhood; evaluating at the point gives
`ContinuousAt.eq_of_eventuallyEq_nhdsNE`.

The Hausdorff property can be checked on the members of a locally finite closed cover, in particular
on two closed subspaces that cover the space. Closedness is needed: the line with two origins is the
union of two open subspaces homeomorphic to `ℝ`, but it is not Hausdorff.

## Main results

* `TauCeti.isClosed_forall_eq`: `{ x : X | ∀ i, f i x = g i x }` is closed for continuous maps
  into Hausdorff spaces.
* `TauCeti.isClosed_forall₂_eq`: `{ x : X | ∀ i j, f i j x = g i j x }` is closed for doubly
  indexed continuous maps into Hausdorff spaces.
* `TauCeti.eq_of_frequently_mem_image`: if `g y` keeps meeting `f` of every neighbourhood of `a`
  as `y → b`, then `g b = f a` for maps into a Hausdorff space continuous at `a` and `b`.
* `TauCeti.isOpen_forall_ne_fun`: `{ x : X | ∀ i, f x ≠ g x i }` is open for continuous maps into
  a Hausdorff space and finitely many indices.
* `TauCeti.exists_eq_of_subset_closure`: if `f` agrees at each point of `s` with one of finitely
  many maps `g i`, all continuous on `t` with `s ⊆ t ⊆ closure s`, then so it does on `t`.
* `TauCeti.exists_mem_nhds_eventually_subset_setOf_forall_ne`: if `f x` avoids the limits `c₀ i`
  of finitely many converging values `cₙ i`, a neighbourhood of `x` eventually avoids the `cₙ i`.
* `TauCeti.eventually_injOn_of_continuousAt`: continuous maps through distinct points stay
  pairwise distinct nearby.
* `TauCeti.isCompact_biInter`: in a Hausdorff space the intersection of a nonempty family of
  compact sets is compact.
* `IsOpen.offDiag`: the off-diagonal of an open set in a Hausdorff space is open.
* `IsCompact.closure_image`: a map into an R₁ space, continuous on the closure of `s`, sends a set
  `s` with compact closure to a set with compact closure.
* `IsCompact.closure_range_comp`: a continuous map into an R₁ space preserves relative compactness
  of the range of a family.
* `DenseRange.closure_range_comp`: the range of a continuous map from a compact space into a
  Hausdorff space is the closure of its values along a family with dense range.
* `IsCompact.exists_isCompact_notMem_eventually`: for `K` compact and `x ≠ a`, some compact set
  misses `a` and contains all points of `K` close to `x`.
* `ContinuousAt.eq_of_eventuallyEq_nhdsNE`: two maps into a Hausdorff space continuous at a
  non-isolated point `x` that agree on a punctured neighbourhood of `x` agree at `x`.
* `LocallyFinite.t2Space_of_iUnion_eq_univ`: a space covered by a locally finite family of closed
  Hausdorff subspaces is Hausdorff.
* `IsClosed.t2Space_of_union_eq_univ`: a space that is the union of two closed Hausdorff subspaces
  is Hausdorff.
-/

public section

open Filter Topology

namespace TauCeti

/-- The locus where an indexed family of pairs of continuous maps into Hausdorff spaces agree is
closed. -/
theorem isClosed_forall_eq {X : Type*} [TopologicalSpace X] {ι : Sort*} {α : ι → Type*}
    [∀ i, TopologicalSpace (α i)] [∀ i, T2Space (α i)] {f g : ∀ i, X → α i}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    IsClosed { x : X | ∀ i, f i x = g i x } := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_eq (hf i) (hg i)

/-- The locus where a doubly indexed family of pairs of continuous maps into Hausdorff spaces agree
is closed. -/
theorem isClosed_forall₂_eq {X : Type*} [TopologicalSpace X] {ι : Sort*} {κ : ι → Sort*}
    {α : ∀ i, κ i → Type*} [∀ i j, TopologicalSpace (α i j)] [∀ i j, T2Space (α i j)]
    {f g : ∀ i j, X → α i j} (hf : ∀ i j, Continuous (f i j))
    (hg : ∀ i j, Continuous (g i j)) :
    IsClosed { x : X | ∀ i j, f i j x = g i j x } := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_forall_eq (hf i) (hg i)

/-- If, for every neighbourhood `s` of `a`, there are points `y` arbitrarily close to `b` with
`g y ∈ f '' s`, then `g b = f a`, for maps `f` and `g` into a Hausdorff space continuous at `a` and
`b`. -/
theorem eq_of_frequently_mem_image {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] {f : X → Z} {g : Y → Z} {a : X} {b : Y}
    (hf : ContinuousAt f a) (hg : ContinuousAt g b)
    (hacc : ∀ s ∈ 𝓝 a, ∃ᶠ y in 𝓝 b, g y ∈ f '' s) : g b = f a := by
  by_contra hne
  obtain ⟨V, W, hV, hW, hbV, haW, hVW⟩ := t2_separation hne
  obtain ⟨y, ⟨x, hx, hxy⟩, hyV⟩ := ((hacc _ (hf.preimage_mem_nhds (hW.mem_nhds haW))).and_eventually
    (hg.preimage_mem_nhds (hV.mem_nhds hbV))).exists
  exact Set.disjoint_left.1 hVW hyV (hxy ▸ hx)

/-- The points where a continuous map into a Hausdorff space avoids finitely many continuously
varying values `g x i` form an open set. -/
theorem isOpen_forall_ne_fun {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [Finite ι] {f : X → Y} {g : X → ι → Y} (hf : Continuous f) (hg : Continuous g) :
    IsOpen {x : X | ∀ i, f x ≠ g x i} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_ne_fun hf ((continuous_apply i).comp hg)

/-- **Coincidence with one of finitely many maps passes to the closure.** Let `f` and finitely many
maps `g i` into a Hausdorff space be continuous on `t`, and let `s ⊆ t ⊆ closure s`. If at every
point of `s` the map `f` agrees with some `g i`, then so it does at every point of `t`. This is the
finite-family version of Mathlib's `Set.EqOn.of_subset_closure`. -/
theorem exists_eq_of_subset_closure {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Finite ι] {s t : Set X} {f : X → Y} {g : ι → X → Y}
    (h : ∀ x ∈ s, ∃ i, f x = g i x) (hf : ContinuousOn f t) (hg : ∀ i, ContinuousOn (g i) t)
    (hst : s ⊆ t) (hts : t ⊆ closure s) {x : X} (hx : x ∈ t) : ∃ i, f x = g i x := by
  by_contra! hne
  have : (𝓝[s] x).NeBot := mem_closure_iff_clusterPt.mp (hts hx)
  -- Near `x` within `s`, the map `f` differs from every `g i`, by continuity at `x`.
  have hev : ∀ᶠ y in 𝓝[s] x, ∀ i, f y ≠ g i y := eventually_all.2 fun i ↦
    (((hf x hx).mono_left (nhdsWithin_mono _ hst)).prodMk_nhds
      ((hg i x hx).mono_left (nhdsWithin_mono _ hst))).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (hne i))
  obtain ⟨y, hy, hys⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨i, hi⟩ := h y hys
  exact hy i hi

/-- **Staying off converging values.** Let `f` be a continuous map into a Hausdorff space, and let
finitely many values `cₙ i` converge to `c₀ i` along `l`. If `f x ≠ c₀ i` for every `i`, then some
neighbourhood `N` of `x` satisfies: eventually, `f` avoids every `cₙ i` on `N`. For instance, a
point of the plane off the limits of finitely many moving punctures has one neighbourhood which
eventually avoids the punctures. -/
theorem exists_mem_nhds_eventually_subset_setOf_forall_ne {X Y ι α : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [Finite ι] {f : X → Y} (hf : Continuous f) {l : Filter α}
    {c : α → ι → Y} {c₀ : ι → Y} (hc : Tendsto c l (𝓝 c₀)) {x : X} (hx : ∀ i, f x ≠ c₀ i) :
    ∃ N ∈ 𝓝 x, ∀ᶠ n in l, N ⊆ {y | ∀ i, f y ≠ c n i} := by
  -- The pairs `(c, y)` with `f y` off every value of `c` form an open set containing `(c₀, x)`.
  have hO : IsOpen {q : (ι → Y) × X | ∀ i, f q.2 ≠ q.1 i} :=
    isOpen_forall_ne_fun (hf.comp continuous_snd) continuous_fst
  have hmem : (c₀, x) ∈ {q : (ι → Y) × X | ∀ i, f q.2 ≠ q.1 i} := hx
  obtain ⟨U, hU, N, hN, hUN⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds hmem)
  exact ⟨N, hN, (hc.eventually hU).mono fun n hn y hy ↦ hUN (Set.mk_mem_prod hn hy)⟩

/-- **Branches through distinct points stay apart.** Maps `f w`, for `w` in a finite set `s`, into
a Hausdorff space, continuous at `x` with `f w x = w`, are pairwise distinct near `x`. -/
theorem eventually_injOn_of_continuousAt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {s : Finset Y} {f : Y → X → Y} {x : X}
    (hf : ∀ w ∈ s, f w x = w ∧ ContinuousAt (f w) x) :
    ∀ᶠ z in 𝓝 x, Set.InjOn (fun w ↦ f w z) s := by
  have h : ∀ᶠ z in 𝓝 x, ∀ w ∈ s, ∀ w' ∈ s, w ≠ w' → f w z ≠ f w' z :=
    s.eventually_all.2 fun w hw ↦ s.eventually_all.2 fun w' hw' ↦ by
      by_cases hww : w = w'
      · exact Eventually.of_forall fun _ h ↦ absurd hww h
      · exact (((hf w hw).2.ne_iff_eventually_ne (hf w' hw').2).1
          (by rwa [(hf w hw).1, (hf w' hw').1])).mono fun _ h _ ↦ h
  exact h.mono fun z hz w hw w' hw' he ↦ by_contra fun hne ↦ hz w hw w' hw' hne he

/-- In a Hausdorff space the intersection of a nonempty family of compact sets is compact: it is a
closed subset of any one of them. -/
theorem isCompact_biInter {X ι : Type*} [TopologicalSpace X] [T2Space X] {s : Set ι}
    {C : ι → Set X} (hs : s.Nonempty) (hC : ∀ i ∈ s, IsCompact (C i)) :
    IsCompact (⋂ i ∈ s, C i) := by
  obtain ⟨i₀, hi₀⟩ := hs
  exact (hC i₀ hi₀).of_isClosed_subset (isClosed_biInter fun i hi ↦ (hC i hi).isClosed)
    (Set.biInter_subset_of_mem hi₀)

end TauCeti

/-- The off-diagonal of an open set in a Hausdorff space is open. -/
theorem IsOpen.offDiag {X : Type*} [TopologicalSpace X] [T2Space X] {U : Set X}
    (hU : IsOpen U) : IsOpen U.offDiag := by
  rw [Set.offDiag_eq_sep_prod]
  exact (hU.prod hU).inter (isOpen_ne_fun continuous_fst continuous_snd)

/-- A map into an R₁ space that is continuous on the closure of `s` sends a set `s` with compact
closure to a set with compact closure. -/
theorem IsCompact.closure_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [R1Space Y] {s : Set X} (hs : IsCompact (closure s)) {f : X → Y}
    (hf : ContinuousOn f (closure s)) : IsCompact (closure (f '' s)) :=
  (hs.image_of_continuousOn hf).closure_of_subset (Set.image_mono subset_closure)

/-- The image under a continuous map of a family with relatively compact range has relatively
compact range. -/
theorem IsCompact.closure_range_comp {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [R1Space Y] {f : ι → X} (hf : IsCompact (closure (Set.range f))) {g : X → Y}
    (hg : Continuous g) : IsCompact (closure (Set.range (g ∘ f))) := by
  rw [Set.range_comp]
  exact hf.closure_image hg.continuousOn

/-- The range of a continuous map from a compact space into a Hausdorff space is the closure of the
values of the map along a family with dense range. -/
theorem DenseRange.closure_range_comp {ι X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {u : ι → X} (hu : DenseRange u) {f : X → Y}
    (hf : Continuous f) : closure (Set.range (f ∘ u)) = Set.range f := by
  rw [Set.range_comp, ← image_closure_of_isCompact isClosed_closure.isCompact hf.continuousOn,
    hu.closure_range, Set.image_univ]

/-- For a compact set `K` of a Hausdorff space and points `x ≠ a`, some compact set misses `a` and
contains all points of `K` close to `x`. -/
theorem IsCompact.exists_isCompact_notMem_eventually {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) {x a : X} (hx : x ≠ a) :
    ∃ K' : Set X, IsCompact K' ∧ a ∉ K' ∧ ∀ᶠ y in 𝓝 x, y ∈ K → y ∈ K' := by
  obtain ⟨U, V, hU, hV, hxU, haV, hUV⟩ := t2_separation hx
  exact ⟨K \ V, hK.diff hV, fun h ↦ h.2 haV,
    (hU.eventually_mem hxU).mono fun y hy hyK ↦ ⟨hyK, hUV.notMem_of_mem_left hy⟩⟩

/-- Two maps into a Hausdorff space continuous at a non-isolated point `x` that agree on a punctured
neighbourhood of `x` agree at `x`. -/
theorem ContinuousAt.eq_of_eventuallyEq_nhdsNE {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f g : X → Y} {x : X} [(𝓝[≠] x).NeBot]
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : f =ᶠ[𝓝[≠] x] g) : f x = g x :=
  ((hf.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hg).1 h).self_of_nhds

/-- A space covered by a locally finite family of closed subsets, each of them Hausdorff as a
subspace, is Hausdorff. -/
theorem LocallyFinite.t2Space_of_iUnion_eq_univ {X ι : Type*} [TopologicalSpace X]
    {s : ι → Set X} [∀ i, T2Space (s i)] (hs : LocallyFinite s) (hc : ∀ i, IsClosed (s i))
    (h : ⋃ i, s i = Set.univ) : T2Space X := by
  have hs' (i : ι) : Prod.map (↑) (↑) '' Set.diagonal (s i) = Function.diag '' s i := by
    rw [← Set.range_diag, ← Set.range_comp, Function.map_comp_diag, ← Function.diag_comp,
      Set.range_comp, Subtype.range_coe]
  have hd : Set.diagonal X = ⋃ i, Prod.map (↑) (↑) '' Set.diagonal (s i) := by
    simp_rw [hs', ← Set.image_iUnion, h, Set.image_univ, Set.range_diag]
  rw [t2_iff_isClosed_diagonal, hd]
  refine ((hs.preimage_continuous continuous_fst).subset fun i ↦ ?_).isClosed_iUnion fun i ↦ ?_
  · rintro _ ⟨x, -, rfl⟩
    exact x.fst.property
  · have := (hc i).isClosedEmbedding_subtypeVal
    exact (this.prodMap this).isClosedMap _ isClosed_diagonal

/-- A space that is the union of two closed subsets, each of them Hausdorff as a subspace, is
Hausdorff. -/
theorem IsClosed.t2Space_of_union_eq_univ {X : Type*} [TopologicalSpace X] {s t : Set X}
    [T2Space s] [T2Space t] (hs : IsClosed s) (ht : IsClosed t) (h : s ∪ t = Set.univ) :
    T2Space X :=
  have : ∀ b : Bool, T2Space (cond b s t : Set X) := Bool.rec ‹_› ‹_›
  (locallyFinite_of_finite _).t2Space_of_iUnion_eq_univ (Bool.rec ht hs)
    (Set.union_eq_iUnion.symm.trans h)
