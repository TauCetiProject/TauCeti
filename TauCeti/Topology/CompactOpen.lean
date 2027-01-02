/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CompactOpen

/-!
# The compact-open topology: discreteness, and pairing maps into a product

A continuous map `f` from a compact space to a discrete space has finite image, and each of its
fibres is closed, hence compact. Prescribing the value of a map on each of those finitely many
fibres is therefore a finite intersection of compact-open subbasic sets, so it is an open
condition, and it pins the map down to `f` itself. Consequently `C(X, Y)` is discrete.

Compactness of `X` is used and not merely convenient: for `X = ℕ` discrete and `Y = Bool` the
compact subsets of `X` are the finite ones, so the compact-open topology on `C(ℕ, Bool)` is the
product topology, which is not discrete.

The file also records when pairing two maps into a product, `(f, g) ↦ (x ↦ (f x, g x))`, is
continuous for the compact-open topologies. Mathlib's `ContinuousMap.continuous_prodMk_const` is
the case where the first map is constant. The case where the second map is constant follows by
swapping the factors. The general case, for every R₁ source and in particular for every regular
or Hausdorff one, is Mathlib's `ContinuousMap.continuous_prodMk'`. Topological groups are regular,
so these are the continuity statements behind the pointwise operations on the iterated function
spaces `C(G, C(G, …))` of the coinduced resolution of a topological representation.

Finally, the constant maps embed `Y` in `C(X, Y)` whenever `X` is nonempty
(`ContinuousMap.isEmbedding_const`): evaluation at any point is a continuous left inverse.
Postcomposition with a closed embedding `g` is a closed embedding
(`ContinuousMap.isClosedEmbedding_postcomp`): its range consists of the maps with values in the
closed range of `g`, a condition closed under pointwise limits. Dually, when `X` is compact,
postcomposition with an open embedding is an open embedding
(`ContinuousMap.isOpenEmbedding_postcomp`): having values in an open set is an open condition.
Postcomposition with `f`, as a bundled continuous map, is `ContinuousMap.compLeftContinuousMap`,
the counterpart of Mathlib's `ContinuousMap.compRightContinuousMap` for precomposition.

Convergence in the compact-open topology is tested pointwise on neighbourhoods: if every
neighbourhood of each value `g y` eventually contains the values of the maps `f a` on a
neighbourhood of `y` (continuous convergence), then `f a` converges to `g`
(`ContinuousMap.tendsto_nhds_of_forall_exists_mem_nhds_eventually_mapsTo`), by compactness. In
particular it suffices that `f a y'` tends to `g y` as `a` runs along the filter and `y' → y`
jointly (`ContinuousMap.tendsto_nhds_of_forall_tendsto_prod`). On a locally compact source the
converse of the first statement holds as well
(`ContinuousMap.tendsto_nhds_iff_forall_exists_mem_nhds_eventually_mapsTo`), through a compact
neighbourhood of `y` on which `g` takes values in the interior of the given neighbourhood.

On a Hausdorff space, a self-map without fixed points on a compact set `K` has none on `K` after
any small enough perturbation in the compact-open topology
(`ContinuousMap.eventually_forall_apply_ne`): evaluation on `C(X, X) × K` is continuous and the
diagonal is closed, so the tube lemma applies. Similarly, if a map sends two compact sets to
disjoint images, so does every map close enough to it
(`ContinuousMap.eventually_forall_apply_ne_apply`), as the images have disjoint neighbourhoods.

For an open subset `W` of `X × Y` and a compact subset `K` of a locally compact space `X`, the maps
whose graph over `K` lies in `W` form an open set
(`ContinuousMap.isOpen_setOfPred_forall_prodMk_mem`). For compact `X` and `K = univ` these sets are
the neighbourhoods of maps on which charts of mapping spaces are defined.

Composition `(f, g) ↦ g ∘ f` is jointly continuous when the middle space is locally compact, which
is Mathlib's `ContinuousMap.continuous_comp'`. When `f` only runs through a continuous family
`F : A × X → Y` over a locally compact parameter space `A`, for instance a homotopy, no hypothesis
on `X`, `Y` or `Z` is needed (`ContinuousMap.continuous_comp_curry`).

Exchanging the two variables of a continuous map `X → C(Y, Z)` gives a map `Y → C(X, Z)`, which is
continuous when `Y` is locally compact (`ContinuousMap.flip`).

On maps with values in a compact set `Q`, the compact-open topology is induced by postcomposition
with any continuous map into a Hausdorff space that is injective on `Q`
(`ContinuousMap.isInducing_postcomp_of_injOn`).
-/

public section

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The compact-open topology on the continuous maps from a compact space to a discrete space is
discrete. -/
instance discreteTopology [CompactSpace X] [DiscreteTopology Y] :
    DiscreteTopology C(X, Y) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro f
  have hfin : (Set.range f).Finite := (isCompact_range f.continuous).finite_of_discrete
  have hset : ({f} : Set C(X, Y)) =
      ⋂ y ∈ Set.range f, {g : C(X, Y) | Set.MapsTo g (f ⁻¹' {y}) {y}} := by
    ext g
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨?_, fun h ↦ ext fun x ↦ h (f x) ⟨x, rfl⟩ rfl⟩
    rintro rfl _ _ _ hx
    exact hx
  rw [hset]
  exact hfin.isOpen_biInter fun y _ ↦ isOpen_setOfPred_mapsTo
    (isClosed_singleton.preimage f.continuous).isCompact (isOpen_discrete _)

/-- Pairing a map with a constant in the right component of a product is continuous, the mirror
image of Mathlib's `ContinuousMap.continuous_prodMk_const`, whose constant is the left component. -/
theorem continuous_prodMk_const_right {Z : Type*} [TopologicalSpace Z] :
    Continuous fun p : C(X, Y) × Z ↦ p.1.prodMk (const X p.2) := by
  have : (fun p : C(X, Y) × Z ↦ p.1.prodMk (const X p.2)) =
      fun p ↦ ContinuousMap.prodSwap.comp ((const X p.2).prodMk p.1) := by
    ext p x <;> rfl
  rw [this]
  exact (continuous_postcomp _).comp (continuous_prodMk_const.comp continuous_swap)

/-- Constant maps embed the target in the compact-open mapping space whenever the source is
nonempty. Evaluation at any point is a continuous left inverse. -/
theorem isEmbedding_const [Nonempty X] : Topology.IsEmbedding (const X : Y → C(X, Y)) :=
  Function.LeftInverse.isEmbedding (f := fun f : C(X, Y) ↦ f (Classical.arbitrary X))
    (fun _ ↦ rfl) (continuous_eval_const _) continuous_const'

variable {Z : Type*} [TopologicalSpace Z]

variable (X) in
/-- Postcomposition with a continuous map, as a continuous map between spaces of continuous maps. -/
def compLeftContinuousMap (g : C(Y, Z)) : C(C(X, Y), C(X, Z)) where
  toFun f := g.comp f
  continuous_toFun := g.continuous_postcomp

@[simp]
theorem compLeftContinuousMap_apply (g : C(Y, Z)) (f : C(X, Y)) :
    g.compLeftContinuousMap X f = g.comp f :=
  (rfl)

/-- Postcomposition with the identity is the identity. -/
@[simp]
theorem compLeftContinuousMap_id : (ContinuousMap.id Y).compLeftContinuousMap X = .id C(X, Y) :=
  ext fun f ↦ id_comp f

/-- Postcomposition with a composite is the composite of the postcompositions. -/
theorem compLeftContinuousMap_comp {W : Type*} [TopologicalSpace W] (h : C(Z, W)) (g : C(Y, Z)) :
    (h.comp g).compLeftContinuousMap X =
      (h.compLeftContinuousMap X).comp (g.compLeftContinuousMap X) :=
  ext fun f ↦ comp_assoc h g f

/-- The maps obtained by postcomposition with a topology inducing map `g` are exactly the maps
with values in the range of `g`. -/
theorem range_postcomp (g : C(Y, Z)) (hg : Topology.IsInducing g) :
    Set.range (g.comp : C(X, Y) → C(X, Z)) = {f | ∀ x, f x ∈ Set.range g} := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun f x ↦ ⟨f x, rfl⟩) fun f hf ↦ ?_
  choose k hk using hf
  refine ⟨⟨k, hg.continuous_iff.2 ?_⟩, ext hk⟩
  simpa [Function.comp_def, hk] using f.continuous

/-- If `g : C(Y, Z)` is a closed embedding, then the composition
`ContinuousMap.comp g : C(X, Y) → C(X, Z)` is a closed embedding too. -/
theorem isClosedEmbedding_postcomp (g : C(Y, Z)) (hg : Topology.IsClosedEmbedding g) :
    Topology.IsClosedEmbedding (g.comp : C(X, Y) → C(X, Z)) := by
  refine ⟨isEmbedding_postcomp g hg.isEmbedding, ?_⟩
  simp only [range_postcomp g hg.isInducing, Set.ofPred_forall]
  exact isClosed_iInter fun x ↦ hg.isClosed_range.preimage (continuous_eval_const x)

/-- If `X` is compact and `g : C(Y, Z)` is an open embedding, then the composition
`ContinuousMap.comp g : C(X, Y) → C(X, Z)` is an open embedding too. -/
theorem isOpenEmbedding_postcomp [CompactSpace X] (g : C(Y, Z))
    (hg : Topology.IsOpenEmbedding g) :
    Topology.IsOpenEmbedding (g.comp : C(X, Y) → C(X, Z)) := by
  refine ⟨isEmbedding_postcomp g hg.isEmbedding, ?_⟩
  rw [range_postcomp g hg.isInducing]
  simpa only [Set.range_subset_iff] using isOpen_setOfPred_range_subset (X := X) hg.isOpen_range

/-- **Precomposition with a continuous family of maps is jointly continuous.** For a continuous
family `F : A × X → Y` of maps `X → Y` over a locally compact space `A`, for instance a homotopy,
the map `(a, g) ↦ g ∘ F (a, ·)` is continuous on `A × C(Y, Z)`, for all spaces `X`, `Y` and `Z`. -/
theorem continuous_comp_curry {A : Type*} [TopologicalSpace A] [LocallyCompactSpace A]
    (F : C(A × X, Y)) : Continuous fun p : A × C(Y, Z) ↦ p.2.comp (F.curry p.1) := by
  refine continuous_iff_continuousAt.2 fun ⟨a, g⟩ ↦
    tendsto_nhds_compactOpen.2 fun K hK U hU hKU ↦ ?_
  obtain ⟨V, W, hV, -, haV, hKW, hVW⟩ := generalized_tube_lemma (isCompact_singleton (x := a)) hK
    (hU.preimage (g.comp F).continuous) (by rintro ⟨_, x⟩ ⟨rfl, hx⟩; exact hKU hx)
  obtain ⟨L, hL, hLV, hLc⟩ := local_compact_nhds (hV.mem_nhds (haV rfl))
  -- `F` maps the compact set `L ×ˢ K` into `g ⁻¹' U`, and this is an open condition on `g`.
  have hg : Set.MapsTo g (F '' L ×ˢ K) U :=
    Set.mapsTo_image_iff.2 fun _ hy ↦ hVW ⟨hLV hy.1, hKW hy.2⟩
  filter_upwards [prod_mem_nhds hL (eventually_mapsTo ((hLc.prod hK).image F.continuous) hU hg)]
    with q hq x hx
  exact hq.2 ⟨(q.1, x), ⟨hq.1, hx⟩, rfl⟩

/-- **The exchange of the two variables** of a continuous map `f : C(X, C(Y, Z))`: the map
`Y → C(X, Z)` sending `y` to `x ↦ f x y`. It is continuous for the compact-open topology when `Y` is
locally compact. -/
@[expose]
def flip [LocallyCompactSpace Y] (f : C(X, C(Y, Z))) : C(Y, C(X, Z)) :=
  (f.uncurry.comp prodSwap).curry

@[simp]
lemma flip_apply_apply [LocallyCompactSpace Y] (f : C(X, C(Y, Z))) (y : Y) (x : X) :
    f.flip y x = f x y :=
  (rfl)

/-! ### Convergence in the compact-open topology -/

open Filter Topology

/-- **Continuous convergence implies compact-open convergence.** If every neighbourhood `U` of
each value `g y` contains the values of the maps `f a` on some neighbourhood of `y`, eventually
along `l`, then `f a` converges to `g` in the compact-open topology. -/
theorem tendsto_nhds_of_forall_exists_mem_nhds_eventually_mapsTo {α : Type*} {l : Filter α}
    {f : α → C(Y, Z)} {g : C(Y, Z)}
    (h : ∀ y, ∀ U ∈ 𝓝 (g y), ∃ V ∈ 𝓝 y, ∀ᶠ a in l, Set.MapsTo (f a) V U) :
    Tendsto f l (𝓝 g) := by
  refine tendsto_nhds_compactOpen.2 fun K hK U hU hgKU ↦ ?_
  choose! V hV hfV using fun y (hy : y ∈ K) ↦ h y U (hU.mem_nhds (hgKU hy))
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover V hV
  filter_upwards [(eventually_all_finset t).2 fun y hy ↦ hfV y (htK y hy)] with a ha y hy
  obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 (hKt hy)
  exact ha z hz hyz

/-- **Joint convergence implies compact-open convergence.** If for every `y` the values `f a y'`
tend to `g y` as `a` runs along `l` and `y' → y`, then `f a` converges to `g` in the compact-open
topology. -/
theorem tendsto_nhds_of_forall_tendsto_prod {α : Type*} {l : Filter α} {f : α → C(Y, Z)}
    {g : C(Y, Z)} (h : ∀ y, Tendsto (fun p : α × Y ↦ f p.1 p.2) (l ×ˢ 𝓝 y) (𝓝 (g y))) :
    Tendsto f l (𝓝 g) := by
  refine tendsto_nhds_of_forall_exists_mem_nhds_eventually_mapsTo fun y U hU ↦ ?_
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 ((h y).eventually hU)
  exact ⟨{y | q y}, hq, hp.mono fun a ha y hy ↦ hpq ha hy⟩

/-- **On a locally compact space, compact-open convergence is continuous convergence**: `f a`
converges to `g` exactly when every neighbourhood `U` of each value `g y` contains the values of
the maps `f a` on some neighbourhood of `y`, eventually along `l`. -/
theorem tendsto_nhds_iff_forall_exists_mem_nhds_eventually_mapsTo [LocallyCompactSpace Y]
    {α : Type*} {l : Filter α} {f : α → C(Y, Z)} {g : C(Y, Z)} :
    Tendsto f l (𝓝 g) ↔
      ∀ y, ∀ U ∈ 𝓝 (g y), ∃ V ∈ 𝓝 y, ∀ᶠ a in l, Set.MapsTo (f a) V U := by
  refine ⟨fun hf y U hU ↦ ?_, tendsto_nhds_of_forall_exists_mem_nhds_eventually_mapsTo⟩
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds
    (g.continuous.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hU))
  exact ⟨K, hK, (tendsto_nhds_compactOpen.1 hf K hKc _ isOpen_interior hKU).mono
    fun _ ha ↦ ha.mono_right interior_subset⟩

/-- **Having no fixed point on a compact set is an open condition.** If a continuous self-map `F₀`
of a Hausdorff space has no fixed point on a compact set `K`, then neither has any self-map close
enough to `F₀` in the compact-open topology. -/
theorem eventually_forall_apply_ne [T2Space X] {F₀ : C(X, X)} {K : Set X} (hK : IsCompact K)
    (h : ∀ x ∈ K, F₀ x ≠ x) : ∀ᶠ F in 𝓝 F₀, ∀ x ∈ K, F x ≠ x := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  -- Evaluation at the points of `K` is continuous on `C(X, X) × K`, through the restriction to the
  -- compact Hausdorff space `K`, so the points `(F, y)` with `F y ≠ y` form an open set.
  have hev : Continuous fun p : C(X, X) × K ↦ (p.1 p.2, (p.2 : X)) :=
    (continuous_eval.comp ((continuous_restrict K).prodMap continuous_id)).prodMk
      (continuous_subtypeVal.comp continuous_snd)
  have hopen : IsOpen {p : C(X, X) × K | p.1 p.2 ≠ p.2} :=
    (isClosed_diagonal.preimage hev).isOpen_compl
  exact (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := F₀)
    (P := fun F (y : K) ↦ F y ≠ y) fun y _ ↦ hopen.mem_nhds (h y y.property)).mono
      fun F hF x hx ↦ hF ⟨x, hx⟩ (Set.mem_univ _)

/-- **Disjointness of images of compact sets is an open condition.** If the images of two compact
sets `A` and `L` under a continuous map `f` to a Hausdorff space are disjoint, then so are their
images under every map close enough to `f` in the compact-open topology. -/
theorem eventually_forall_apply_ne_apply [T2Space Y] {f : C(X, Y)} {A L : Set X}
    (hA : IsCompact A) (hL : IsCompact L) (h : ∀ x ∈ A, ∀ y ∈ L, f y ≠ f x) :
    ∀ᶠ g in 𝓝 f, ∀ x ∈ A, ∀ y ∈ L, g y ≠ g x := by
  obtain ⟨U, V, hU, hV, hAU, hLV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (hA.image f.continuous) (hL.image f.continuous) (Set.disjoint_left.2 (by
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      exact h x hx y hy hyx))
  filter_upwards [eventually_mapsTo hA hU (Set.mapsTo_iff_image_subset.2 hAU),
    eventually_mapsTo hL hV (Set.mapsTo_iff_image_subset.2 hLV)] with g h₁ h₂ x hx y hy hxy
  exact Set.disjoint_left.1 hUV (h₁ hx) (hxy ▸ h₂ hy)

/-- If `X` is locally compact, or more generally if `(X, Y)` is a locally compact pair, the
continuous maps whose graph over a compact set `K` lies in an open subset `W` of `X × Y` form an
open set for the compact-open topology. -/
theorem isOpen_setOfPred_forall_prodMk_mem [LocallyCompactPair X Y] {K : Set X} (hK : IsCompact K)
    {W : Set (X × Y)} (hW : IsOpen W) : IsOpen {f : C(X, Y) | ∀ x ∈ K, (x, f x) ∈ W} :=
  isOpen_iff_eventually.2 fun f hf ↦ hK.eventually_forall_of_forall_eventually fun x hx ↦
    ((by fun_prop : Continuous fun q : C(X, Y) × X ↦ (q.2, q.1 q.2)).tendsto (f, x)).eventually
      (hW.mem_nhds (hf x hx))

/-- On maps with values in a compact set `Q`, the compact-open topology can be tested after a
continuous map `e` into a Hausdorff space that is injective on `Q`. -/
theorem isInducing_postcomp_of_injOn {M F : Type*} [TopologicalSpace M] [TopologicalSpace F]
    [T2Space F] {Q : Set M} (hQ : IsCompact Q) {e : C(M, F)} (he_inj : Set.InjOn e Q)
    {S : Set C(X, M)} (hS : ∀ u ∈ S, ∀ x, u x ∈ Q) :
    Topology.IsInducing fun u : S ↦ e.comp u.val := by
  have := isCompact_iff_compactSpace.1 hQ
  let i : C(Q, M) := ⟨Subtype.val, continuous_subtypeVal⟩
  let c (u : S) : C(X, Q) := ⟨fun x ↦ ⟨u.val x, hS u u.property x⟩, by fun_prop⟩
  -- Both the inclusion of `Q` and the restriction of `e` to `Q` are embeddings.
  have hc : Topology.IsInducing c := by
    have h := isInducing_postcomp (X := X) i Topology.IsInducing.subtypeVal
    exact .of_comp (h.continuous_iff.2 continuous_subtypeVal) h.continuous
      Topology.IsInducing.subtypeVal
  have he : Topology.IsInducing (e.comp i) :=
    ((e.comp i).continuous.isClosedEmbedding (Set.injOn_iff_injective.1 he_inj)).isInducing
  exact (isInducing_postcomp (X := X) (e.comp i) he).comp hc

end ContinuousMap
