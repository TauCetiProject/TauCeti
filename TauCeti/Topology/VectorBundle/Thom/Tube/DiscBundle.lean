/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
public import TauCeti.Topology.VectorBundle.Thom.Tube.Basic
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Disjoint
import TauCeti.Topology.VectorBundle.DiscSphere
import TauCeti.Topology.VectorBundle.Radius
import TauCeti.Topology.VectorBundle.Riemannian.Existence

/-!
# Classes supported on the core of a tube and on a closed disc bundle about it

Let `E → B` be a real vector bundle, `Φ : E → X` a tube around `f : B → X` (an open embedding of
the total space restricting to `f` on the zero section), and `ρ` a fibre gauge on `E`
(`TauCeti.IsFiberGauge`), with disc bundle `D_ρ(E) = {ρ ≤ 1}` (`TauCeti.gaugeDiscBundle`). Unlike
a framed tube (`TauCeti.IsFramedTube`), `E` need not be trivial, so there is no closed ball of a
model fibre to thicken the core by; the disc bundle of a fibre gauge, such as the fibre norm of a
continuous Riemannian metric, plays its part. The image `Φ(D_ρ(E))` is a closed disc bundle about
the core; when it is closed, so is the core
(`TauCeti.isClosed_range_of_isClosed_image_gaugeDiscBundle`). Restricting relative singular
cohomology from the complement of the core to the complement of the closed disc bundle,

`Hⁿ(X, X ∖ f(B)) ⟶ Hⁿ(X, X ∖ Φ(D_ρ(E)))`,

is an isomorphism in every degree, provided `Φ(D_ρ(E))` is closed
(`TauCeti.isIso_singularCohomologyComplRestrict_image_gaugeDiscBundle`). By excision along the open
tube both groups are those of pairs in `E`, where removing `D_ρ(E)` instead of the zero section
does not change relative cohomology
(`TauCeti.isIso_singularCohomologyMap_ofSubsetMap_compl_gaugeDiscBundle`).

For finitely many tubes whose closed disc bundles are closed and pairwise disjoint, every class
supported on the union of the closed disc bundles comes from a class supported on the union of the
cores (`TauCeti.exists_singularCohomologyComplRestrict_iUnion_image_gaugeDiscBundle_eq`): split it
into classes supported on the separate closed disc bundles
(`TopCat.exists_eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint`) and lift each of them
to its core.

Over compact Hausdorff bases such disc bundles exist inside every neighbourhood of disjoint cores,
even when the images of the tubes overlap: small multiples of the disc bundle of a continuous
Riemannian metric (`TauCeti.exists_isFiberGauge_isClosed_image_gaugeDiscBundle_pairwise_disjoint`).

So a class defined only off a neighbourhood of the cores, such as the relative Euler class of a
section of a line bundle that vanishes nowhere off the closed disc bundles, but possibly at points
of them off the cores, comes from a class supported on the cores themselves, where it is determined
by its charges on normal discs. This is the form of the framed statement
`TauCeti.IsFramedTube.isIso_singularCohomologyComplRestrict` for tubes on nontrivial bundles, such
as the tubular neighbourhoods of embedded surfaces of nonzero self-intersection.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (cohomology with supports near a closed subspace) and Section 4.D (Thom classes of
  tubular neighbourhoods).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6, where the line of a limit of solutions is
  compared with the divisor of the limiting curve through sections vanishing near the curve.
-/

public section

noncomputable section

open Bundle CategoryTheory Function Limits Set Topology

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {X : Type w} [TopologicalSpace X] {f : C(B, X)} {Φ : C(TotalSpace F E, X)}
  {ρ : TotalSpace F E → ℝ}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] in
/-- The core of a tube lies in the image of the disc bundle of a fibre gauge. -/
theorem range_subset_image_gaugeDiscBundle (hΦf : ∀ b, Φ (zeroSection F E b) = f b)
    (hρ : IsFiberGauge ρ) : range f ⊆ Φ '' gaugeDiscBundle ρ := by
  rintro _ ⟨b, rfl⟩
  exact ⟨_, hρ.zeroSection_mem_gaugeDiscBundle b, hΦf b⟩

/-- The core of a tube is closed once the image `Φ(D_ρ(E))` of the disc bundle of a fibre gauge
is: the zero section is closed in the total space, so the core is the trace on `Φ(D_ρ(E))` of a
closed set. -/
theorem isClosed_range_of_isClosed_image_gaugeDiscBundle (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hρ : IsFiberGauge ρ)
    (hD : IsClosed (Φ '' gaugeDiscBundle ρ)) : IsClosed (range f) := by
  obtain ⟨T, hT, hTΦ⟩ := hΦ.isInducing.isClosed_iff.1
    (isOpen_compl_iff.1 (zeroSectionCompl_eq_compl_range F E ▸ isOpen_zeroSectionCompl ℝ F E))
  suffices range f = Φ '' gaugeDiscBundle ρ ∩ T from this ▸ hD.inter hT
  refine Subset.antisymm (fun _ hy ↦ ⟨range_subset_image_gaugeDiscBundle hΦf hρ hy, ?_⟩) ?_
  · obtain ⟨b, rfl⟩ := hy
    have hb : zeroSection F E b ∈ Φ ⁻¹' T := hTΦ ▸ mem_range_self b
    rwa [mem_preimage, hΦf] at hb
  · rintro _ ⟨⟨v, -, rfl⟩, hv⟩
    obtain ⟨b, rfl⟩ := (hTΦ ▸ hv : v ∈ range (zeroSection F E))
    exact ⟨b, (hΦf b).symm⟩

/-- **Classes supported on the core of a tube are those supported on a closed disc bundle about
it.** Let `Φ` be a tube around `f` on a real vector bundle `E`, and `ρ` a fibre gauge on `E`. If
the image `Φ(D_ρ(E))` of the disc bundle is closed, the restriction
`Hⁿ(X, X ∖ f(B)) ⟶ Hⁿ(X, X ∖ Φ(D_ρ(E)))` is an isomorphism. -/
theorem isIso_singularCohomologyComplRestrict_image_gaugeDiscBundle (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hρ : IsFiberGauge ρ)
    (hD : IsClosed (Φ '' gaugeDiscBundle ρ)) (n : ℕ) :
    IsIso (TopCat.singularCohomologyComplRestrict R k M (X := TopCat.of X)
      (range_subset_image_gaugeDiscBundle hΦf hρ) n) := by
  -- Excision along the tube identifies both pairs with pairs in `E`, where the comparison is the
  -- removal of the disc bundle instead of the zero section; the restriction is then the remaining
  -- side of a commutative square of isomorphisms.
  set g : TopCat.of (TotalSpace F E) ⟶ TopCat.of X := TopCat.ofHom Φ
  have hmapsD : MapsTo g (gaugeDiscBundle ρ)ᶜ (Φ '' gaugeDiscBundle ρ)ᶜ :=
    fun v hv ⟨w, hw, hwv⟩ ↦ hv (hΦ.injective hwv ▸ hw)
  have hmapsZ := mapsTo_zeroSectionCompl_compl_range hΦ.injective hΦf
  have ha := TopPair.isIso_singularCohomologyMap_ofSubsetMap_of_isOpenEmbedding (R := R) (k := k)
    (M := M) (f := g) hΦ hmapsD (fun v hv hvD ↦ hv ⟨v, hvD, rfl⟩) hD.isOpen_compl
    (by rw [compl_compl]; exact image_subset_range _ _) n
  have hb := isIso_singularCohomologyMap_tubePairMap R k M F E hΦ hΦf
    (isClosed_range_of_isClosed_image_gaugeDiscBundle hΦ hΦf hρ hD) n
  rw [tubePairMap_eq_ofSubsetMap] at hb
  have hc := isIso_singularCohomologyMap_ofSubsetMap_compl_gaugeDiscBundle hρ R k M n
  exact TopCat.isIso_singularCohomologyComplRestrict_of_isIso_ofSubsetMap R k M g
    hρ.compl_gaugeDiscBundle_subset_zeroSectionCompl (range_subset_image_gaugeDiscBundle hΦf hρ)
    hmapsD hmapsZ n ha hb hc

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] in
/-- The image `Φ (D_ρ(E))` of the disc bundle of a fibre gauge under a tube `Φ` is a neighbourhood
of the core. -/
theorem range_subset_interior_image_gaugeDiscBundle (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hρ : IsFiberGauge ρ) :
    range f ⊆ interior (Φ '' gaugeDiscBundle ρ) := by
  have hlt : {v | ρ v < 1} ⊆ gaugeDiscBundle ρ := fun v hv ↦ mem_gaugeDiscBundle.2 (le_of_lt hv)
  refine Subset.trans ?_ (interior_maximal (image_mono hlt)
    (hΦ.isOpenMap _ (isOpen_lt hρ.continuous continuous_const)))
  rintro _ ⟨b, rfl⟩
  exact ⟨_, (hρ.eq_zero_of_snd_eq_zero (zeroSection_snd F E b)).trans_lt one_pos, hΦf b⟩

/-- The union of the images `Φ i (D_(ρ i)(E i))` of the disc bundles of fibre gauges under tubes
`Φ i` is a neighbourhood of the union of the cores. -/
theorem iUnion_range_subset_interior_iUnion_image_gaugeDiscBundle {ι : Type*}
    {B : ι → Type w} [∀ i, TopologicalSpace (B i)] {F : ι → Type*}
    {E : ∀ i, B i → Type w} [∀ i b, AddCommGroup (E i b)] [∀ i b, Module ℝ (E i b)]
    [∀ i, TopologicalSpace (TotalSpace (F i) (E i))] {f : ∀ i, C(B i, X)}
    {Φ : ∀ i, C(TotalSpace (F i) (E i), X)} {ρ : ∀ i, TotalSpace (F i) (E i) → ℝ}
    (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (hΦf : ∀ i b, Φ i (zeroSection (F i) (E i) b) = f i b)
    (hρ : ∀ i, IsFiberGauge (ρ i)) :
    ⋃ i, range (f i) ⊆ interior (⋃ i, Φ i '' gaugeDiscBundle (ρ i)) :=
  iUnion_subset fun i ↦ (range_subset_interior_image_gaugeDiscBundle (hΦ i) (hΦf i) (hρ i)).trans
    (interior_mono (subset_iUnion (fun i ↦ Φ i '' gaugeDiscBundle (ρ i)) i))

/-- **Tubes contain small compact disc bundles.** Let `Φ` be a tube around `f` on a real vector
bundle `E` with finite-dimensional fibres over a compact Hausdorff space, and let `W` be an open
neighbourhood of the core. Then `E` has a fibre gauge whose disc bundle is compact and is mapped by
`Φ` into `W`: the norm of a continuous Riemannian metric, divided by a small radius. -/
theorem exists_isFiberGauge_isCompact_image_gaugeDiscBundle_subset [CompactSpace B] [T2Space B]
    [FiniteDimensional ℝ F] [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) {W : Set X} (hW : IsOpen W) (hfW : range f ⊆ W) :
    ∃ ρ : TotalSpace F E → ℝ, IsFiberGauge ρ ∧ IsCompact (gaugeDiscBundle ρ) ∧
      Φ '' gaugeDiscBundle ρ ⊆ W := by
  obtain ⟨g⟩ := nonempty_continuousRiemannianMetric (B := B) (F := F) (E := E)
  let : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  obtain ⟨r, hr, hrW⟩ := isCompact_univ.exists_pos_forall_norm_le_subset_bundle
    (hW.preimage Φ.continuous) fun b _ ↦ hfW ⟨b, (hΦf b).symm⟩
  have hρ : gaugeDiscBundle (fun v : TotalSpace F E ↦ ‖v.snd‖ / r) = {v | ‖v.snd‖ ≤ r} :=
    gaugeDiscBundle_div fun _ ↦ hr
  refine ⟨fun v ↦ ‖v.snd‖ / r, (isFiberGauge_norm (continuous_norm_bundle F E)).div_comp_proj
    continuous_const fun _ ↦ hr, ?_, ?_⟩
  · rw [hρ]
    exact isCompact_setOf_norm_le_bundle continuous_const
  · rw [hρ]
    rintro _ ⟨v, hv, rfl⟩
    exact hrW v.proj (mem_univ _) v.snd hv

/-- **Disjoint compact cores have disjoint closed disc bundles.** Let `Φ i` be finitely many tubes
around cores `f i (B i)` on real vector bundles `E i` with finite-dimensional fibres over compact
Hausdorff spaces, in a Hausdorff space, and let the cores be pairwise disjoint. The images of the
tubes may overlap. In every open neighbourhood `W` of the union of the cores there are closed,
pairwise disjoint images `Φ i (D_(ρ i)(E i))` of the disc bundles of fibre gauges `ρ i`. -/
theorem exists_isFiberGauge_isClosed_image_gaugeDiscBundle_pairwise_disjoint [T2Space X]
    {ι : Type*} [Finite ι] {B : ι → Type w} [∀ i, TopologicalSpace (B i)]
    [∀ i, CompactSpace (B i)] [∀ i, T2Space (B i)] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, FiniteDimensional ℝ (F i)]
    {E : ∀ i, B i → Type w} [∀ i b, AddCommGroup (E i b)] [∀ i b, Module ℝ (E i b)]
    [∀ i b, TopologicalSpace (E i b)] [∀ i b, IsTopologicalAddGroup (E i b)]
    [∀ i b, ContinuousConstSMul ℝ (E i b)]
    [∀ i, TopologicalSpace (TotalSpace (F i) (E i))] [∀ i, FiberBundle (F i) (E i)]
    [∀ i, VectorBundle ℝ (F i) (E i)] {f : ∀ i, C(B i, X)}
    {Φ : ∀ i, C(TotalSpace (F i) (E i), X)}
    (hΦf : ∀ i b, Φ i (zeroSection (F i) (E i) b) = f i b)
    (hd : Pairwise (Disjoint on fun i ↦ range (f i))) {W : Set X} (hW : IsOpen W)
    (hfW : ⋃ i, range (f i) ⊆ W) :
    ∃ ρ : ∀ i, TotalSpace (F i) (E i) → ℝ, (∀ i, IsFiberGauge (ρ i)) ∧
      (∀ i, IsClosed (Φ i '' gaugeDiscBundle (ρ i))) ∧
      Pairwise (Disjoint on fun i ↦ Φ i '' gaugeDiscBundle (ρ i)) ∧
      ⋃ i, Φ i '' gaugeDiscBundle (ρ i) ⊆ W := by
  -- The compact cores have pairwise disjoint neighbourhoods `V i`.
  obtain ⟨V, hV, hVd⟩ := Pairwise.exists_mem_filter_of_disjoint
    (l := fun i ↦ 𝓝ˢ (range (f i))) fun i j hij ↦
      (SeparatedNhds.of_isCompact_isCompact (isCompact_range (f i).continuous)
        (isCompact_range (f j).continuous) (hd hij)).disjoint_nhdsSet
  choose ρ hρ hρc hρV using fun i ↦
    exists_isFiberGauge_isCompact_image_gaugeDiscBundle_subset (hΦf i)
      (hW.inter isOpen_interior) (subset_inter ((subset_iUnion _ i).trans hfW)
        (subset_interior_iff_mem_nhdsSet.2 (hV i)))
  exact ⟨ρ, hρ, fun i ↦ ((hρc i).image (Φ i).continuous).isClosed,
    fun i j hij ↦ (hVd hij).mono ((hρV i).trans (inter_subset_right.trans interior_subset))
      ((hρV j).trans (inter_subset_right.trans interior_subset)),
    iUnion_subset fun i ↦ (hρV i).trans inter_subset_left⟩

/-- **Classes supported on closed disc bundles about the cores of tubes come from the cores.** Let
`Φ i` be finitely many tubes around cores `f i (B i)` on real vector bundles `E i`, whose
model fibres may differ, and `ρ i` fibre gauges on the `E i`, whose closed disc bundles
`Φ i (D_(ρ i)(E i))` are closed and pairwise disjoint. Every class of
`Hⁿ(X, X ∖ ⋃ i, Φ i (D_(ρ i)(E i)))` is the restriction of a class of
`Hⁿ(X, X ∖ ⋃ i, f i (B i))`. -/
theorem exists_singularCohomologyComplRestrict_iUnion_image_gaugeDiscBundle_eq {ι : Type*}
    [Finite ι] {B : ι → Type w} [∀ i, TopologicalSpace (B i)] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] {E : ∀ i, B i → Type w}
    [∀ i b, AddCommGroup (E i b)] [∀ i b, Module ℝ (E i b)] [∀ i b, TopologicalSpace (E i b)]
    [∀ i, TopologicalSpace (TotalSpace (F i) (E i))] [∀ i, FiberBundle (F i) (E i)]
    [∀ i, VectorBundle ℝ (F i) (E i)] {f : ∀ i, C(B i, X)}
    {Φ : ∀ i, C(TotalSpace (F i) (E i), X)} {ρ : ∀ i, TotalSpace (F i) (E i) → ℝ}
    (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (hΦf : ∀ i b, Φ i (zeroSection (F i) (E i) b) = f i b)
    (hρ : ∀ i, IsFiberGauge (ρ i)) (hD : ∀ i, IsClosed (Φ i '' gaugeDiscBundle (ρ i)))
    (hd : Pairwise (Disjoint on fun i ↦ Φ i '' gaugeDiscBundle (ρ i))) {n : ℕ}
    (c : (TopPair.ofSubset ((⋃ i, Φ i '' gaugeDiscBundle (ρ i))ᶜ :
      Set (TopCat.of X))).singularCohomology R k M n) :
    ∃ a : (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of X))).singularCohomology R k M n,
      TopCat.singularCohomologyComplRestrict R k M
        (iUnion_mono fun i ↦ range_subset_image_gaugeDiscBundle (hΦf i) (hρ i)) n a = c := by
  have := Fintype.ofFinite ι
  -- Split `c` into classes `c' i` supported on the separate closed disc bundles.
  obtain ⟨c', rfl⟩ := TopCat.exists_eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint
    (X := TopCat.of X) hD hd c
  -- Lift each `c' i` to a class `a i` supported on the core of `Φ i`.
  choose a ha using fun i ↦
    have := isIso_singularCohomologyComplRestrict_image_gaugeDiscBundle R k M (hΦ i) (hΦf i)
      (hρ i) (hD i) n
    (ConcreteCategory.bijective_of_isIso
      (TopCat.singularCohomologyComplRestrict R k M (X := TopCat.of X)
        (range_subset_image_gaugeDiscBundle (hΦf i) (hρ i)) n)).2 (c' i)
  -- Both sides restrict `a i` from the core of `Φ i` to the union of the closed disc bundles.
  refine ⟨∑ i, TopCat.singularCohomologyComplRestrict R k M
    (subset_iUnion (fun i ↦ (range (f i) : Set (TopCat.of X))) i) n (a i), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ha i, TopCat.singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict,
    TopCat.singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict]

end TauCeti
