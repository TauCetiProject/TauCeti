/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
public import TauCeti.Topology.VectorBundle.Thom.Tube.Basic
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Disjoint

/-!
# Classes supported on the core of a tube and on a closed disc bundle about it

Let `E → B` be a real vector bundle, `Φ : E → X` a tube around `f : B → X` (an open embedding of
the total space restricting to `f` on the zero section, with closed core `f(B)`), and `ρ` a fibre
gauge on `E` (`TauCeti.IsFiberGauge`), with disc bundle `D_ρ(E) = {ρ ≤ 1}`
(`TauCeti.gaugeDiscBundle`). Unlike a framed tube (`TauCeti.IsFramedTube`), `E` need not be
trivial, so there is no closed ball of a model fibre to thicken the core by; the disc bundle of a
fibre gauge, such as the fibre norm of a continuous Riemannian metric, plays its part. The image
`Φ(D_ρ(E))` is a closed disc bundle about the core. Restricting relative singular cohomology from
the complement of the core to the complement of the closed disc bundle,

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

/-- **Classes supported on the core of a tube are those supported on a closed disc bundle about
it.** Let `Φ` be a tube around `f` with closed core on a real vector bundle `E`, and `ρ` a fibre
gauge on `E`. If the image `Φ(D_ρ(E))` of the disc bundle is closed, the restriction
`Hⁿ(X, X ∖ f(B)) ⟶ Hⁿ(X, X ∖ Φ(D_ρ(E)))` is an isomorphism. -/
theorem isIso_singularCohomologyComplRestrict_image_gaugeDiscBundle (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (hρ : IsFiberGauge ρ)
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
  have hb := isIso_singularCohomologyMap_tubePairMap R k M F E hΦ hΦf hf n
  rw [tubePairMap_eq_ofSubsetMap] at hb
  have hc := isIso_singularCohomologyMap_ofSubsetMap_compl_gaugeDiscBundle hρ R k M n
  -- Both composites of the square are the tube as a map `(E, E ∖ D_ρ(E)) ⟶ (X, X ∖ f(B))`.
  have hsq := congrArg (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) · n)
    ((TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g := 𝟙 (TopCat.of (TotalSpace F E)))
        hρ.compl_gaugeDiscBundle_subset_zeroSectionCompl hmapsZ
        (hmapsZ.mono_left hρ.compl_gaugeDiscBundle_subset_zeroSectionCompl)
        (Category.id_comp g)).trans
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g := g) (g' := 𝟙 (TopCat.of X)) hmapsD
        (TopCat.mapsTo_id_compl (range_subset_image_gaugeDiscBundle hΦf hρ))
        (hmapsZ.mono_left hρ.compl_gaugeDiscBundle_subset_zeroSectionCompl)
        (Category.comp_id g)).symm)
  simp only [TopPair.singularCohomologyMap_comp] at hsq
  have : IsIso (TopCat.singularCohomologyComplRestrict R k M (X := TopCat.of X)
      (range_subset_image_gaugeDiscBundle hΦf hρ) n ≫ TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap g hmapsD) n) := by
    rw [TopCat.singularCohomologyComplRestrict, ← hsq]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (TopPair.singularCohomologyMap (TopPair.ofSubsetMap g hmapsD) n)

/-- **Classes supported on closed disc bundles about the cores of tubes come from the cores.** Let
`Φ i` be finitely many tubes around closed cores `f i (B i)` on real vector bundles `E i`, and
`ρ i` fibre gauges on the `E i`, whose closed disc bundles `Φ i (D_(ρ i)(E i))` are closed and
pairwise disjoint. Every class of `Hⁿ(X, X ∖ ⋃ i, Φ i (D_(ρ i)(E i)))` is the restriction of a
class of `Hⁿ(X, X ∖ ⋃ i, f i (B i))`. -/
theorem exists_singularCohomologyComplRestrict_iUnion_image_gaugeDiscBundle_eq {ι : Type*}
    [Finite ι] {B : ι → Type w} [∀ i, TopologicalSpace (B i)] {E : ∀ i, B i → Type w}
    [∀ i b, AddCommGroup (E i b)] [∀ i b, Module ℝ (E i b)] [∀ i b, TopologicalSpace (E i b)]
    [∀ i, TopologicalSpace (TotalSpace F (E i))] [∀ i, FiberBundle F (E i)]
    [∀ i, VectorBundle ℝ F (E i)] {f : ∀ i, C(B i, X)} {Φ : ∀ i, C(TotalSpace F (E i), X)}
    {ρ : ∀ i, TotalSpace F (E i) → ℝ} (hΦ : ∀ i, IsOpenEmbedding (Φ i))
    (hΦf : ∀ i b, Φ i (zeroSection F (E i) b) = f i b) (hf : ∀ i, IsClosed (range (f i)))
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
      (hf i) (hρ i) (hD i) n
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
