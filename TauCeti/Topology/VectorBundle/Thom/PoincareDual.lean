/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import TauCeti.Topology.VectorBundle.Thom.Homology
public import TauCeti.Topology.VectorBundle.Thom.Tube

/-!
# The tubular extension of a Thom class is Poincaré dual to the core

Let `E → B` be a real vector bundle and `Φ : E → X` a tube around `f : B → X`: an open embedding
restricting to `f` on the zero section, with closed image `f(B)`. For a relative class
`u ∈ Hⁿ(E, E₀; K)` its tubular extension `η = i(u) ∈ Hⁿ(X; K)`
(`TauCeti.tubeExtension`) is the class read on `(X, X ∖ f(B))` through the tube and forgotten to
`X`. This file computes the cap product with `η` and deduces that, for a Thom class `u` and
manifolds `X` and `B`, the class `η` is Poincaré dual to the image of a fundamental class of `B`.

**The cap product with a tubular extension.** For a class `z ∈ Hₘ(X)` let `z_E ∈ Hₘ(E, E₀)` be a
class carried by the tube onto the image of `z` in `Hₘ(X, X ∖ f(B))`; by excision onto the tube
(`TauCeti.isIso_singularHomologyMap_tubePairMap`) it exists and is unique. Then

`z ⌢ η = f_* Φ_u(z_E)`

(`TauCeti.singularCap_tubeExtension`), where `Φ_u(z_E) = π_*(z_E ⌢ u)` is the homology Thom map
(`TauCeti.homologyThomMap`). The proof moves the cap product from `X` to the pair
(`TopPair.singularCap_singularCohomologyπ`), from the pair to the Thom pair through the tube
(`TopPair.singularCap_naturality`), and then uses that the tube pushes forward as its core after
the projection, `Φ_* = f_* π_*` (`TauCeti.singularHomologyFunctor_map_tubeHom`), since the
projection is a homotopy equivalence with homotopy inverse the zero section.

**Poincaré duality.** Let `X` be an `m`-manifold with a fundamental class `[X]`, `B` a connected
Hausdorff `p`-manifold with a fundamental class, and `u` a Thom class of a bundle of rank `n`,
`n + p = m`. Then there is a fundamental class `x` of `B` with

`[X] ⌢ η = f_* x`

(`TauCeti.exists_isFundamentalClass_singularCap_tubeExtension_eq`). The class `x` is the homology
Thom image of the restriction of `[X]` to the tube, and the homology Thom map is bijective
(`TauCeti.bijective_homologyThomMap`). On the connected manifold `B` it is a multiple `c • [B]` of
a fundamental class (`TauCeti.IsFundamentalClass.existsUnique_eq_smul`), and `c` is a unit because
at a point of the core the restriction of `[X]` is `c` times a local class and generates the local
homology of `X`, a copy of `K`. Which fundamental class `x` is, among the classes `±[B]` of a
connected oriented `B` with integral coefficients, depends on the orientations of `X`, of `B` and
of the Thom class; it is not determined here.

**The self-intersection.** Evaluating cup products on `[X]` then reads
`⟨η ⌣ β, [X]⟩ = ⟨f^* β, x⟩` for every `β ∈ Hᵖ(X; K)`
(`TauCeti.singularKronecker_singularCup_tubeExtension_eq`), and for `p = n`, with
`f^* η = e(u)` (`TauCeti.singularCohomologyMap_tubeExtension`),

`⟨η ⌣ η, [X]⟩ = ⟨e(u), x⟩`

(`TauCeti.singularKronecker_singularCup_tubeExtension_self`): the cup square of the Poincaré
dual of `f_* x` on `[X]`, the self-intersection number of `f_* x`, is the Euler number of the
bundle on `x`. For a closed surface embedded in a closed four-manifold, with the normal bundle and
its Thom class, this is the identification of the normal Euler number with the self-intersection
that the adjunction formula needs, up to the sign fixed by the orientations.

## Main results

* `TauCeti.isIso_singularHomologyMap_tubePairMap`: excision onto a tube in homology.
* `TauCeti.singularHomologyFunctor_map_tubeHom`: `Φ_* = f_* π_*` on homology.
* `TauCeti.singularCap_tubeExtension`: `z ⌢ η = f_* Φ_u(z_E)`.
* `TauCeti.exists_isFundamentalClass_singularCap_tubeExtension_eq`: `[X] ⌢ η = f_* x` for a
  fundamental class `x` of `B`.
* `TauCeti.singularKronecker_singularCup_tubeExtension_eq`: `⟨η ⌣ β, [X]⟩ = ⟨f^* β, x⟩`.
* `TauCeti.singularKronecker_singularCup_tubeExtension_self`: `⟨η ⌣ η, [X]⟩ = ⟨e(u), x⟩`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer (1982), §6 (the Thom class of the normal bundle of a submanifold is its Poincaré
  dual, and its self-intersection).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §11, Theorem 11.11 (the Euler class of the normal bundle and the
  self-intersection).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits MonoidalCategory Set Module AlgebraicTopology Topology

universe w v u

namespace TauCeti

section VectorBundle

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {X : Type w} [TopologicalSpace X] {f : C(B, X)} {Φ : C(TotalSpace F E, X)}
  {K : Type w} [CommRing K]

/-- **The cap product with a tubular extension.** Let `Φ : E → X` be a tube around `f` with closed
image and `u ∈ Hⁿ(E, E₀; K)`. For a class `z ∈ Hₘ(X)` and a class `z_E ∈ Hₘ(E, E₀)` carried by the
tube onto the image of `z` in `Hₘ(X, X ∖ f(B))`, capping `z` with the tubular extension of `u` is
pushing the homology Thom image `Φ_u(z_E) = π_*(z_E ⌢ u)` forward along `f`:
`z ⌢ i(u) = f_* Φ_u(z_E)`. -/
theorem singularCap_tubeExtension (A : ModuleCat.{w} K) (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) {n p m : ℕ}
    (h : n + p = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    {z : ((singularHomologyFunctor (ModuleCat.{w} K) m).obj A).obj (TopCat.of X)}
    {zE : ((thomPair F E).singularHomology A m : ModuleCat.{w} K)}
    (hz : TopPair.singularHomologyMap (tubePairMap F E Φ hΦ.injective hΦf) A m zE =
      (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularHomologyπ A m z) :
    (TopCat.of X).singularCap K (λ_ A).inv (λ_ A).hom n p m h
        (tubeExtension (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf n u) z =
      ((singularHomologyFunctor (ModuleCat.{w} K) p).obj A).map (TopCat.ofHom f)
        (homologyThomMap F E A n p m h u zE) := by
  let P := TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ
  let g := tubePairMap F E Φ hΦ.injective hΦf
  let u' := (tubeCohomologyIso (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf n).inv u
  have hu : TopPair.singularCohomologyMap g n u' = u := by
    have := (tubeCohomologyIso (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf
      n).inv_hom_id_apply u
    rwa [tubeCohomologyIso_hom] at this
  have hη : tubeExtension (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf n u =
      P.singularCohomologyπ (ModuleCat.of K K) K (ModuleCat.of K K) n u' := by
    rw [tubeExtension_def]
    rfl
  -- Move the cap product from `X` to the pair `(X, X ∖ f(B))`, then to the Thom pair.
  have hcap := TopPair.singularCap_singularCohomologyπ P K (λ_ A).inv (λ_ A).hom n p m h u'
  have hnat := TopPair.singularCap_naturality g K (λ_ A).inv (λ_ A).hom n p m h u'
  rw [tubePairMap_fst] at hnat
  have hπ := singularHomologyFunctor_map_tubeHom A F E hΦf p
  have step₁ : (TopCat.of X).singularCap K (λ_ A).inv (λ_ A).hom n p m h
        (tubeExtension (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf n u) z =
      P.singularCap K (λ_ A).inv (λ_ A).hom n p m h u'
        (TopPair.singularHomologyMap g A m zE) := by
    rw [hη, hz]
    exact congrArg (fun φ ↦ ModuleCat.Hom.hom φ z) hcap
  have step₂ : P.singularCap K (λ_ A).inv (λ_ A).hom n p m h u'
        (TopPair.singularHomologyMap g A m zE) =
      ((singularHomologyFunctor (ModuleCat.{w} K) p).obj A).map (tubeHom F E Φ)
        ((thomPair F E).singularCap K (λ_ A).inv (λ_ A).hom n p m h u zE) := by
    have := (congrArg (fun φ ↦ ModuleCat.Hom.hom φ zE) hnat).symm
    -- In `hnat` the cochain coefficients are the tensor unit `𝟙_ (ModuleCat K)`, which is
    -- `ModuleCat.of K K` only up to unfolding, so `hu` is applied by `erw`.
    erw [hu] at this
    exact this
  refine step₁.trans (step₂.trans ?_)
  rw [hπ, homologyThomMap_apply]
  rfl

section Kronecker

variable {n p m : ℕ}
  {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n}
  {μX : ((singularHomologyFunctor (ModuleCat.{w} K) m).obj (ModuleCat.of K K)).obj (TopCat.of X)}
  {x : ((singularHomologyFunctor (ModuleCat.{w} K) p).obj (ModuleCat.of K K)).obj (TopCat.of B)}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] in
/-- **Poincaré duality in Kronecker form.** If capping `[X]` with the tubular extension `η` of
`u ∈ Hⁿ(E, E₀; K)` gives `f_* x`, then evaluating cup products with `η` on `[X]` is evaluating
pull-backs along the core on `x`: `⟨η ⌣ β, [X]⟩ = ⟨f^* β, x⟩` for every `β ∈ Hᵖ(X; K)`. -/
theorem singularKronecker_singularCup_tubeExtension_eq (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (h : n + p = m)
    (hx : (TopCat.of X).singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
        n p m h (tubeExtension (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf n u) μX =
      ((singularHomologyFunctor (ModuleCat.{w} K) p).obj (ModuleCat.of K K)).map
        (TopCat.ofHom f) x)
    (β : (TopCat.of X).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p) :
    (TopCat.of X).singularKronecker K m ((TopCat.of X).singularCup K (λ_ (ModuleCat.of K K)).inv
        (λ_ (ModuleCat.of K K)).hom n p m h
        (tubeExtension (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf n u) β) μX =
      (TopCat.of B).singularKronecker K p
        (TopCat.singularCohomologyMap (TopCat.ofHom f) p β) x := by
  rw [TopCat.singularKronecker_naturality, ← TopCat.singularCap_comp_singularKronecker,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx]

/-- **The self-intersection of the core is the Euler number.** For a bundle whose rank `n` is the
dimension of the base, if capping `[X]` with the tubular extension `η` of `u ∈ Hⁿ(E, E₀; K)` gives
`f_* x`, then the cup square of `η` on `[X]`, the self-intersection number of `f_* x`, is the Euler
class of `u` on `x`: `⟨η ⌣ η, [X]⟩ = ⟨e(u), x⟩`. -/
theorem singularKronecker_singularCup_tubeExtension_self (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (h : n + n = m)
    {x : ((singularHomologyFunctor (ModuleCat.{w} K) n).obj (ModuleCat.of K K)).obj (TopCat.of B)}
    (hx : (TopCat.of X).singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
        n n m h (tubeExtension (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf n u) μX =
      ((singularHomologyFunctor (ModuleCat.{w} K) n).obj (ModuleCat.of K K)).map
        (TopCat.ofHom f) x) :
    (TopCat.of X).singularKronecker K m ((TopCat.of X).singularCup K (λ_ (ModuleCat.of K K)).inv
        (λ_ (ModuleCat.of K K)).hom n n m h
        (tubeExtension (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf n u)
        (tubeExtension (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf n u)) μX =
      (TopCat.of B).singularKronecker K n
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E n u) x := by
  rw [singularKronecker_singularCup_tubeExtension_eq F E hΦ hΦf hf h hx,
    singularCohomologyMap_tubeExtension]

end Kronecker

end VectorBundle

section Manifold

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {X : Type w} [TopologicalSpace X] {f : C(B, X)} {Φ : C(TotalSpace F E, X)}
  {K : Type w} [CommRing K]
  {EX EB : Type w} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  [ChartedSpace EX X] [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [ChartedSpace EB B] [T2Space B] [ConnectedSpace B] {p m : ℕ}

/-- **The tubular extension of a Thom class is Poincaré dual to the core.** Let `X` be an
`m`-manifold with a fundamental class `[X]`, `B` a connected Hausdorff `p`-manifold with a
fundamental class, `u` a Thom class of a real vector bundle `E → B` of rank `n`, `n + p = m`, and
`Φ : E → X` a tube around `f` with closed image. Then capping `[X]` with the tubular extension
`η` of `u` gives the image `f_* x` of a fundamental class `x` of `B`: `[X] ⌢ η = f_* x`, with
coefficients in any commutative ring `K`. -/
theorem exists_isFundamentalClass_singularCap_tubeExtension_eq (hm : finrank ℝ EX = m)
    (hp : finrank ℝ EB = p) (h : finrank ℝ F + p = m) (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f))
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)}
    (hu : IsThomClass F E u)
    {μB : ((singularHomologyFunctor (ModuleCat.{w} K) p).obj (ModuleCat.of K K)).obj
      (TopCat.of B)} (hμB : IsFundamentalClass μB)
    {μX : ((singularHomologyFunctor (ModuleCat.{w} K) m).obj (ModuleCat.of K K)).obj
      (TopCat.of X)} (hμX : IsFundamentalClass μX) :
    ∃ x : ((singularHomologyFunctor (ModuleCat.{w} K) p).obj (ModuleCat.of K K)).obj (TopCat.of B),
      IsFundamentalClass x ∧
        (TopCat.of X).singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
            (finrank ℝ F) p m h
            (tubeExtension (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf (finrank ℝ F) u)
            μX =
          ((singularHomologyFunctor (ModuleCat.{w} K) p).obj (ModuleCat.of K K)).map
            (TopCat.ofHom f) x := by
  have : T1Space X := ChartedSpace.t1Space EX X
  let A := ModuleCat.of K K
  let P := TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ
  let g := tubePairMap F E Φ hΦ.injective hΦf
  have hg := isIso_singularHomologyMap_tubePairMap A F E hΦ hΦf hf m
  have hT := bijective_homologyThomMap p m h hu
  let T := homologyThomMap F E A (finrank ℝ F) p m h u
  -- The restriction of `[X]` to the tube, and its homology Thom image.
  obtain ⟨zE, hzE⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 hg).2
    (P.singularHomologyπ A m μX)
  refine ⟨T zE, ?_, singularCap_tubeExtension F E A hΦ hΦf hf h u hzE⟩
  -- `T zE = c • [B]` and `zE = c • wE` with `T wE = [B]`; it remains to see that `c` is a unit.
  obtain ⟨c, hc, -⟩ := hμB.existsUnique_eq_smul hp (T zE)
  obtain ⟨wE, hwE⟩ := hT.2 μB
  have hzw : zE = c • wE := hT.1 (hc.trans (by rw [map_smul, hwE]; rfl))
  rw [hc]
  refine (isFundamentalClass_smul_iff_of_isUnit ?_).2 hμB
  -- At a point `f b` of the core, the local class of `[X]` is `c` times a local class, and it
  -- generates the local homology of `X`, a copy of `K`.
  obtain ⟨b⟩ : Nonempty B := ConnectedSpace.toNonempty
  have hloc := (isFundamentalClass_iff μX).1 hμX (f b)
  rw [singularHomologyToLocalHomology_eq_localHomologyRestriction (ModuleCat.of K K) (M := X)
    (S := range f) (mem_range_self b) μX] at hloc
  have hzE' : ((TopPair.ofSubset ((range f)ᶜ : Set (TopCat.of X))).singularHomologyπ
      (C := ModuleCat.{w} K) (ModuleCat.of K K) m).hom μX =
      (TopPair.singularHomologyMap g (ModuleCat.of K K) m).hom zE := hzE.symm
  rw [hzE', hzw, map_smul, map_smul] at hloc
  have hunit := (localHomologySingletonLinearEquiv (ModuleCat.of K K) hm (LinearEquiv.refl K K)
    (f b)).span_singleton_eq_top_iff_isUnit.1 hloc
  rw [map_smul, smul_eq_mul] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end Manifold

end TauCeti
