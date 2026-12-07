/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import TauCeti.Topology.VectorBundle.Thom.Tube

/-!
# The tubular extension of a Thom class is Poincaré dual to the core

Let `E → B` be a real vector bundle and `Φ : E → X` a tube around `f : B → X`: an open embedding
restricting to `f` on the zero section, with closed image `f(B)`. For a relative class
`u ∈ Hⁿ(E, E₀; K)` its tubular extension `η = i_!(u) ∈ Hⁿ(X; K)` (`TauCeti.tubeExtension`) is
the class read on `(X, X ∖ f(B))` through the tube and forgotten to `X`, and the shriek map
`i^! : Hₘ(X) ⟶ Hₚ(B)` of `u` (`TauCeti.tubeShriek`) restricts a class to `Hₘ(X, X ∖ f(B))`,
reads it in `Hₘ(E, E₀)` and applies the homology Thom map. The cap formula
`z ⌢ η = f_* i^!(z)` (`TauCeti.singularCap_tubeExtension_apply`) reduces Poincaré duality for `η`
to a statement about `i^!`, proved here.

**Poincaré duality.** Let `X` be an `m`-manifold with a fundamental class `[X]`, `B` a connected
Hausdorff `p`-manifold with a fundamental class, and `u` a Thom class of a bundle of rank `n`,
`n + p = m`. Then the shriek image `i^![X]` is a fundamental class of `B`
(`TauCeti.isFundamentalClass_tubeShriek`), so that `[X] ⌢ η = f_* x` for a fundamental class `x`
of `B` (`TauCeti.exists_isFundamentalClass_singularCap_tubeExtension_eq`). The class `i^![X]` is
the homology Thom image of the restriction of `[X]` to the tube, and the homology Thom map is
bijective (`TauCeti.bijective_homologyThomMap`). On the connected manifold `B` it is a multiple
`c • [B]` of a fundamental class (`TauCeti.IsFundamentalClass.existsUnique_eq_smul`), and `c` is a
unit because at a point of the core the restriction of `[X]` is `c` times a local class and
generates the local homology of `X`, a copy of `K`. Which fundamental class `i^![X]` is, among the
classes `±[B]` of a connected oriented `B` with integral coefficients, depends on the orientations
of `X`, of `B` and of the Thom class; it is not determined here.

**The self-intersection.** For any class `u` of degree `n` with `n + n = m`, the Kronecker form
of the cap formula (`TauCeti.singularKronecker_singularCup_tubeExtension`) and `f^* η = e(u)`
(`TauCeti.singularCohomologyMap_tubeExtension`) give

`⟨η ⌣ η, z⟩ = ⟨e(u), i^!(z)⟩`

(`TauCeti.singularKronecker_singularCup_tubeExtension_self`). When moreover `u` is a Thom class and
the hypotheses of the duality above hold (so `p = n`), for `z = [X]` this is the cup square of the
Poincaré dual of `f_* i^![X]` on `[X]`, the self-intersection number of `f_* i^![X]`, as the Euler
number of the bundle on the fundamental class `i^![X]` of `B`. For a closed surface embedded
in a closed four-manifold, with the normal bundle and its Thom class, this is the identification of
the normal Euler number with the self-intersection that the adjunction formula needs, up to the
sign fixed by the orientations.

## Main results

* `TauCeti.isFundamentalClass_tubeShriek`: `i^![X]` is a fundamental class of `B`.
* `TauCeti.exists_isFundamentalClass_singularCap_tubeExtension_eq`: `[X] ⌢ η = f_* x` for a
  fundamental class `x` of `B`.
* `TauCeti.singularKronecker_singularCup_tubeExtension_self`: `⟨η ⌣ η, z⟩ = ⟨e(u), i^!(z)⟩`.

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

universe w

namespace TauCeti

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {X : Type w} [TopologicalSpace X] {f : C(B, X)} {Φ : C(TotalSpace F E, X)}
  {K : Type w} [CommRing K]

/-- **The cup square of a tubular extension is the Euler number on the shriek image.** For a tube
`Φ : E → X` around `f` and any `u ∈ Hⁿ(E, E₀; K)` with `n + n = m`, the cup square of the tubular
extension `η` of `u`, evaluated on a class `z ∈ Hₘ(X; K)`, is the Euler class of `u` evaluated on
the shriek image `i^!(z)`: `⟨η ⌣ η, z⟩ = ⟨e(u), i^!(z)⟩`. When moreover `u` is a Thom class, `z`
is a fundamental class and the hypotheses of `TauCeti.isFundamentalClass_tubeShriek` hold, this is
the self-intersection number of `f_* i^!(z)`, the image of a fundamental class of the core. -/
theorem singularKronecker_singularCup_tubeExtension_self (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) {n m : ℕ} (h : n + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (z : ((singularHomologyFunctor (ModuleCat.{w} K) m).obj (ModuleCat.of K K)).obj
      (TopCat.of X)) :
    (TopCat.of X).singularKronecker K m ((TopCat.of X).singularCup K (λ_ (ModuleCat.of K K)).inv
        (λ_ (ModuleCat.of K K)).hom n n m h
        (tubeExtension (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf n u)
        (tubeExtension (ModuleCat.of K K) K (ModuleCat.of K K) F E hΦ hΦf hf n u)) z =
      (TopCat.of B).singularKronecker K n
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E n u)
        (tubeShriek F E (ModuleCat.of K K) hΦ hΦf hf n n m h u z) := by
  rw [singularKronecker_singularCup_tubeExtension, ConcreteCategory.comp_apply,
    singularCohomologyMap_tubeExtension]

section Manifold

variable {EX EB : Type w} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  [ChartedSpace EX X] [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [ChartedSpace EB B] [T2Space B] [ConnectedSpace B] {p m : ℕ}

/-- **The shriek map of a Thom class sends a fundamental class to a fundamental class.** Let `X`
be an `m`-manifold with a fundamental class `[X]`, `B` a connected Hausdorff `p`-manifold with a
fundamental class, `u` a Thom class of a real vector bundle `E → B` of rank `n`, `n + p = m`, and
`Φ : E → X` a tube around `f` with closed image. Then the image `i^![X]` of `[X]` under the shriek
map of the tube (`TauCeti.tubeShriek`) is a fundamental class of `B`, with coefficients in any
commutative ring `K`. -/
theorem isFundamentalClass_tubeShriek (hm : finrank ℝ EX = m) (hp : finrank ℝ EB = p)
    (h : finrank ℝ F + p = m) (hΦ : IsOpenEmbedding Φ) (hΦf : ∀ b, Φ (zeroSection F E b) = f b)
    (hf : IsClosed (range f))
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)}
    (hu : IsThomClass F E u)
    {μB : ((singularHomologyFunctor (ModuleCat.{w} K) p).obj (ModuleCat.of K K)).obj
      (TopCat.of B)} (hμB : IsFundamentalClass μB)
    {μX : ((singularHomologyFunctor (ModuleCat.{w} K) m).obj (ModuleCat.of K K)).obj
      (TopCat.of X)} (hμX : IsFundamentalClass μX) :
    IsFundamentalClass (tubeShriek F E (ModuleCat.of K K) hΦ hΦf hf (finrank ℝ F) p m h u μX) := by
  have : T1Space X := ChartedSpace.t1Space EX X
  have hg := isIso_singularHomologyMap_tubePairMap (ModuleCat.of K K) F E hΦ hΦf hf m
  have hT := bijective_homologyThomMap p m h hu
  let T := homologyThomMap F E (ModuleCat.of K K) (finrank ℝ F) p m h u
  -- The restriction of `[X]` to the tube, and its homology Thom image.
  obtain ⟨zE, hzE⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 hg).2
    ((TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularHomologyπ (ModuleCat.of K K) m μX)
  rw [tubeShriek_eq_of_singularHomologyπ_eq F E hΦ hΦf hf h u hzE.symm]
  -- `T zE = c • [B]` and `zE = c • wE` with `T wE = [B]`; it remains to see that `c` is a unit.
  obtain ⟨c, hc, -⟩ := hμB.existsUnique_eq_smul hp (T zE)
  obtain ⟨wE, hwE⟩ := hT.2 μB
  -- `hT` applies `T` through `.hom` and `hc` through the `ConcreteCategory` coercion; the two
  -- agree by definition, so `hc` closes the goal by `exact`.
  have hzw : zE = c • wE := hT.1 (by rw [map_smul, hwE]; exact hc)
  rw [hc]
  refine (isFundamentalClass_smul_iff_of_isUnit ?_).2 hμB
  -- At a point `f b` of the core, the local class of `[X]` is `c` times a local class, and it
  -- generates the local homology of `X`, a copy of `K`.
  obtain ⟨b⟩ : Nonempty B := ConnectedSpace.toNonempty
  have hloc := (isFundamentalClass_iff μX).1 hμX (f b)
  rw [singularHomologyToLocalHomology_eq_localHomologyRestriction (ModuleCat.of K K) (M := X)
    (S := range f) (mem_range_self b) μX] at hloc
  rw [← hzE, hzw, map_smul, map_smul] at hloc
  have hunit := (localHomologySingletonLinearEquiv (ModuleCat.of K K) hm (LinearEquiv.refl K K)
    (f b)).span_singleton_eq_top_iff_isUnit.1 hloc
  rw [map_smul, smul_eq_mul] at hunit
  exact isUnit_of_mul_isUnit_left hunit

/-- **The tubular extension of a Thom class is Poincaré dual to the core.** Under the hypotheses
of `TauCeti.isFundamentalClass_tubeShriek`, capping `[X]` with the tubular extension `η` of `u`
gives the image `f_* x` of a fundamental class `x` of `B`: `[X] ⌢ η = f_* x`, with coefficients in
any commutative ring `K`. -/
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
            (TopCat.ofHom f) x :=
  ⟨_, isFundamentalClass_tubeShriek hm hp h hΦ hΦf hf hu hμB hμX,
    singularCap_tubeExtension_apply F E (ModuleCat.of K K) hΦ hΦf hf h u μX⟩

end Manifold

end TauCeti
