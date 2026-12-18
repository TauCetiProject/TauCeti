/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.Topology.VectorBundle.Thom.PoincareDual

/-!
# Integral intersection numbers with the core of a tube

Let `X` be a closed manifold of dimension `m` with a homological orientation, and write
`[X]_ℤ` for its fundamental class with chain coefficients `ℤ`
(`TauCeti.HomologicalOrientation.intFundamentalClass`). Let `B` be a closed connected manifold
of dimension `p` with a homological orientation, `E → B` a real vector bundle of rank `n`,
`n + p = m`, and `Φ : E → X` a tube around `f : B → X`, that is, an open embedding restricting to
`f` on the zero section, with closed image `f(B)`. For an integral Thom class `u` of `E`, write
`η = i_!(u) ∈ Hⁿ(X; ℤ)` for its tubular extension (`TauCeti.tubeExtension`) and
`i^! : Hₘ(X; ℤ) → Hₚ(B; ℤ)` for the shriek map of the tube (`TauCeti.tubeShriek`). This file
reads the duality between `η` and the core `f_*[B]_ℤ` in the integral Poincaré duality of `X` and
its intersection pairing (`TauCeti.HomologicalOrientation.poincareDualEquiv`,
`TauCeti.HomologicalOrientation.intersectionPairing`).

* **The sign of the tube.** The shriek image `i^![X]_ℤ` is a fundamental class of `B`
  (`TauCeti.isFundamentalClass_tubeShriek`), so it is `[B]_ℤ` or `-[B]_ℤ`
  (`TauCeti.tubeShriek_intFundamentalClass_eq_or_eq_neg`). Which one occurs depends on how the
  tube, the orientation of `X`, the orientation of `B` and the Thom class fit together. Replacing
  `u` by the Thom class `-u` changes the sign, so some Thom class has `i^![X]_ℤ = [B]_ℤ` as soon
  as `E` has one (`TauCeti.exists_isThomClass_tubeShriek_intFundamentalClass_eq`).
* **Poincaré duality.** The Poincaré dual `[X]_ℤ ⌢ η` of `η` is `f_* i^![X]_ℤ`
  (`TauCeti.poincareDualEquiv_tubeExtension`), hence `±f_*[B]_ℤ`.
* **Intersection numbers with the core.** When `n = p`, so that `m = 2n`, the intersection number
  of `f_* i^![X]_ℤ` with any class `y ∈ Hₙ(X; ℤ)` is `(-1)^(n n) ⟨η, y⟩`
  (`TauCeti.intersectionPairing_map_tubeShriek`). For a Thom class, the intersection number of the
  core `f_*[B]_ℤ` with `y` is therefore `±(-1)^(n n) ⟨η, y⟩`
  (`TauCeti.intersectionPairing_map_intFundamentalClass_eq_or_eq_neg`), with the sign `+` when
  `i^![X]_ℤ = [B]_ℤ` (`TauCeti.intersectionPairing_map_intFundamentalClass_of_tubeShriek_eq`).
  Evaluating `η` on the image of the fundamental class of a closed oriented `n`-manifold is a sum
  of local intersection numbers, which
  `TauCeti.Topology.VectorBundle.Thom.Tube.Intersection` uses to compute intersection numbers with
  the core.
* **The self-intersection.** When `n = p`, the self-intersection number of the core is the Euler
  number of `u` on the shriek image of `[X]_ℤ`:

  `f_*[B]_ℤ · f_*[B]_ℤ = ⟨e(u), i^![X]_ℤ⟩`

  (`TauCeti.intersectionPairing_map_intFundamentalClass_self`). The sign of `i^![X]_ℤ = ±[B]_ℤ`
  enters once, since the self-intersection is quadratic in the class. So
  `f_*[B]_ℤ · f_*[B]_ℤ = ⟨e(u), [B]_ℤ⟩` for a Thom class with `i^![X]_ℤ = [B]_ℤ`
  (`TauCeti.intersectionPairing_map_intFundamentalClass_self_of_tubeShriek_eq`).
* **Four-manifolds.** For a closed oriented four-manifold and a surface `B`, the same holds in the
  intersection form on `H₂(X; ℤ)` (`TauCeti.HomologicalOrientation.intersectionForm`), the form in
  which classes of embedded surfaces are paired: a class `x` read with chain coefficients `ℤ` as
  `f_*[B]_ℤ` has `x · x = ⟨e(u), i^![X]_ℤ⟩`
  (`TauCeti.intersectionForm_self_eq_singularKronecker_eulerClass_tubeShriek`).

For a closed oriented surface embedded in a closed oriented four-manifold, with its normal bundle
and a tube from the tubular neighbourhood theorem, this is the identification of the
self-intersection of the surface with the Euler number of its normal bundle, for the integral
Thom class compatible with the orientations of the surface and of the four-manifold through the
tube. Identifying that Thom class with the one of a given orientation of the normal bundle, such
as its complex orientation, needs the local comparison of the orientations at a point of the core
and is not made here.

## Main results

* `TauCeti.tubeShriek_intFundamentalClass_eq_or_eq_neg`: `i^![X]_ℤ = ±[B]_ℤ`.
* `TauCeti.poincareDualEquiv_tubeExtension`: `PD(η) = f_* i^![X]_ℤ`.
* `TauCeti.intersectionPairing_map_tubeShriek`: `f_* i^![X]_ℤ · y = (-1)^(n n) ⟨η, y⟩`.
* `TauCeti.intersectionPairing_map_intFundamentalClass_eq_or_eq_neg`:
  `f_*[B]_ℤ · y = ±(-1)^(n n) ⟨η, y⟩`.
* `TauCeti.intersectionPairing_map_intFundamentalClass_self`:
  `f_*[B]_ℤ · f_*[B]_ℤ = ⟨e(u), i^![X]_ℤ⟩`.
* `TauCeti.intersectionForm_self_eq_singularKronecker_eulerClass_tubeShriek`: the same in the
  intersection form of a four-manifold.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §11, Corollary 11.4 and Theorem 11.11 (the Thom class of the normal bundle is
  dual to the submanifold, and its Euler number is the self-intersection).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer (1982), §6.
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Set Module AlgebraicTopology Topology

namespace TauCeti

-- The cohomology of `ModuleCat ℤ` carries two `ℤ`-linear structures, that of a category of modules
-- and that of a preadditive category; the tube, the Poincaré duality and the intersection pairing
-- all use the first.
attribute [local instance 1100] ModuleCat.instLinear

variable {B : Type} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {f : C(B, X)}
  {Φ : C(TotalSpace F E, X)}
  {EX EB : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  [ChartedSpace EX X] [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [ChartedSpace EB B] [T2Space B] [CompactSpace B] [ConnectedSpace B] {n p m : ℕ}
  (oX : HomologicalOrientation X EX m) (hm : finrank ℝ EX = m)
  (hΦ : IsOpenEmbedding Φ) (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f))
  (hn : finrank ℝ F = n)

/-- **The shriek image of the integral fundamental class is `±[B]_ℤ`.** For a tube `Φ` around
`f : B → X` from a closed connected oriented `p`-manifold into a closed oriented `m`-manifold, and
an integral Thom class `u` of a bundle of rank `n` with `n + p = m`, the shriek map of the tube
sends `[X]_ℤ` to `[B]_ℤ` or to `-[B]_ℤ`. -/
theorem tubeShriek_intFundamentalClass_eq_or_eq_neg (oB : HomologicalOrientation B EB p)
    (hp : finrank ℝ EB = p) (h : n + p = m)
    {u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n}
    (hu : IsThomClass F E (hn ▸ u)) :
    tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf n p m h u (oX.intFundamentalClass hm) =
        oB.intFundamentalClass hp ∨
      tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf n p m h u (oX.intFundamentalClass hm) =
        -oB.intFundamentalClass hp := by
  subst hn
  exact (oB.isFundamentalClass_iff_eq_intFundamentalClass_or_eq_neg hp _).1
    (isFundamentalClass_tubeShriek hm hp h hΦ hΦf hf hu
      (oB.isFundamentalClass_intFundamentalClass hp) (oX.isFundamentalClass_intFundamentalClass hm))

/-- **A Thom class compatible with the orientations.** If a bundle `E` of rank `n` has an integral
Thom class, then for a tube `Φ` around `f : B → X` from a closed connected oriented `p`-manifold
into a closed oriented `m`-manifold, `n + p = m`, it has one whose shriek map sends `[X]_ℤ` to
`[B]_ℤ`: either the given class or its negative. -/
theorem exists_isThomClass_tubeShriek_intFundamentalClass_eq (oB : HomologicalOrientation B EB p)
    (hp : finrank ℝ EB = p) (h : n + p = m)
    {u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n}
    (hu : IsThomClass F E (hn ▸ u)) :
    ∃ v, IsThomClass F E (hn ▸ v) ∧
      tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf n p m h v (oX.intFundamentalClass hm) =
        oB.intFundamentalClass hp := by
  rcases tubeShriek_intFundamentalClass_eq_or_eq_neg oX hm hΦ hΦf hf hn oB hp h hu with h' | h'
  · exact ⟨u, hu, h'⟩
  · refine ⟨-u, ?_, ?_⟩
    · subst hn
      exact hu.neg
    · simp [h']

omit [T2Space B] [CompactSpace B] [ConnectedSpace B] in
/-- **The tubular extension of a relative class is Poincaré dual to its shriek image.** For a tube
`Φ` around `f : B → X` into a closed oriented `m`-manifold and a relative class
`u ∈ Hⁿ(E, E₀; ℤ)`, `n + p = m`, the Poincaré dual `[X]_ℤ ⌢ η` of its tubular extension `η` is
`f_* i^![X]_ℤ`. For a Thom class and a closed connected oriented core, `i^![X]_ℤ = ±[B]_ℤ`
(`TauCeti.tubeShriek_intFundamentalClass_eq_or_eq_neg`). -/
theorem poincareDualEquiv_tubeExtension (h : n + p = m)
    (u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n) :
    oX.poincareDualEquiv hm h
        (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n u) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f)
          (tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf n p m h u
            (oX.intFundamentalClass hm)) := by
  rw [HomologicalOrientation.poincareDualEquiv_apply, TopCat.singularCapLinearMap_apply]
  exact singularCap_tubeExtension_apply F E _ hΦ hΦf hf h u _

omit [T2Space B] [CompactSpace B] [ConnectedSpace B] in
/-- **Intersection numbers with the shriek image of the core.** For a tube `Φ` around `f : B → X`
into a closed oriented `2n`-manifold and a relative class `u ∈ Hⁿ(E, E₀; ℤ)`, the intersection
number of `f_* i^![X]_ℤ` with any class `y ∈ Hₙ(X; ℤ)` is the evaluation of the tubular extension
`η` of `u` on `y`, up to the sign `(-1)^(n n)` of the intersection pairing:
`f_* i^![X]_ℤ · y = (-1)^(n n) ⟨η, y⟩`. -/
theorem intersectionPairing_map_tubeShriek (h : n + n = m)
    (u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) :
    oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf n n m h u
            (oX.intFundamentalClass hm))) y =
      (-1) ^ (n * n) * ((TopCat.of X).singularKronecker ℤ n
        (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n u)).hom
          y := by
  rw [← poincareDualEquiv_tubeExtension oX hm hΦ hΦf hf h u,
    HomologicalOrientation.intersectionPairing_poincareDualEquiv_left]

/-- **Intersection numbers with the core of a tube.** For a tube `Φ` around `f : B → X` from a
closed connected oriented `n`-manifold into a closed oriented `2n`-manifold and an integral Thom
class `u` of a bundle of rank `n`, the intersection number of the core `f_*[B]_ℤ` with any class
`y ∈ Hₙ(X; ℤ)` is, up to sign, the evaluation of the tubular extension `η` of `u` on `y`:
`f_*[B]_ℤ · y = ± (-1)^(n n) ⟨η, y⟩`, with the sign `+` when `i^![X]_ℤ = [B]_ℤ`
(`TauCeti.intersectionPairing_map_intFundamentalClass_of_tubeShriek_eq`). -/
theorem intersectionPairing_map_intFundamentalClass_eq_or_eq_neg
    (oB : HomologicalOrientation B EB n) (hp : finrank ℝ EB = n) (h : n + n = m)
    {u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n}
    (hu : IsThomClass F E (hn ▸ u))
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) :
    oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp)) y =
        (-1) ^ (n * n) * ((TopCat.of X).singularKronecker ℤ n
          (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n u)).hom
            y ∨
      oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp)) y =
        -((-1) ^ (n * n) * ((TopCat.of X).singularKronecker ℤ n
          (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n u)).hom
            y) := by
  rw [← intersectionPairing_map_tubeShriek oX hm hΦ hΦf hf h u y]
  rcases tubeShriek_intFundamentalClass_eq_or_eq_neg oX hm hΦ hΦf hf hn oB hp h hu with h' | h'
  · exact Or.inl (by rw [h'])
  · exact Or.inr (by rw [h', map_neg, LinearMap.map_neg₂, neg_neg])

omit [ConnectedSpace B] in
/-- **Intersection numbers with the core of a tube, for a compatible Thom class.** If the shriek
map of `u ∈ Hⁿ(E, E₀; ℤ)` sends `[X]_ℤ` to `[B]_ℤ`, as it does for one of a Thom class and its
negative (`TauCeti.exists_isThomClass_tubeShriek_intFundamentalClass_eq`), then the intersection
number of the core with any class `y ∈ Hₙ(X; ℤ)` is `f_*[B]_ℤ · y = (-1)^(n n) ⟨η, y⟩` for the
tubular extension `η` of `u`. -/
theorem intersectionPairing_map_intFundamentalClass_of_tubeShriek_eq
    (oB : HomologicalOrientation B EB n) (hp : finrank ℝ EB = n) (h : n + n = m)
    {u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n}
    (hsh : tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf n n m h u
      (oX.intFundamentalClass hm) = oB.intFundamentalClass hp)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) :
    oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp)) y =
      (-1) ^ (n * n) * ((TopCat.of X).singularKronecker ℤ n
        (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n u)).hom
          y := by
  rw [← hsh, intersectionPairing_map_tubeShriek oX hm hΦ hΦf hf h u y]

/-- **The self-intersection of the core of a tube is an Euler number.** For a tube `Φ` around
`f : B → X` from a closed connected oriented `n`-manifold into a closed oriented `2n`-manifold,
and an integral Thom class `u` of a bundle of rank `n`, the self-intersection number of
`f_*[B]_ℤ` is the Euler number of `u` on the shriek image of `[X]_ℤ`:
`f_*[B]_ℤ · f_*[B]_ℤ = ⟨e(u), i^![X]_ℤ⟩`, where `i^![X]_ℤ = ±[B]_ℤ`. -/
theorem intersectionPairing_map_intFundamentalClass_self (oB : HomologicalOrientation B EB n)
    (hp : finrank ℝ EB = n) (h : n + n = m)
    {u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n}
    (hu : IsThomClass F E (hn ▸ u)) :
    oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp))
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp)) =
      (TopCat.of B).singularKronecker ℤ n
        (eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E n u)
        (tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf n n m h u
          (oX.intFundamentalClass hm)) := by
  -- `f_*[B]_ℤ = ±PD(η)` for the tubular extension `η` of `u`, and the self-intersection does not
  -- see the sign.
  have hself : oX.intersectionPairing hm h
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f) (oB.intFundamentalClass hp))
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f) (oB.intFundamentalClass hp)) =
      oX.intersectionPairing hm h
        (oX.poincareDualEquiv hm h
          (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n u))
        (oX.poincareDualEquiv hm h
          (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n u)) := by
    rw [poincareDualEquiv_tubeExtension oX hm hΦ hΦf hf h u]
    rcases tubeShriek_intFundamentalClass_eq_or_eq_neg oX hm hΦ hΦf hf hn oB hp h hu with h' | h'
    · rw [h']
    · rw [h', map_neg, LinearMap.map_neg₂, LinearMap.map_neg, neg_neg]
  rw [hself, HomologicalOrientation.intersectionPairing_poincareDualEquiv,
    TopCat.singularCupPairing_apply]
  exact singularKronecker_singularCup_tubeExtension_self F E hΦ hΦf hf h u _

/-- **The self-intersection of the core of a tube, for a compatible Thom class.** If the shriek
map of an integral Thom class `u` sends `[X]_ℤ` to `[B]_ℤ`, as it does for one of `u` and `-u`
(`TauCeti.exists_isThomClass_tubeShriek_intFundamentalClass_eq`), then the self-intersection
number of the core is the Euler number of `u` on `[B]_ℤ`:
`f_*[B]_ℤ · f_*[B]_ℤ = ⟨e(u), [B]_ℤ⟩`. -/
theorem intersectionPairing_map_intFundamentalClass_self_of_tubeShriek_eq
    (oB : HomologicalOrientation B EB n) (hp : finrank ℝ EB = n) (h : n + n = m)
    {u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n}
    (hu : IsThomClass F E (hn ▸ u))
    (hsh : tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf n n m h u
      (oX.intFundamentalClass hm) = oB.intFundamentalClass hp) :
    oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp))
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp)) =
      (TopCat.of B).singularKronecker ℤ n
        (eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E n u)
        (oB.intFundamentalClass hp) := by
  rw [intersectionPairing_map_intFundamentalClass_self oX hm hΦ hΦf hf hn oB hp h hu, hsh]

/-- **The self-intersection of an embedded surface in a four-manifold is an Euler number.** For a
closed oriented four-manifold `X`, a tube `Φ` around `f : B → X` from a closed connected oriented
surface and an integral Thom class `u` of a bundle of rank two, a class `x ∈ H₂(X; ℤ)` read with
chain coefficients `ℤ` as `f_*[B]_ℤ` has intersection number `x · x = ⟨e(u), i^![X]_ℤ⟩` in the
intersection form of `X`. -/
theorem intersectionForm_self_eq_singularKronecker_eulerClass_tubeShriek (h : 2 + 2 = m)
    (hn : finrank ℝ F = 2) (oB : HomologicalOrientation B EB 2) (hp : finrank ℝ EB = 2)
    {u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2}
    (hu : IsThomClass F E (hn ▸ u)) {x : secondHomology X}
    (hx : (uliftIntHomologyIso (TopCat.of X) 2).hom.hom x =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f) (oB.intFundamentalClass hp)) :
    oX.intersectionForm hm h x x =
      (TopCat.of B).singularKronecker ℤ 2
        (eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E 2 u)
        (tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf 2 2 m h u
          (oX.intFundamentalClass hm)) := by
  rw [HomologicalOrientation.intersectionForm_apply, hx]
  exact intersectionPairing_map_intFundamentalClass_self oX hm hΦ hΦf hf hn oB hp h hu

end TauCeti
