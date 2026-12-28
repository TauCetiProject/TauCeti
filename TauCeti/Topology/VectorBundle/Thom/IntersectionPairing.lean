/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.Topology.VectorBundle.Thom.PoincareDual
public import TauCeti.Topology.VectorBundle.Thom.IntegralCoefficients
public import TauCeti.Topology.VectorBundle.Thom.Tube.Intersection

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
* **Intersection numbers as sums of local terms.** Let `B` be connected of dimension `n`, `u` a
  Thom class with coefficients `ULift ℤ`, such as the Thom class of an orientation
  (`TauCeti.VectorBundleOrientation.thomClass`), and `g : N → X` a map from a closed oriented
  `n`-manifold. Up to sign, `f_*[B]_ℤ · g_*[N]_ℤ` is the evaluation of the tubular extension of `u`
  on `g_*[N]`
  (`TauCeti.abs_intersectionPairing_map_intFundamentalClass_eq_abs_evalFundamentalClass`), since
  the tubular extension of the integral image of `u` is Poincaré dual to `±f_*[B]_ℤ`. Hence, by
  `TauCeti.Topology.VectorBundle.Thom.Tube.Intersection`:
  - when `g⁻¹(f(B))` is finite, the intersection number is, up to sign, the sum of the local
    evaluations of `u` at the points of `g⁻¹(f(B))`
    (`TauCeti.abs_intersectionPairing_map_intFundamentalClass_eq_abs_sum_localEval`). These are the
    local intersection numbers of `g` with `f` up to one sign that does not depend on the point but
    is fixed by `u`, through whether the shriek map of the tube for the integral image of `u` sends
    `[X]_ℤ` to `[B]_ℤ` or to `-[B]_ℤ`;
  - when these local evaluations are all positive, `g⁻¹(f(B))` has at most
    `|f_*[B]_ℤ · g_*[N]_ℤ|` points
    (`TauCeti.card_le_abs_intersectionPairing_map_intFundamentalClass`), so `g` misses `f(B)` as
    soon as the intersection number vanishes
    (`TauCeti.disjoint_range_of_intersectionPairing_map_intFundamentalClass_eq_zero`);
  - for surfaces in a four-manifold, the same holds in the intersection form on `H₂(X; ℤ)`
    (`TauCeti.card_le_abs_intersectionForm_mapFundamentalClass`,
    `TauCeti.disjoint_range_of_intersectionForm_mapFundamentalClass_eq_zero`).

  In Taubes's count of embedded pseudoholomorphic curves this shows that distinct images on a
  square-zero ray are disjoint, once the local intersection numbers of two distinct `J`-holomorphic
  curves are known to be positive. The positivity of the local evaluations must be checked for the
  class `u` compatible with the orientations, whose integral image has shriek map sending `[X]_ℤ`
  to `[B]_ℤ` (either a given Thom class or its negative,
  `TauCeti.exists_isThomClass_tubeShriek_intFundamentalClass_eq`); it is not proved here.
  When the Thom class of an orientation of `E` is known to be this class, the bound holds without
  the absolute value (`TauCeti.card_le_intersectionForm_mapFundamentalClass_of_tubeShriek_eq`).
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
and is not made here; for the normal tube of an embedded pseudoholomorphic curve it is made in
`TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Normal.Tube`.

## Main results

* `TauCeti.tubeShriek_intFundamentalClass_eq_or_eq_neg`: `i^![X]_ℤ = ±[B]_ℤ`.
* `TauCeti.poincareDualEquiv_tubeExtension`: `PD(η) = f_* i^![X]_ℤ`.
* `TauCeti.intersectionPairing_map_tubeShriek`: `f_* i^![X]_ℤ · y = (-1)^(n n) ⟨η, y⟩`.
* `TauCeti.exists_forall_intersectionPairing_map_intFundamentalClass_eq_mul_and_self_eq_mul`:
  `f_*[B]_ℤ · y = ε (-1)^(n n) ⟨η, y⟩` for one sign `ε = ±1` and every `y`, and the same sign
  gives the self-intersection `f_*[B]_ℤ · f_*[B]_ℤ = ε ⟨e(u), [B]_ℤ⟩`.
* `TauCeti.intersectionPairing_map_intFundamentalClass_eq_or_eq_neg`:
  `f_*[B]_ℤ · y = ±(-1)^(n n) ⟨η, y⟩`.
* `TauCeti.`
  `exists_intersectionPairing_map_intFundamentalClass_eq_mul_evalFundamentalClass_and_self_eq_mul`:
  `f_*[B]_ℤ · g_*[N]_ℤ = ε ⟨η, g_*[N]⟩` for one sign `ε = ±1` and every `g`, and the same sign
  gives the self-intersection `f_*[B]_ℤ · f_*[B]_ℤ = ε (-1)^(n n) ⟨e(u), [B]⟩`.
* `TauCeti.abs_intersectionPairing_map_intFundamentalClass_eq_abs_sum_localEval`: the intersection
  number `f_*[B]_ℤ · g_*[N]_ℤ` is, up to sign, the sum of the local evaluations of `u`.
* `TauCeti.card_le_abs_intersectionPairing_map_intFundamentalClass`,
  `TauCeti.disjoint_range_of_intersectionPairing_map_intFundamentalClass_eq_zero`: with positive
  local evaluations of `u`, the intersection number bounds the number of intersection points,
  and a zero intersection number forces disjointness.
* `TauCeti.exists_forall_card_le_mul_intersectionPairing_map_intFundamentalClass_and_self_eq_mul`:
  one sign `ε = ±1`, fixed by the tube and the Thom class, makes the number of intersection
  points at most `ε` times the intersection number for every such `g`, and gives the
  self-intersection `f_*[B]_ℤ · f_*[B]_ℤ = ε (-1)^(n n) ⟨e(u), [B]⟩`.
* `TauCeti.card_le_abs_intersectionForm_mapFundamentalClass`,
  `TauCeti.disjoint_range_of_intersectionForm_mapFundamentalClass_eq_zero`: the same for surfaces
  in a four-manifold, in the intersection form on `H₂(X; ℤ)`.
* `TauCeti.exists_forall_card_le_mul_intersectionForm_mapFundamentalClass_and_self_eq_mul`: the
  signed bound for surfaces in a four-manifold, in the intersection form on `H₂(X; ℤ)`; its sign is
  the sign relating the self-intersection of the core to its Euler number, `x · x = ε ⟨e(u), [B]⟩`.
* `TauCeti.`
  `intersectionPairing_map_intFundamentalClass_eq_evalFundamentalClass_of_tubeShriek_eq`,
  `TauCeti.card_le_intersectionForm_mapFundamentalClass_of_tubeShriek_eq`: the intersection numbers
  and the bound on the number of intersection points with the sign determined, for an orientation
  of `E` whose integral Thom class has shriek map sending `[X]_ℤ` to `[B]_ℤ`.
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
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §11 (intersection numbers as sums of local intersection numbers).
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

/-- **One sign for the intersection numbers of the core of a tube and for its self-intersection.**
For a tube `Φ` around `f : B → X` from a closed connected oriented `n`-manifold into a closed
oriented `2n`-manifold and an integral Thom class `u` of a bundle of rank `n`, let `ε = ±1` be the
sign with `i^![X]_ℤ = ε [B]_ℤ` (`TauCeti.tubeShriek_intFundamentalClass_eq_or_eq_neg`). Then the
intersection number of the core `f_*[B]_ℤ` with every class `y ∈ Hₙ(X; ℤ)` is
`f_*[B]_ℤ · y = ε (-1)^(n n) ⟨η, y⟩`, for the tubular extension `η` of `u`, and the
self-intersection of the core is `f_*[B]_ℤ · f_*[B]_ℤ = ε ⟨e(u), [B]_ℤ⟩`, with the same `ε`. -/
theorem exists_forall_intersectionPairing_map_intFundamentalClass_eq_mul_and_self_eq_mul
    (oB : HomologicalOrientation B EB n) (hp : finrank ℝ EB = n) (h : n + n = m)
    {u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n}
    (hu : IsThomClass F E (hn ▸ u)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∀ y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
        (TopCat.of X),
        oX.intersectionPairing hm h
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
              (TopCat.ofHom f) (oB.intFundamentalClass hp)) y =
          ε * ((-1) ^ (n * n) * ((TopCat.of X).singularKronecker ℤ n
            (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n
              u)).hom y)) ∧
      oX.intersectionPairing hm h
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            (TopCat.ofHom f) (oB.intFundamentalClass hp))
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            (TopCat.ofHom f) (oB.intFundamentalClass hp)) =
        ε * (TopCat.of B).singularKronecker ℤ n
          (eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E n u)
          (oB.intFundamentalClass hp) := by
  have hself := intersectionPairing_map_intFundamentalClass_self oX hm hΦ hΦf hf hn oB hp h hu
  rcases tubeShriek_intFundamentalClass_eq_or_eq_neg oX hm hΦ hΦf hf hn oB hp h hu with h' | h'
  · refine ⟨1, Or.inl rfl, fun y ↦ ?_, by rw [hself, h', one_mul]⟩
    rw [one_mul, ← intersectionPairing_map_tubeShriek oX hm hΦ hΦf hf h u y, h']
  · refine ⟨-1, Or.inr rfl, fun y ↦ ?_, by rw [hself, h', map_neg, neg_one_mul]⟩
    rw [neg_one_mul, ← intersectionPairing_map_tubeShriek oX hm hΦ hΦf hf h u y, h', map_neg,
      LinearMap.map_neg₂, neg_neg]

/-- **Intersection numbers with the core of a tube.** For a tube `Φ` around `f : B → X` from a
closed connected oriented `n`-manifold into a closed oriented `2n`-manifold and an integral Thom
class `u` of a bundle of rank `n`, the intersection number of the core `f_*[B]_ℤ` with any class
`y ∈ Hₙ(X; ℤ)` is, up to sign, the evaluation of the tubular extension `η` of `u` on `y`:
`f_*[B]_ℤ · y = ± (-1)^(n n) ⟨η, y⟩`, with the sign `+` when `i^![X]_ℤ = [B]_ℤ`
(`TauCeti.intersectionPairing_map_intFundamentalClass_of_tubeShriek_eq`). The sign does not depend
on `y`
(`TauCeti.exists_forall_intersectionPairing_map_intFundamentalClass_eq_mul_and_self_eq_mul`). -/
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
  obtain ⟨ε, hε, hεy, -⟩ :=
    exists_forall_intersectionPairing_map_intFundamentalClass_eq_mul_and_self_eq_mul oX hm hΦ hΦf
      hf hn oB hp h hu
  rcases hε with rfl | rfl
  · exact Or.inl ((hεy y).trans (one_mul _))
  · exact Or.inr ((hεy y).trans (neg_one_mul _))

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

/-! ### Intersection numbers with the core of a tube -/

namespace TauCeti

variable {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [ChartedSpace EB B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {EX : Type} [NormedAddCommGroup EX]
  [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [ChartedSpace EX X] {f : C(B, X)}
  {Φ : C(TotalSpace F E, X)} {N G : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G N] {m : ℕ}
  (oX : HomologicalOrientation X EX m) (hm : finrank ℝ EX = m) (hΦ : Topology.IsOpenEmbedding Φ)
  (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (g : C(N, X))

section MiddleDimension

variable {n : ℕ} (oB : HomologicalOrientation B EB n) (hp : finrank ℝ EB = n)
  (oN : HomologicalOrientation N G n) (hN : finrank ℝ G = n) (hF : finrank ℝ F = n)
  (h : n + n = m)

/-- **The intersection numbers with the core of a tube are evaluations of its tubular extension, up
to one sign.** Let `Φ` be a tube around `f : B → X` from a closed connected oriented `n`-manifold
into a closed oriented `2n`-manifold, on a bundle with a Thom class `u` with coefficients
`ULift ℤ`, such as the Thom class of an orientation (`TauCeti.VectorBundleOrientation.thomClass`).
There is a sign `ε = ±1`, fixed by the tube and `u`, such that for every map `g : N → X` from a
closed oriented `n`-manifold the intersection number `f_*[B]_ℤ · g_*[N]_ℤ` is `ε` times the
evaluation of the tubular extension of `u` on `g_*[N]`, and the self-intersection of the core is
`f_*[B]_ℤ · f_*[B]_ℤ = ε (-1)^(n n) ⟨e(u), [B]⟩`. -/
theorem
    exists_intersectionPairing_map_intFundamentalClass_eq_mul_evalFundamentalClass_and_self_eq_mul
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n}
    (hu : IsThomClass F E (hF ▸ u)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∀ {N' G' : Type} [TopologicalSpace N'] [T2Space N'] [CompactSpace N']
        [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G'] [ChartedSpace G' N']
        (g' : C(N', X)) (oN' : HomologicalOrientation N' G' n) (hN' : finrank ℝ G' = n),
        oX.intersectionPairing hm h
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
              (TopCat.ofHom f) (oB.intFundamentalClass hp))
            ((uliftIntHomologyIso (TopCat.of X) n).hom.hom (oN'.mapFundamentalClass hN' g')) =
          ε * (oN'.evalFundamentalClass hN' (ModuleCat.of ℤ (ULift.{0} ℤ)) g'
            (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
              hΦf hf n u)).down) ∧
      oX.intersectionPairing hm h
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            (TopCat.ofHom f) (oB.intFundamentalClass hp))
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            (TopCat.ofHom f) (oB.intFundamentalClass hp)) =
        ε * ((-1) ^ (n * n) * (oB.evalFundamentalClass hp (ModuleCat.of ℤ (ULift.{0} ℤ))
          (ContinuousMap.id B) (eulerClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) F E n u)).down) := by
  have hL : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear :=
    Subsingleton.elim _ _
  set t₀ := (thomPair F E).uliftIntCoeffMap n u
  have ht := isThomClass_eqToHom _ _ hL hF t₀
    (IsThomClass.uliftIntCoeffMap (B := B) (F := F) (E := E) hF hu)
  obtain ⟨ε, hε, hεy, hself⟩ :=
    exists_forall_intersectionPairing_map_intFundamentalClass_eq_mul_and_self_eq_mul oX hm hΦ hΦf
      hf hF oB hp h ht
  refine ⟨ε * (-1) ^ (n * n), ?_, fun g' oN' hN' ↦ ?_, ?_⟩
  · rcases hε with rfl | rfl <;> rcases neg_one_pow_eq_or ℤ (n * n) with h' | h' <;> simp [h']
  · rw [hεy ((uliftIntHomologyIso (TopCat.of X) n).hom.hom (oN'.mapFundamentalClass hN' g'))]
    -- `rw` does not find the pattern: the linear structure `ModuleCat.instLinear` enters the goal
    -- through the instances of
    -- `exists_forall_intersectionPairing_map_intFundamentalClass_eq_mul_and_self_eq_mul` and the
    -- lemma through `letI`, which agree only up to unfolding.
    erw [singularKronecker_tubeExtension_eqToHom hΦ hΦf hf _ _ hL t₀]
    rw [singularKronecker_tubeExtension_uliftIntCoeffMap hΦ hΦf hf oN' hN' g' u, mul_assoc]
  · rw [hself, singularKronecker_eulerClass_eqToHom _ _ hL t₀,
      singularKronecker_eulerClass_uliftIntCoeffMap_intFundamentalClass oB hp u]
    rcases neg_one_pow_eq_or ℤ (n * n) with h' | h' <;> simp [h']

/-- **The intersection number with the core of a tube is the evaluation of its tubular extension.**
Let `Φ` be a tube around `f : B → X` from a closed connected oriented `n`-manifold into a closed
oriented `2n`-manifold, on a bundle with a Thom class `u` with coefficients `ULift ℤ`, such as the
Thom class of an orientation (`TauCeti.VectorBundleOrientation.thomClass`). For a map `g : N → X`
from a closed oriented `n`-manifold, the intersection number `f_*[B]_ℤ · g_*[N]_ℤ` is, up to sign,
the evaluation of the tubular extension of `u` on `g_*[N]`. -/
theorem abs_intersectionPairing_map_intFundamentalClass_eq_abs_evalFundamentalClass
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n}
    (hu : IsThomClass F E (hF ▸ u)) :
    |oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp))
        ((uliftIntHomologyIso (TopCat.of X) n).hom.hom (oN.mapFundamentalClass hN g))| =
      |(oN.evalFundamentalClass hN (ModuleCat.of ℤ (ULift.{0} ℤ)) g
        (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦf
          hf n u)).down| := by
  obtain ⟨ε, hε, hεg, -⟩ :=
    exists_intersectionPairing_map_intFundamentalClass_eq_mul_evalFundamentalClass_and_self_eq_mul
      oX hm hΦ hΦf hf oB hp hF h hu
  rw [hεg g oN hN]
  rcases hε with rfl | rfl <;> simp

/-- **The intersection number with the core of a tube is a sum of local intersection numbers.**
Let `Φ` be a tube around `f : B → X` from a closed connected oriented `n`-manifold into a closed
oriented `2n`-manifold, on a bundle with a Thom class `u` with coefficients `ULift ℤ`. If a map
`g : N → X` from a closed oriented `n`-manifold meets the core `f(B)` in finitely many points, then
the intersection number `f_*[B]_ℤ · g_*[N]_ℤ` is, up to sign, the sum over `z ∈ g⁻¹(f(B))` of the
local evaluations at `z` of the class of `(X, X ∖ f(B))` corresponding to `u`
(`TauCeti.HomologicalOrientation.localEval_tubeCohomologyIso_inv`). These local evaluations of `u`
are the local intersection numbers of `g` with `f` only up to one sign that does not depend on `z`
but is fixed by `u`: whether the shriek map of the tube for the integral image of `u` sends `[X]_ℤ`
to `[B]_ℤ` or to `-[B]_ℤ` (`TauCeti.tubeShriek_intFundamentalClass_eq_or_eq_neg`). -/
theorem abs_intersectionPairing_map_intFundamentalClass_eq_abs_sum_localEval
    (hZ : (g ⁻¹' range f).Finite)
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n}
    (hu : IsThomClass F E (hF ▸ u)) :
    |oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp))
        ((uliftIntHomologyIso (TopCat.of X) n).hom.hom (oN.mapFundamentalClass hN g))| =
      |∑ z ∈ hZ.toFinset, (oN.localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
          hΦf hf n).inv u) g z).down| := by
  rw [abs_intersectionPairing_map_intFundamentalClass_eq_abs_evalFundamentalClass oX hm hΦ hΦf hf
    g oB hp oN hN hF h hu,
    oN.evalFundamentalClass_tubeExtension_eq_sum_localEval _ hΦ hΦf hf g hN hZ u]
  -- `AddEquiv.ulift` is `ULift.down`, as an additive equivalence.
  exact congrArg abs (map_sum (AddEquiv.ulift (α := ℤ)) _ hZ.toFinset)

/-- **One sign bounds the intersection numbers with the core.** In the setting of
`TauCeti.`
`exists_intersectionPairing_map_intFundamentalClass_eq_mul_evalFundamentalClass_and_self_eq_mul`,
there is a sign `ε = ±1`, fixed by the tube and `u`, such that every map `g : N → X` from a closed
oriented `n`-manifold meeting `f(B)` in finitely many points, at each of which the local evaluation
of `u` along `g` is positive, meets `f(B)` in at most `ε (f_*[B]_ℤ · g_*[N]_ℤ)` points. So these
intersection numbers all have the sign `ε`, whichever map `g` is. The same sign gives the
self-intersection of the core, `f_*[B]_ℤ · f_*[B]_ℤ = ε (-1)^(n n) ⟨e(u), [B]⟩`. -/
theorem exists_forall_card_le_mul_intersectionPairing_map_intFundamentalClass_and_self_eq_mul
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n}
    (hu : IsThomClass F E (hF ▸ u)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∀ {N' G' : Type} [TopologicalSpace N'] [T2Space N'] [CompactSpace N']
        [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G'] [ChartedSpace G' N']
        (g' : C(N', X)) (oN' : HomologicalOrientation N' G' n) (hN' : finrank ℝ G' = n)
        (hZ : (g' ⁻¹' range f).Finite),
        (∀ z ∈ g' ⁻¹' range f, 0 < (oN'.localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
          ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E
            hΦ hΦf hf n).inv u) g' z).down) →
        (hZ.toFinset.card : ℤ) ≤
          ε * oX.intersectionPairing hm h
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
              (TopCat.ofHom f) (oB.intFundamentalClass hp))
            ((uliftIntHomologyIso (TopCat.of X) n).hom.hom (oN'.mapFundamentalClass hN' g'))) ∧
      oX.intersectionPairing hm h
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            (TopCat.ofHom f) (oB.intFundamentalClass hp))
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            (TopCat.ofHom f) (oB.intFundamentalClass hp)) =
        ε * ((-1) ^ (n * n) * (oB.evalFundamentalClass hp (ModuleCat.of ℤ (ULift.{0} ℤ))
          (ContinuousMap.id B) (eulerClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) F E n u)).down) := by
  obtain ⟨ε, hε, hεg, hself⟩ :=
    exists_intersectionPairing_map_intFundamentalClass_eq_mul_evalFundamentalClass_and_self_eq_mul
      oX hm hΦ hΦf hf oB hp hF h hu
  refine ⟨ε, hε, fun g' oN' hN' hZ hpos ↦ ?_, hself⟩
  rw [hεg g' oN' hN']
  have hcard := oN'.card_le_evalFundamentalClass_tubeExtension hΦ hΦf hf g' hN' hZ u hpos
  rcases hε with rfl | rfl <;> simpa using hcard

/-- **Positive local evaluations bound the intersection number with the core.** In the setting of
`TauCeti.abs_intersectionPairing_map_intFundamentalClass_eq_abs_sum_localEval`, if the local
evaluation of `u` along `g` at every point of the finite set `g⁻¹(f(B))` is positive, then
`g⁻¹(f(B))` has at most `|f_*[B]_ℤ · g_*[N]_ℤ|` points. The local evaluations of `u` are the local
intersection numbers of `g` with `f` only up to one global sign fixed by `u`, so positivity of the
local intersection numbers is the hypothesis `hpos` for the Thom class compatible with the
orientations, the one of `u` and `-u` whose integral image has shriek map sending `[X]_ℤ` to
`[B]_ℤ` (`TauCeti.exists_isThomClass_tubeShriek_intFundamentalClass_eq`). -/
theorem card_le_abs_intersectionPairing_map_intFundamentalClass (hZ : (g ⁻¹' range f).Finite)
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n}
    (hu : IsThomClass F E (hF ▸ u))
    (hpos : ∀ z ∈ g ⁻¹' range f, 0 < (oN.localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
        hΦf hf n).inv u) g z).down) :
    (hZ.toFinset.card : ℤ) ≤
      |oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp))
        ((uliftIntHomologyIso (TopCat.of X) n).hom.hom (oN.mapFundamentalClass hN g))| := by
  rw [abs_intersectionPairing_map_intFundamentalClass_eq_abs_evalFundamentalClass oX hm hΦ hΦf hf
    g oB hp oN hN hF h hu]
  exact (oN.card_le_evalFundamentalClass_tubeExtension hΦ hΦf hf g hN hZ u hpos).trans
    (le_abs_self _)

/-- **Zero intersection number with positive local evaluations forces disjointness.** In the
setting of `TauCeti.abs_intersectionPairing_map_intFundamentalClass_eq_abs_sum_localEval`, if `g`
meets the core `f(B)` in finitely many points, at each of which the local evaluation of `u` along
`g` is positive, and the intersection number `f_*[B]_ℤ · g_*[N]_ℤ` vanishes, then `g` misses
`f(B)`. As explained at `TauCeti.card_le_abs_intersectionPairing_map_intFundamentalClass`, the
local evaluations of `u` are the local intersection numbers up to one global sign fixed by `u`. -/
theorem disjoint_range_of_intersectionPairing_map_intFundamentalClass_eq_zero
    (hZ : (g ⁻¹' range f).Finite)
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n}
    (hu : IsThomClass F E (hF ▸ u))
    (hpos : ∀ z ∈ g ⁻¹' range f, 0 < (oN.localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
        hΦf hf n).inv u) g z).down)
    (h0 : oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp))
        ((uliftIntHomologyIso (TopCat.of X) n).hom.hom (oN.mapFundamentalClass hN g)) = 0) :
    Disjoint (range g) (range f) := by
  have hcard := card_le_abs_intersectionPairing_map_intFundamentalClass oX hm hΦ hΦf hf g oB hp
    oN hN hF h hZ hu hpos
  rw [h0, abs_zero, Nat.cast_nonpos, Finset.card_eq_zero, Set.Finite.toFinset_eq_empty] at hcard
  exact (Set.preimage_eq_empty_iff.1 hcard).symm

end MiddleDimension

section FourManifold

variable (oB : HomologicalOrientation B EB 2) (hp : finrank ℝ EB = 2)
  (oN : HomologicalOrientation N G 2) (hN : finrank ℝ G = 2) (hF : finrank ℝ F = 2)
  (h : 2 + 2 = m)

/-- **Positive local evaluations bound the intersection number of surfaces.** Let `Φ` be a tube
around `f : B → X` from a closed connected oriented surface into a closed oriented four-manifold,
on a plane bundle with a Thom class `u` with coefficients `ULift ℤ`, and let `x ∈ H₂(X; ℤ)` be the
class `f_*[B]`. If a map `g : N → X` from a closed oriented surface meets the core `f(B)` in
finitely many points, at each of which the local evaluation of `u` along `g` is positive, then it
meets `f(B)` in at most `|x · g_*[N]|` points, for the intersection form of `X`. These local
evaluations are the local intersection numbers of `g` with `f` only up to one global sign fixed by
`u` (see `TauCeti.card_le_abs_intersectionPairing_map_intFundamentalClass`). -/
theorem card_le_abs_intersectionForm_mapFundamentalClass {x : secondHomology X}
    (hx : (uliftIntHomologyIso (TopCat.of X) 2).hom.hom x =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f) (oB.intFundamentalClass hp))
    (hZ : (g ⁻¹' range f).Finite)
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hu : IsThomClass F E (hF ▸ u))
    (hpos : ∀ z ∈ g ⁻¹' range f, 0 < (oN.localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
        hΦf hf 2).inv u) g z).down) :
    (hZ.toFinset.card : ℤ) ≤ |oX.intersectionForm hm h x (oN.mapFundamentalClass hN g)| := by
  rw [HomologicalOrientation.intersectionForm_apply, hx]
  exact card_le_abs_intersectionPairing_map_intFundamentalClass oX hm hΦ hΦf hf g oB hp oN hN hF h
    hZ hu hpos

/-- **One sign bounds the intersection numbers of surfaces with the core and computes its
self-intersection.** In the setting of `TauCeti.card_le_abs_intersectionForm_mapFundamentalClass`,
there is a sign `ε = ±1`, fixed by the tube and `u`, such that every map `g : N → X` from a closed
oriented surface meeting `f(B)` in finitely many points, at each of which the local evaluation of
`u` along `g` is positive, meets `f(B)` in at most `ε (x · g_*[N])` points, and such that
`x · x = ε ⟨e(u), [B]⟩`. So the sign of these intersection numbers is the sign relating the
self-intersection of the core to the Euler number of `u`. -/
theorem exists_forall_card_le_mul_intersectionForm_mapFundamentalClass_and_self_eq_mul
    {x : secondHomology X}
    (hx : (uliftIntHomologyIso (TopCat.of X) 2).hom.hom x =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f) (oB.intFundamentalClass hp))
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hu : IsThomClass F E (hF ▸ u)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∀ {N' G' : Type} [TopologicalSpace N'] [T2Space N'] [CompactSpace N']
        [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G'] [ChartedSpace G' N']
        (g' : C(N', X)) (oN' : HomologicalOrientation N' G' 2) (hN' : finrank ℝ G' = 2)
        (hZ : (g' ⁻¹' range f).Finite),
        (∀ z ∈ g' ⁻¹' range f, 0 < (oN'.localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
          ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E
            hΦ hΦf hf 2).inv u) g' z).down) →
        (hZ.toFinset.card : ℤ) ≤
          ε * oX.intersectionForm hm h x (oN'.mapFundamentalClass hN' g')) ∧
      oX.intersectionForm hm h x x = ε * (oB.evalFundamentalClass hp
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id B)
        (eulerClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E 2
          u)).down := by
  obtain ⟨ε, hε, hεg, hself⟩ :=
    exists_forall_card_le_mul_intersectionPairing_map_intFundamentalClass_and_self_eq_mul oX hm hΦ
      hΦf hf oB hp hF h hu
  refine ⟨ε, hε, fun g' oN' hN' hZ hpos ↦ ?_, ?_⟩
  · rw [HomologicalOrientation.intersectionForm_apply, hx]
    exact hεg g' oN' hN' hZ hpos
  · rw [HomologicalOrientation.intersectionForm_apply, hx, hself]
    norm_num

/-- **Surfaces with zero intersection number and positive local evaluations are disjoint.** In the
setting of `TauCeti.card_le_abs_intersectionForm_mapFundamentalClass`, if
`x · g_*[N] = 0` in the intersection form of `X`, then `g` misses the core `f(B)`. -/
theorem disjoint_range_of_intersectionForm_mapFundamentalClass_eq_zero {x : secondHomology X}
    (hx : (uliftIntHomologyIso (TopCat.of X) 2).hom.hom x =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f) (oB.intFundamentalClass hp))
    (hZ : (g ⁻¹' range f).Finite)
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hu : IsThomClass F E (hF ▸ u))
    (hpos : ∀ z ∈ g ⁻¹' range f, 0 < (oN.localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
        hΦf hf 2).inv u) g z).down)
    (h0 : oX.intersectionForm hm h x (oN.mapFundamentalClass hN g) = 0) :
    Disjoint (range g) (range f) := by
  rw [HomologicalOrientation.intersectionForm_apply, hx] at h0
  exact disjoint_range_of_intersectionPairing_map_intFundamentalClass_eq_zero oX hm hΦ hΦf hf g oB
    hp oN hN hF h hZ hu hpos h0

end FourManifold

section TubeShriek

omit [ConnectedSpace B] in
/-- **Intersection numbers with the core of a compatibly oriented tube.** Let `Φ` be a tube around
`f : B → X` from a closed oriented `(n + 1)`-manifold into a closed oriented `2 (n + 1)`-manifold,
on a bundle oriented by `oE`. If the shriek map of the tube for the integral Thom class of `oE`
sends `[X]_ℤ` to `[B]_ℤ`, then for every map `g : N → X` from a closed oriented
`(n + 1)`-manifold, `f_*[B]_ℤ · g_*[N]_ℤ` is `(-1) ^ ((n + 1) (n + 1))` times the evaluation of the
tubular extension of the Thom class of `oE` on `g_*[N]`. -/
theorem intersectionPairing_map_intFundamentalClass_eq_evalFundamentalClass_of_tubeShriek_eq
    {n : ℕ} (oB : HomologicalOrientation B EB (n + 1)) (hp : finrank ℝ EB = n + 1)
    (oN : HomologicalOrientation N G (n + 1)) (hN : finrank ℝ G = n + 1)
    (oE : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)
    (h : n + 1 + (n + 1) = m)
    (hsh : letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
      tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf (n + 1) (n + 1) m h
        (oE.intThomClass hF) (oX.intFundamentalClass hm) = oB.intFundamentalClass hp) :
    oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp))
        ((uliftIntHomologyIso (TopCat.of X) (n + 1)).hom.hom (oN.mapFundamentalClass hN g)) =
      (-1) ^ ((n + 1) * (n + 1)) *
        (oN.evalFundamentalClass hN (ModuleCat.of ℤ (ULift.{0} ℤ)) g
          (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
            hΦf hf (n + 1) (oE.thomClass hF))).down := by
  refine (intersectionPairing_map_intFundamentalClass_of_tubeShriek_eq oX hm hΦ hΦf hf oB hp h hsh
    ((uliftIntHomologyIso (TopCat.of X) (n + 1)).hom.hom (oN.mapFundamentalClass hN g))).trans
      (congrArg _ ?_)
  rw [oE.intThomClass_def hF]
  exact (singularKronecker_tubeExtension_eqToHom hΦ hΦf hf _ _ (Subsingleton.elim _ _)
    ((thomPair F E).uliftIntCoeffMap (n + 1) (oE.thomClass hF)) _).trans
      (singularKronecker_tubeExtension_uliftIntCoeffMap hΦ hΦf hf oN hN g _)

omit [ConnectedSpace B] in
/-- **Positive local intersection numbers bound the intersection number of surfaces.** Let `Φ` be
a tube around `f : B → X` from a closed oriented surface into a closed oriented four-manifold, on
a plane bundle oriented by `oE`, and let `x ∈ H₂(X; ℤ)` be the class `f_*[B]`. Suppose the shriek
map of the tube for the integral Thom class of `oE` sends `[X]_ℤ` to `[B]_ℤ`, so that the
orientations of `B`, of the bundle and of `X` are compatible. If a map `g : N → X` from a closed
oriented surface meets the core `f(B)` in finitely many points, at each of which the local
evaluation of the Thom class of `oE` along `g` is positive, then it meets `f(B)` in at most
`x · g_*[N]` points. This is `TauCeti.card_le_abs_intersectionForm_mapFundamentalClass` with the
sign of the tube determined. -/
theorem card_le_intersectionForm_mapFundamentalClass_of_tubeShriek_eq
    (oB : HomologicalOrientation B EB 2) (hp : finrank ℝ EB = 2)
    (oN : HomologicalOrientation N G 2) (hN : finrank ℝ G = 2)
    (oE : VectorBundleOrientation F E (Fin 2)) (hF : finrank ℝ F = 2) (h : 2 + 2 = m)
    (hsh : letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
      tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf 2 2 m h
        (oE.intThomClass hF) (oX.intFundamentalClass hm) = oB.intFundamentalClass hp)
    {x : secondHomology X}
    (hx : (uliftIntHomologyIso (TopCat.of X) 2).hom.hom x =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f) (oB.intFundamentalClass hp))
    (hZ : (g ⁻¹' range f).Finite)
    (hpos : ∀ z ∈ g ⁻¹' range f, 0 < (oN.localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
        hΦf hf 2).inv (oE.thomClass hF)) g z).down) :
    (hZ.toFinset.card : ℤ) ≤ oX.intersectionForm hm h x (oN.mapFundamentalClass hN g) := by
  rw [HomologicalOrientation.intersectionForm_apply, hx,
    intersectionPairing_map_intFundamentalClass_eq_evalFundamentalClass_of_tubeShriek_eq oX hm hΦ
      hΦf hf g oB hp oN hN oE hF h hsh]
  simpa using oN.card_le_evalFundamentalClass_tubeExtension hΦ hΦf hf g hN hZ _ hpos

end TubeShriek

end TauCeti
