/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative.Coefficients
public import TauCeti.Topology.VectorBundle.Thom.Homology.Local
public import TauCeti.Topology.VectorBundle.Thom.IntersectionPairing

/-!
# The shriek map of a tube read at one point of its core

Let `Φ : E → X` be a tube around `f : B → X`: an open embedding of the total space of a real vector
bundle of rank `n`, restricting to `f` on the zero section, with closed image `f(B)`. Its shriek map
`i^! : Hₘ(X; K) ⟶ Hₚ(B; K)` (`TauCeti.tubeShriek`), `n + p = m`, restricts a class to
`Hₘ(X, X ∖ f(B))`, reads it in `Hₘ(E, E₀)` by excision and applies the homology Thom map of a class
`u ∈ Hⁿ(E, E₀; K)`. This file shows that `i^!` is local: at a point `b` of the core, the pairings
of the local class of `i^!(z)` in `Hₚ(B, B ∖ {b})` with the classes of `Hᵖ(B, B ∖ {b})` are computed
from the local class of `z` in `Hₘ(X, X ∖ {f b})`.

Let `ℓ ∈ Hᵖ(B, B ∖ {b}; M)` and let `κ = π^* ℓ ⌣ u ∈ Hᵐ(E, E ∖ {0_b}; M)` be the relative cup
product of the pull-back of `ℓ` with `u` (`TopCat.singularRelativeCupPullback`), a local class of
the total space at the zero vector `0_b` over `b`. The tube carries `(E, E ∖ {0_b})` into
`(X, X ∖ {f b})`. If `ζ ∈ Hₘ(E, E ∖ {0_b}; K)` is carried to the local class of `z`, then

`⟨κ, ζ⟩ = (-1)^(n p) ⟨ℓ, i^!(z)_b⟩`

(`TauCeti.singularKronecker_singularRelativeCupPullback_eq_tubeShriek`), where `i^!(z)_b` is the
image of `i^!(z)` in `Hₚ(B, B ∖ {b})`. The proof is the locality of the homology Thom map on the
base (`TauCeti.singularKronecker_singularRelativeCupPullback_eq_homologyThomMap`), together with
excision of local homology at the point `f b` along the open embedding `Φ` into a `T1` space
(`TauCeti.isIso_localHomologyMap_singleton_of_isOpenEmbedding`).

**The sign of the tube.** For a closed connected oriented core and a closed oriented ambient
manifold, the shriek image `i^![X]_ℤ` of the integral fundamental class is `[B]_ℤ` or `-[B]_ℤ`
(`TauCeti.tubeShriek_intFundamentalClass_eq_or_eq_neg`). Which one occurs is read off at a single
point: if `ℓ` pairs to `1` with the local orientation of `B` at `b`, and `κ` pairs to
`(-1)^(n p)` with a local class `ζ` of the total space carried to the local orientation of `X` at
`f b`, then `i^![X]_ℤ = [B]_ℤ`
(`TauCeti.tubeShriek_intFundamentalClass_eq_of_singularKronecker_singularRelativeCupPullback`).
When the tube preserves orientations at `0_b`, for the orientation of the total space that lists a
positive frame of `B` before a positive frame of the fibre and the Thom class of the orientation of
the fibres, `ζ` is the local orientation of the total space and the pairing `⟨κ, ζ⟩` is a product
of pairings of local orientations on the two factors. That computation, which identifies `i^![X]_ℤ`
with `[B]_ℤ` and so fixes the sign in the self-intersection formula
`f_*[B]_ℤ · f_*[B]_ℤ = ⟨e(u), i^![X]_ℤ⟩`
(`TauCeti.intersectionPairing_map_intFundamentalClass_self`), is not made here.

**Thom classes with coefficients `ULift ℤ`.** The Thom class of an orientation of the fibres
(`TauCeti.VectorBundleOrientation.thomClass`) and the local orientations of `B` and `X` have
coefficients `ULift ℤ`, while the shriek map above is taken for the integral image of the Thom
class (`TopPair.uliftIntCoeffMap`), read with the `ℤ`-linear structure of a category of modules.
The criterion holds in the same form with every class read in `ULift ℤ`: if
`ℓ ∈ Hᵖ(B, B ∖ {b}; ULift ℤ)` pairs to `1` with the local orientation of `B` at `b`, the local class
`ζ ∈ Hₘ(E, E ∖ {0_b}; ULift ℤ)` is carried by the tube to the local orientation of `X` at `f b`,
and `κ = π^* ℓ ⌣ u`, along the diagonal and the multiplication of `ULift ℤ`, pairs with `ζ` to
`(-1)^(n p)`, then the shriek map for the integral image of `u` sends `[X]_ℤ` to `[B]_ℤ`
(`TauCeti.tubeShriek_uliftIntCoeffMap_intFundamentalClass_eq_of_singularKronecker`).
The integral relative cup product is the image of the one with coefficients `ULift ℤ`
(`TopCat.uliftIntCoeffMap_singularRelativeCupPullback`), and the Kronecker pairings are read through
`TopPair.singularKronecker_uliftIntCoeffMap_apply`. So the pairing `⟨κ, ζ⟩` that fixes the sign is
a pairing of classes with the coefficients of orientations, where the local orientations of
products are computed (`Orientation.complZeroPairCross_localCohomologyClass`).

## Main results

* `TauCeti.singularKronecker_singularRelativeCupPullback_eq_tubeShriek`: the shriek map of a tube
  at a point of the core, `⟨κ, ζ⟩ = (-1)^(n p) ⟨ℓ, i^!(z)_b⟩`.
* `TauCeti.tubeShriek_intFundamentalClass_eq_of_singularKronecker_singularRelativeCupPullback`:
  the sign of `i^![X]_ℤ = ±[B]_ℤ` is read off at one point of the core.
* `TauCeti.tubeShriek_uliftIntCoeffMap_intFundamentalClass_eq_of_singularKronecker`:
  the same criterion for a Thom class with coefficients `ULift ℤ`, read in `ULift ℤ`.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw-Hill (1966), Chapter 5, Section 7.
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer (1982), §6 (the Thom class of a tube as the Poincaré dual of its core, and its local
  orientation).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Set Module AlgebraicTopology Topology

universe w

namespace TauCeti

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

variable {X : Type w} [TopologicalSpace X] {f : C(B, X)} {Φ : C(TotalSpace F E, X)}

variable {K : Type w} [CommRing K] {M : ModuleCat.{w} K}

/-- **The shriek map of a tube at a point of its core.** Let `Φ : E → X` be a tube around
`f : B → X` with closed image, `b ∈ B`, `u ∈ Hⁿ(E, E₀; K)`, `ℓ ∈ Hᵖ(B, B ∖ {b}; M)` and
`κ = π^* ℓ ⌣ u ∈ Hᵐ(E, E ∖ {0_b}; M)`, `n + p = m`. If the tube carries a local class
`ζ ∈ Hₘ(E, E ∖ {0_b}; K)` to the image of `z ∈ Hₘ(X; K)` in `Hₘ(X, X ∖ {f b}; K)`, then
`⟨κ, ζ⟩ = (-1)^(n p) ⟨ℓ, i^!(z)_b⟩`, where `i^!(z)_b` is the image of the shriek image `i^!(z)` in
`Hₚ(B, B ∖ {b}; K)`. -/
theorem singularKronecker_singularRelativeCupPullback_eq_tubeShriek [T1Space B] [T1Space X]
    (hΦ : IsOpenEmbedding Φ) (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f))
    (b : B) {n p m : ℕ} (h : n + p = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (ℓ : (TopPair.ofSubset (X := TopCat.of B) {b}ᶜ).singularCohomology (ModuleCat.of K K) K M p)
    (z : ((singularHomologyFunctor (ModuleCat.{w} K) m).obj (ModuleCat.of K K)).obj
      (TopCat.of X))
    (ζ : ((TopPair.ofSubset (X := TopCat.of (TotalSpace F E)) {zeroSection F E b}ᶜ).singularHomology
      (ModuleCat.of K K) m : ModuleCat.{w} K))
    (hζ : localHomologyMap (ModuleCat.of K K) Φ (S := {zeroSection F E b}) (T := {f b})
        (fun _ hv ↦ hΦ.injective (hv.trans (hΦf b).symm)) m ζ =
      (TopPair.ofSubset (X := TopCat.of X) {f b}ᶜ).singularHomologyπ (ModuleCat.of K K) m z) :
    (TopPair.ofSubset (X := TopCat.of (TotalSpace F E)) {zeroSection F E b}ᶜ).singularKronecker
        (R := ModuleCat.of K K) (M := M) K m
        (TopCat.singularRelativeCupPullback K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom
          (thomPairProj F E) (𝟙 _) isOpen_compl_singleton (isOpen_zeroSectionCompl F E)
          (compl_singleton_zeroSection_subset_preimage_union F E b) p n m (by omega) ℓ u) ζ =
      ((-1 : ℤ) ^ (n * p)) • (TopPair.ofSubset (X := TopCat.of B) {b}ᶜ).singularKronecker K p ℓ
        ((TopPair.ofSubset (X := TopCat.of B) {b}ᶜ).singularHomologyπ (ModuleCat.of K K) p
          (tubeShriek F E (ModuleCat.of K K) hΦ hΦf hf n p m h u z)) := by
  have hE₀ : zeroSectionCompl F E ⊆ {zeroSection F E b}ᶜ := fun v hv hvb ↦ by
    rw [mem_singleton_iff] at hvb
    exact mem_zeroSectionCompl.1 hv (by rw [hvb]; rfl)
  have hfb : (range f)ᶜ ⊆ {f b}ᶜ := fun _ hx hxb ↦ hx ⟨b, hxb.symm⟩
  have hb : Φ ⁻¹' {f b} ⊆ {zeroSection F E b} := fun _ hv ↦ hΦ.injective (hv.trans (hΦf b).symm)
  -- Excision at the point `f b` along the open embedding `Φ`.
  have := isIso_localHomologyMap_singleton_of_isOpenEmbedding (ModuleCat.of K K) Φ hΦ (hΦf b) hb m
  -- The class of `z` in the Thom pair, read through the tube.
  have := isIso_singularHomologyMap_tubePairMap (ModuleCat.of K K) F E hΦ hΦf hf m
  set zE := inv (TopPair.singularHomologyMap (tubePairMap F E Φ hΦ.injective hΦf)
    (ModuleCat.of K K) m) ((TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularHomologyπ
      (ModuleCat.of K K) m z)
  have hzE : (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularHomologyπ
      (ModuleCat.of K K) m z =
      TopPair.singularHomologyMap (tubePairMap F E Φ hΦ.injective hΦf) (ModuleCat.of K K) m zE :=
    (IsIso.inv_hom_id_apply _ _).symm
  clear_value zE
  -- `ζ` is the local class of `zE` at `0_b`.
  have hζE : ζ = TopPair.singularHomologyMap (TopPair.ofSubsetMap
      (𝟙 (TopCat.of (TotalSpace F E))) hE₀) (ModuleCat.of K K) m zE := by
    refine ((ConcreteCategory.mono_iff_injective_of_preservesPullback
      (localHomologyMap (ModuleCat.of K K) Φ hb m)).1 inferInstance) ?_
    have hj := ConcreteCategory.congr_hom
      (TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetMap_id (R := ModuleCat.of K K)
        (X := TopCat.of X) (S := {f b}ᶜ) (S' := (range f)ᶜ) hfb m) z
    have hcomp : TopPair.ofSubsetMap (𝟙 (TopCat.of (TotalSpace F E))) hE₀ ≫
        TopPair.ofSubsetMap (Y := TopCat.of X) (B' := {f b}ᶜ) (TopCat.ofHom Φ)
          ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 hb)) =
          tubePairMap F E Φ hΦ.injective hΦf ≫ TopPair.ofSubsetMap (𝟙 (TopCat.of X)) hfb := by
      rw [tubePairMap_eq_ofSubsetMap]
      exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    -- `erw`: `hj` starts at the homology of `(TopPair.toSSetPair.obj _).right`, while `z` lives in
    -- that of `TopCat.of X` via `singularHomologyFunctor`; they agree only after unfolding.
    erw [ConcreteCategory.comp_apply] at hj
    refine hζ.trans (hj.symm.trans ?_)
    rw [hzE, localHomologyMap_def, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp, hcomp]
  rw [hζE, tubeShriek_eq_of_singularHomologyπ_eq F E hΦ hΦf hf h u hzE]
  exact singularKronecker_singularRelativeCupPullback_eq_homologyThomMap F E
    isOpen_compl_singleton _ hE₀ h u ℓ zE

section Sign

-- The cohomology of `ModuleCat ℤ` carries two `ℤ`-linear structures, that of a category of modules
-- and that of a preadditive category; the tube and its shriek map use the first.
attribute [local instance 1100] ModuleCat.instLinear

variable {B : Type} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {f : C(B, X)}
  {Φ : C(TotalSpace F E, X)}
  {EX EB : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  [ChartedSpace EX X] [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [ChartedSpace EB B] [T2Space B] [CompactSpace B] [ConnectedSpace B] {n p m : ℕ}

/-- **The sign of a tube is read off at one point of its core.** Let `Φ : E → X` be a tube around
`f : B → X` from a closed connected oriented `p`-manifold into a closed oriented `m`-manifold, and
`u` an integral Thom class of the bundle `E` of rank `n`, `n + p = m`. Let `b ∈ B`, let
`ℓ ∈ Hᵖ(B, B ∖ {b}; ℤ)` pair to `1` with the local orientation of `B` at `b`, and let the local
class `ζ ∈ Hₘ(E, E ∖ {0_b}; ℤ)` be carried by the tube to the local orientation of `X` at `f b`.
If `κ = π^* ℓ ⌣ u` pairs with `ζ` to `(-1)^(n p)`, then the shriek map of the tube sends `[X]_ℤ` to
`[B]_ℤ`, not to `-[B]_ℤ`. -/
theorem tubeShriek_intFundamentalClass_eq_of_singularKronecker_singularRelativeCupPullback
    (oX : HomologicalOrientation X EX m) (hm : finrank ℝ EX = m) (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (hn : finrank ℝ F = n)
    (oB : HomologicalOrientation B EB p) (hp : finrank ℝ EB = p) (h : n + p = m)
    {u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n}
    (hu : IsThomClass F E (hn ▸ u)) (b : B)
    (ℓ : (TopPair.ofSubset (X := TopCat.of B) {b}ᶜ).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) p)
    (hℓ : (TopPair.ofSubset (X := TopCat.of B) {b}ᶜ).singularKronecker ℤ p ℓ
      ((TopPair.ofSubset (X := TopCat.of B) {b}ᶜ).singularHomologyπ (𝟙_ (ModuleCat.{0} ℤ)) p
        (oB.intFundamentalClass hp)) = (1 : ℤ))
    (ζ : ((TopPair.ofSubset (X := TopCat.of (TotalSpace F E)) {zeroSection F E b}ᶜ).singularHomology
      (𝟙_ (ModuleCat.{0} ℤ)) m : ModuleCat.{0} ℤ))
    (hζ : localHomologyMap (𝟙_ (ModuleCat.{0} ℤ)) Φ (S := {zeroSection F E b}) (T := {f b})
        (fun _ hv ↦ hΦ.injective (hv.trans (hΦf b).symm)) m ζ =
      (TopPair.ofSubset (X := TopCat.of X) {f b}ᶜ).singularHomologyπ (𝟙_ (ModuleCat.{0} ℤ)) m
        (oX.intFundamentalClass hm))
    (hκ : (TopPair.ofSubset (X := TopCat.of (TotalSpace F E))
        {zeroSection F E b}ᶜ).singularKronecker (R := 𝟙_ (ModuleCat.{0} ℤ))
        (M := 𝟙_ (ModuleCat.{0} ℤ)) ℤ m
        (TopCat.singularRelativeCupPullback ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
          (ρ_ (𝟙_ (ModuleCat.{0} ℤ))).hom (thomPairProj F E) (𝟙 _) isOpen_compl_singleton
          (isOpen_zeroSectionCompl F E) (compl_singleton_zeroSection_subset_preimage_union F E b)
          p n m
          (by omega) ℓ u) ζ = (-1 : ℤ) ^ (n * p)) :
    tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf n p m h u (oX.intFundamentalClass hm) =
      oB.intFundamentalClass hp := by
  have key := singularKronecker_singularRelativeCupPullback_eq_tubeShriek (K := ℤ)
    (M := 𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf b h u ℓ (oX.intFundamentalClass hm) ζ hζ
  rcases tubeShriek_intFundamentalClass_eq_or_eq_neg oX hm hΦ hΦf hf hn oB hp h hu with h1 | h1
  · exact h1
  · exfalso
    -- `erw`: `key` has coefficients `ModuleCat.of ℤ ℤ`, which `h1`, `hℓ` and `hκ` write as the
    -- monoidal unit `𝟙_ (ModuleCat ℤ)`; the two agree only after unfolding the unit.
    erw [h1, map_neg, map_neg, hℓ, hκ] at key
    -- `(-1)^(n p) = -(-1)^(n p)` would make the unit `(-1)^(n p)` zero.
    rw [smul_neg, smul_eq_mul, mul_one, self_eq_neg] at key
    exact pow_ne_zero (M₀ := ℤ) _ (by norm_num) key

end Sign

section ULiftSign

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {f : C(B, X)}
  {Φ : C(TotalSpace F E, X)}
  {EX EB : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  [ChartedSpace EX X] [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [ChartedSpace EB B] [T2Space B] [CompactSpace B] [ConnectedSpace B] {n p m : ℕ}

/-- The local class at `x` of the integral fundamental class of a homological orientation is the
local orientation at `x`, read with chain coefficients `ℤ`. -/
private lemma singularHomologyπ_intFundamentalClass {M G : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G M] {k : ℕ}
    (o : HomologicalOrientation M G k) (hk : finrank ℝ G = k) (x : M) :
    (TopPair.ofSubset (X := TopCat.of M) {x}ᶜ).singularHomologyπ (𝟙_ (ModuleCat.{0} ℤ)) k
        (o.intFundamentalClass hk) =
      (TopPair.ofSubset (X := TopCat.of M) {x}ᶜ).singularHomologyCoefficientMap uliftIntIso.hom k
        (o x).val := by
  refine (singularHomologyToLocalHomology_eq_singularHomologyπ (𝟙_ (ModuleCat.{0} ℤ)) x
    (o.intFundamentalClass hk)).symm.trans ?_
  rw [HomologicalOrientation.intFundamentalClass_def]
  -- `erw`: the change of coefficients is stated with `singularHomologyFunctor`, and the class it
  -- is applied to with `SSet.homology`, which agree only after unfolding.
  erw [singularHomologyToLocalHomology_singularHomologyFunctor_map]
  rw [HomologicalOrientation.singularHomologyToLocalHomology_fundamentalClass]

/-- Reading a relative class with coefficients `ULift ℤ` in `ℤ` and back gives the class itself. -/
private lemma singularHomologyCoefficientMap_uliftIntIso_inv_hom (P : TopPair.{0}) (k : ℕ)
    (z : (P.singularHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) k : ModuleCat.{0} ℤ)) :
    P.singularHomologyCoefficientMap uliftIntIso.inv k
        (P.singularHomologyCoefficientMap uliftIntIso.hom k z) = z := by
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyCoefficientMap_comp,
    Iso.hom_inv_id, TopPair.singularHomologyCoefficientMap_id]
  rfl

/-- The Kronecker map of relative singular cohomology does not depend on how the `ℤ`-linear
structure of `ModuleCat ℤ` is presented. -/
private lemma singularKronecker_eqToHom_pair (L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ)) (h : L₁ = L₂)
    (P : TopPair.{0}) (k : ℕ)
    (a : @TopPair.singularCohomology _ _ _ _ P (𝟙_ (ModuleCat.{0} ℤ)) ℤ _ L₁
      (𝟙_ (ModuleCat.{0} ℤ)) k) :
    @TopPair.singularKronecker _ _ _ _ (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) P ℤ _ L₂ k
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopPair.singularCohomology _ _ _ _ P (𝟙_ (ModuleCat.{0} ℤ)) ℤ _ L
            (𝟙_ (ModuleCat.{0} ℤ)) k) h) a) =
      @TopPair.singularKronecker _ _ _ _ (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) P ℤ _ L₁ k
        a := by
  subst h
  simp

/-- The Kronecker pairing of a relative cup product of pulled-back integral classes does not depend
on how the `ℤ`-linear structure of `ModuleCat ℤ` is presented. -/
private lemma singularKronecker_singularRelativeCupPullback_eqToHom
    {Y₁ Y₂ W : TopCat.{0}} (f₁ : W ⟶ Y₁) (f₂ : W ⟶ Y₂)
    {A₁ : Set Y₁} {A₂ : Set Y₂} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) {Z : Set W}
    (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) (p q k : ℕ) (h : p + q = k)
    (a : (TopPair.ofSubset A₁).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) p)
    (c : (TopPair.ofSubset A₂).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) q)
    (z : ((TopPair.ofSubset Z).singularHomology (𝟙_ (ModuleCat.{0} ℤ)) k : ModuleCat.{0} ℤ))
    (L : Linear ℤ (ModuleCat.{0} ℤ)) (mL : letI := L; MonoidalLinear ℤ (ModuleCat.{0} ℤ))
    (hL : Linear.preadditiveIntLinear = L) :
    (letI := L; letI := mL; (TopPair.ofSubset Z).singularKronecker ℤ k
      (TopCat.singularRelativeCupPullback ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
        (ρ_ (𝟙_ (ModuleCat.{0} ℤ))).hom f₁ f₂ hA₁ hA₂ hZ p q k h
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦ letI := L;
          (TopPair.ofSubset A₁).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
            (𝟙_ (ModuleCat.{0} ℤ)) p) hL) a)
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦ letI := L;
          (TopPair.ofSubset A₂).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
            (𝟙_ (ModuleCat.{0} ℤ)) q) hL) c)) z) =
      (letI : Linear ℤ (ModuleCat.{0} ℤ) := Linear.preadditiveIntLinear;
        letI := MonoidalPreadditive.monoidalLinearInt (C := ModuleCat.{0} ℤ);
        (TopPair.ofSubset Z).singularKronecker ℤ k
          (TopCat.singularRelativeCupPullback ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
            (ρ_ (𝟙_ (ModuleCat.{0} ℤ))).hom f₁ f₂ hA₁ hA₂ hZ p q k h a c) z) := by
  subst hL
  simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]

/-- **The sign of a tube read with coefficients `ULift ℤ`.** In the setting of
`TauCeti.tubeShriek_intFundamentalClass_eq_of_singularKronecker_singularRelativeCupPullback`, let
`u` be a Thom class with chain coefficients and values `ULift ℤ`, such as the Thom class of an
orientation (`TauCeti.VectorBundleOrientation.thomClass`). Let `ℓ ∈ Hᵖ(B, B ∖ {b}; ULift ℤ)` pair to
`1` with the local orientation of `B` at `b`, and let `ζ ∈ Hₘ(E, E ∖ {0_b}; ULift ℤ)` be carried
by the tube to the local orientation of `X` at `f b`. If `κ = π^* ℓ ⌣ u`, along the diagonal and
the multiplication of `ULift ℤ`, pairs with `ζ` to `(-1)^(n p)`, then the shriek map of the tube
for the integral image of `u` sends `[X]_ℤ` to `[B]_ℤ`. -/
theorem tubeShriek_uliftIntCoeffMap_intFundamentalClass_eq_of_singularKronecker
    (oX : HomologicalOrientation X EX m) (hm : finrank ℝ EX = m) (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (hn : finrank ℝ F = n)
    (oB : HomologicalOrientation B EB p) (hp : finrank ℝ EB = p) (h : n + p = m)
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n}
    (hu : IsThomClass F E (hn ▸ u)) (b : B)
    (ℓ : (TopPair.ofSubset (X := TopCat.of B) {b}ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) p)
    (hℓ : ((TopPair.ofSubset (X := TopCat.of B) {b}ᶜ).singularKronecker ℤ p ℓ (oB b).val).down = 1)
    (ζ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({zeroSection F E b} : Set (TotalSpace F E)) m)
    (hζ : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) Φ (S := {zeroSection F E b})
        (T := {f b}) (fun _ hv ↦ hΦ.injective (hv.trans (hΦf b).symm)) m ζ = (oX (f b)).val)
    (hκ : ((TopPair.ofSubset (X := TopCat.of (TotalSpace F E))
        {zeroSection F E b}ᶜ).singularKronecker ℤ m
        (TopCat.singularRelativeCupPullback ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
          (ModuleCat.uliftTensorSelfIso ℤ).hom (thomPairProj F E) (𝟙 _) isOpen_compl_singleton
          (isOpen_zeroSectionCompl F E) (compl_singleton_zeroSection_subset_preimage_union F E b)
          p n m (by omega) ℓ u) ζ).down = (-1) ^ (n * p)) :
    tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf n p m h
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦ letI := L;
          (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          ((thomPair F E).uliftIntCoeffMap n u))
        (oX.intFundamentalClass hm) =
      oB.intFundamentalClass hp := by
  have hL : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear :=
    Subsingleton.elim _ _
  have ht := isThomClass_eqToHom _ _ hL hn _
    (IsThomClass.uliftIntCoeffMap (B := B) (F := F) (E := E) hn hu)
  refine tubeShriek_intFundamentalClass_eq_of_singularKronecker_singularRelativeCupPullback oX hm
    hΦ hΦf hf hn oB hp h ht b
    (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦ letI := L;
      (TopPair.ofSubset (X := TopCat.of B) {b}ᶜ).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) p) hL)
      ((TopPair.ofSubset (X := TopCat.of B) {b}ᶜ).uliftIntCoeffMap p ℓ)) ?_
    ((TopPair.ofSubset (X := TopCat.of (TotalSpace F E)) {zeroSection F E b}ᶜ
      ).singularHomologyCoefficientMap uliftIntIso.hom m ζ) ?_ ?_
  · -- `hℓ`: read the integral pairing in `ULift ℤ`.
    erw [singularKronecker_eqToHom_pair _ _ hL]
    rw [TopPair.singularKronecker_uliftIntCoeffMap_apply, singularHomologyπ_intFundamentalClass,
      singularHomologyCoefficientMap_uliftIntIso_inv_hom, hℓ]
  · -- `hζ`: the tube carries the local class of `ζ` to the local orientation of `X`.
    rw [singularHomologyπ_intFundamentalClass, ← hζ]
    -- `erw`: the maps of local homology are stated for the coefficients of `localHomology`, which
    -- the goal reaches through `TopPair.singularHomology`; they agree after unfolding.
    erw [localHomologyMap_def, localHomologyMap_def]
    exact (ConcreteCategory.congr_hom
      (TopPair.singularHomologyMap_singularHomologyCoefficientMap uliftIntIso.hom _ m) ζ).symm
  · -- `hκ`: read the integral relative cup product in `ULift ℤ`.
    erw [singularKronecker_singularRelativeCupPullback_eqToHom (L := ModuleCat.instLinear)
      (mL := inferInstance) (hL := hL)]
    rw [← TopCat.uliftIntCoeffMap_singularRelativeCupPullback,
      TopPair.singularKronecker_uliftIntCoeffMap_apply,
      singularHomologyCoefficientMap_uliftIntIso_inv_hom, hκ]

end ULiftSign

end TauCeti
