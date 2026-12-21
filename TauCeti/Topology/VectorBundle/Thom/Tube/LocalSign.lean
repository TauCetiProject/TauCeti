/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Thom.Homology.Local
public import TauCeti.Topology.VectorBundle.Thom.IntersectionPairing

/-!
# The shriek map of a tube read at one point of its core

Let `Φ : E → X` be a tube around `f : B → X`: an open embedding of the total space of a real vector
bundle of rank `n`, restricting to `f` on the zero section, with closed image `f(B)`. Its shriek map
`i^! : Hₘ(X; K) ⟶ Hₚ(B; K)` (`TauCeti.tubeShriek`), `n + p = m`, restricts a class to
`Hₘ(X, X ∖ f(B))`, reads it in `Hₘ(E, E₀)` by excision and applies the homology Thom map of a class
`u ∈ Hⁿ(E, E₀; K)`. This file shows that `i^!` is local: at a point `b` of the core, the local class
of `i^!(z)` in `Hₚ(B, B ∖ {b})` is computed from the local class of `z` in `Hₘ(X, X ∖ {f b})`.

Let `ℓ ∈ Hᵖ(B, B ∖ {b}; M)` and let `κ = π^* ℓ ⌣ u ∈ Hᵐ(E, E ∖ {0_b}; M)` be the relative cup
product of the pull-back of `ℓ` with `u` (`TopCat.singularRelativeCupPullback`), a local class of
the total space at the zero vector `0_b` over `b`. The tube carries `(E, E ∖ {0_b})` into
`(X, X ∖ {f b})`. If `ζ ∈ Hₘ(E, E ∖ {0_b}; K)` is carried to the local class of `z`, then

`⟨κ, ζ⟩ = (-1)^(n p) ⟨ℓ, i^!(z)_b⟩`

(`TauCeti.singularKronecker_singularRelativeCupPullback_eq_tubeShriek`), where `i^!(z)_b` is the
image of `i^!(z)` in `Hₚ(B, B ∖ {b})`. The proof is the locality of the homology Thom map on the
base (`TauCeti.singularKronecker_singularRelativeCupPullback_eq_homologyThomMap`), together with
excision at the point `f b` along the open embedding `Φ` into a Hausdorff space
(`TopCat.isIso_singularCohomologyMap_ofSubsetMap_compl_singleton`).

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

## Main results

* `TauCeti.singularKronecker_singularRelativeCupPullback_eq_tubeShriek`: the shriek map of a tube
  at a point of the core, `⟨κ, ζ⟩ = (-1)^(n p) ⟨ℓ, i^!(z)_b⟩`.
* `TauCeti.tubeShriek_intFundamentalClass_eq_of_singularKronecker_singularRelativeCupPullback`:
  the sign of `i^![X]_ℤ = ±[B]_ℤ` is read off at one point of the core.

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

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

omit [NormedSpace ℝ F] [∀ b, Module ℝ (E b)] [VectorBundle ℝ F E] in
/-- A vector other than the zero vector `0_b` over `b` lies over another point or is nonzero. -/
theorem compl_singleton_zeroSection_subset_preimage_union (b : B) :
    {zeroSection F E b}ᶜ ⊆
      thomPairProj F E ⁻¹' {b}ᶜ ∪ (𝟙 (thomPair F E).fst) ⁻¹' zeroSectionCompl F E := by
  rintro ⟨x, v⟩ hv
  by_contra hcon
  simp only [mem_union, mem_preimage, mem_compl_iff, mem_singleton_iff, not_or, not_not] at hcon
  obtain ⟨rfl, h0⟩ := hcon
  rw [mem_zeroSectionCompl, not_not] at h0
  exact hv (by rw [mem_singleton_iff, thomPairProj_apply]; exact congrArg (TotalSpace.mk x) h0)

variable {F E} {X : Type w} [TopologicalSpace X] {f : C(B, X)} {Φ : C(TotalSpace F E, X)}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] in
/-- A tube carries the vectors other than the zero vector `0_b` off the point `f b`. -/
theorem mapsTo_compl_singleton_zeroSection (hΦ : Function.Injective Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (b : B) :
    MapsTo (TopCat.ofHom Φ : TopCat.of (TotalSpace F E) ⟶ TopCat.of X) {zeroSection F E b}ᶜ
      {f b}ᶜ :=
  fun _ hv h ↦ hv (hΦ (h.trans (hΦf b).symm))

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
    (hζ : TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom Φ)
        (mapsTo_compl_singleton_zeroSection hΦ.injective hΦf b)) (ModuleCat.of K K) m ζ =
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
  -- Excision at the point `f b` along the open embedding `Φ`.
  have : IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom Φ)
      (mapsTo_compl_singleton_zeroSection hΦ.injective hΦf b)) (ModuleCat.of K K) m) := by
    refine TopPair.isIso_singularHomologyMap_ofSubsetMap_of_isOpenEmbedding (ModuleCat.of K K)
      (f := TopCat.ofHom Φ) hΦ _ ?_ isOpen_compl_singleton ?_ m
    · intro v hv hvb
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff] at hv hvb
      exact hv (by rw [hvb]; exact hΦf b)
    · rw [compl_compl, singleton_subset_iff]
      exact ⟨_, hΦf b⟩
  -- The class of `z` in the Thom pair, read through the tube.
  have := isIso_singularHomologyMap_tubePairMap (ModuleCat.of K K) F E hΦ hΦf hf m
  set zE := inv (TopPair.singularHomologyMap (tubePairMap F E Φ hΦ.injective hΦf)
    (ModuleCat.of K K) m) ((TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularHomologyπ
      (ModuleCat.of K K) m z)
  have hzE : (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularHomologyπ
      (ModuleCat.of K K) m z =
      TopPair.singularHomologyMap (tubePairMap F E Φ hΦ.injective hΦf) (ModuleCat.of K K) m zE :=
    by rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id]; rfl
  clear_value zE
  -- `ζ` is the local class of `zE` at `0_b`.
  have hζE : ζ = TopPair.singularHomologyMap (TopPair.ofSubsetMap
      (𝟙 (TopCat.of (TotalSpace F E))) hE₀) (ModuleCat.of K K) m zE := by
    refine ((ConcreteCategory.mono_iff_injective_of_preservesPullback
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom Φ)
        (mapsTo_compl_singleton_zeroSection hΦ.injective hΦf b)) (ModuleCat.of K K) m)).1
          inferInstance) ?_
    have hj := ConcreteCategory.congr_hom
      (TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetMap_id (R := ModuleCat.of K K)
        (X := TopCat.of X) (S := {f b}ᶜ) (S' := (range f)ᶜ) hfb m) z
    have hcomp : TopPair.ofSubsetMap (𝟙 (TopCat.of (TotalSpace F E))) hE₀ ≫
        TopPair.ofSubsetMap (TopCat.ofHom Φ)
          (mapsTo_compl_singleton_zeroSection hΦ.injective hΦf b) =
          tubePairMap F E Φ hΦ.injective hΦf ≫ TopPair.ofSubsetMap (𝟙 (TopCat.of X)) hfb := by
      rw [tubePairMap_eq_ofSubsetMap]
      exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    erw [ConcreteCategory.comp_apply] at hj
    refine hζ.trans (hj.symm.trans ?_)
    rw [hzE, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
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
    (hζ : TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom Φ)
        (mapsTo_compl_singleton_zeroSection hΦ.injective hΦf b)) (𝟙_ (ModuleCat.{0} ℤ)) m ζ =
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
    erw [h1, map_neg, map_neg, hℓ, hκ] at key
    -- `(-1)^(n p) = -(-1)^(n p)` would make the unit `(-1)^(n p)` zero.
    rw [smul_neg, smul_eq_mul, mul_one, self_eq_neg] at key
    exact pow_ne_zero (M₀ := ℤ) _ (by norm_num) key

end Sign

end TauCeti
