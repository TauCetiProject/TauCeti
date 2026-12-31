/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative.Restrict
public import TauCeti.Topology.VectorBundle.Thom.Homology

/-!
# The homology Thom map read near a point of the base

Let `E → B` be a real vector bundle of rank `n` with Thom pair `(E, E₀)`, let `u ∈ Hⁿ(E, E₀; K)`
and let `Φ_u : Hₘ(E, E₀; K) ⟶ Hₚ(B; K)`, `x ↦ π_*(x ⌢ u)`, be its homology Thom map
(`TauCeti.homologyThomMap`), `n + p = m`. For an open set `S ⊆ B`, a class `ℓ ∈ Hᵖ(B, S; M)`
pulls back to `E` relative to `π⁻¹(S)`, and its relative cup product with `u`

`κ = π^* ℓ ⌣ u ∈ Hᵐ(E, Z; M)`

(`TopCat.singularRelativeCupPullback`) is defined relative to any `Z ⊆ π⁻¹(S) ∪ E₀`. This file
proves that `κ` computes `Φ_u` against `ℓ`: for every `x ∈ Hₘ(E, E₀; K)` with image `x_Z` in
`Hₘ(E, Z; K)`, when `E₀ ⊆ Z`,

`⟨κ, x_Z⟩ = (-1)^(n p) ⟨ℓ, Φ_u(x)_S⟩`,

where `Φ_u(x)_S` is the image of `Φ_u(x)` in `Hₚ(B, S; K)`
(`TauCeti.singularKronecker_singularRelativeCupPullback_eq_homologyThomMap`).

The main case is `S = B ∖ {b}` and `Z = E ∖ {0_b}`, the complement of the zero vector over `b`
(`TauCeti.compl_singleton_zeroSection_subset_preimage_union`). Then `Hₚ(B, B ∖ {b})` and
`Hₘ(E, E ∖ {0_b})` are local homology groups, and the formula says that the pairings of the local
class of `Φ_u(x)` at `b` with the classes `ℓ ∈ Hᵖ(B, B ∖ {b})` are determined by the local class of
`x` at `0_b` alone: the homology Thom map is local on the base. For a closed connected oriented
base, `Φ_u(x)` is a multiple `c [B]` of the fundamental class, and a single local pairing at one
point `b` gives `c`. This is how the sign of the shriek map of a tube around a closed submanifold
is read off from the orientations at one point of the submanifold.

The proof restricts `κ` to `(E, E₀)`, where it is the cup product `π^* ℓ' ⌣ u` of the image
`ℓ' ∈ Hᵖ(B)` of `ℓ` with `u`
(`TopCat.singularCohomologyMap_singularRelativeCupPullback_eq_singularCup`), that is the Thom map
of `ℓ'` (`TauCeti.thomMap`), the transpose of `Φ_u` up to the sign `(-1)^(n p)`
(`TauCeti.homologyThomMap_comp_singularKronecker`).

## Main results

* `TauCeti.singularKronecker_singularRelativeCupPullback_eq_homologyThomMap`:
  `⟨π^* ℓ ⌣ u, x_Z⟩ = (-1)^(n p) ⟨ℓ, Φ_u(x)_S⟩`.
* `TauCeti.compl_singleton_zeroSection_subset_preimage_union`: the pair `(E, E ∖ {0_b})` satisfies
  the hypothesis `Z ⊆ π⁻¹(B ∖ {b}) ∪ E₀` of the main case.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw-Hill (1966), Chapter 5, Section 7.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2 (relative cup products) and Section 4.D (the Thom isomorphism).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Set AlgebraicTopology

universe w

namespace TauCeti

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {K : Type w} [CommRing K] {M : ModuleCat.{w} K}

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

/-- **The homology Thom map against a relative class of the base.** Let `u ∈ Hⁿ(E, E₀; K)`, let
`S ⊆ B` be open and `ℓ ∈ Hᵖ(B, S; M)`, and let `Z` be a set of vectors with
`E₀ ⊆ Z ⊆ π⁻¹(S) ∪ E₀`. The relative cup product `κ = π^* ℓ ⌣ u ∈ Hᵐ(E, Z; M)` pairs with the
image in `Hₘ(E, Z; K)` of `x ∈ Hₘ(E, E₀; K)` as `(-1)^(n p)` times `ℓ` with the image in
`Hₚ(B, S; K)` of the homology Thom image `Φ_u(x) = π_*(x ⌢ u)`. -/
theorem singularKronecker_singularRelativeCupPullback_eq_homologyThomMap {S : Set B} (hS : IsOpen S)
    {Z : Set (TotalSpace F E)}
    (hZ : Z ⊆ thomPairProj F E ⁻¹' S ∪ (𝟙 (thomPair F E).fst) ⁻¹' zeroSectionCompl F E)
    (hEZ : zeroSectionCompl F E ⊆ Z) {n p m : ℕ} (h : n + p = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (ℓ : (TopPair.ofSubset (X := TopCat.of B) S).singularCohomology (ModuleCat.of K K) K M p)
    (x : ((thomPair F E).singularHomology (ModuleCat.of K K) m : ModuleCat.{w} K)) :
    (TopPair.ofSubset (X := TopCat.of (TotalSpace F E)) Z).singularKronecker
        (R := ModuleCat.of K K) (M := M) K m
        (TopCat.singularRelativeCupPullback K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom
          (thomPairProj F E) (𝟙 _) hS (isOpen_zeroSectionCompl ℝ F E) hZ p n m (by omega) ℓ u)
        (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of (TotalSpace F E))) hEZ)
          (ModuleCat.of K K) m x) =
      ((-1 : ℤ) ^ (n * p)) • (TopPair.ofSubset (X := TopCat.of B) S).singularKronecker K p ℓ
        ((TopPair.ofSubset (X := TopCat.of B) S).singularHomologyπ (ModuleCat.of K K) p
          (homologyThomMap F E (ModuleCat.of K K) n p m h u x)) := by
  -- Restricted to `(E, E₀)`, `κ` is the Thom map of the image `ℓ'` of `ℓ` in `Hᵖ(B)`.
  have hid : TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (thomPair F E).fst)
      (fun _ hv ↦ hv : MapsTo (𝟙 (thomPair F E).fst) (zeroSectionCompl F E)
        (zeroSectionCompl F E))) n u = u :=
    (congrArg (fun f ↦ TopPair.singularCohomologyMap f n u) (TopPair.ofSubsetMap_id _)).trans
      (by rw [TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply])
  have hκ : TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of (TotalSpace F E)))
        hEZ) m (TopCat.singularRelativeCupPullback K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom
          (thomPairProj F E) (𝟙 _) hS (isOpen_zeroSectionCompl ℝ F E) hZ p n m (by omega) ℓ u) =
      thomMap F E M n p m (by omega) u
        ((TopPair.ofSubset (X := TopCat.of B) S).singularCohomologyπ (ModuleCat.of K K) K M p
          ℓ) := by
    refine (TopCat.singularCohomologyMap_singularRelativeCupPullback_eq_singularCup K _ _
      (thomPairProj F E) (𝟙 _) hS (isOpen_zeroSectionCompl ℝ F E) hZ (Z' := zeroSectionCompl F E)
      (fun _ hv ↦ hv) hEZ p n m _ ℓ u).trans ?_
    rw [hid, thomMap_apply]
    -- `thomPair F E` is the abbreviation `TopPair.ofSubset (zeroSectionCompl F E)`.
    rfl
  -- The Thom map is the transpose of the homology Thom map, up to the sign `(-1)^(n p)`.
  have hT := congrArg (fun φ ↦ φ.hom x) (homologyThomMap_comp_singularKronecker F E (M := M) h u
    ((TopPair.ofSubset (X := TopCat.of B) S).singularCohomologyπ (ModuleCat.of K K) K M p ℓ))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zsmul,
    LinearMap.smul_apply] at hT
  have hπ := TopPair.singularKronecker_singularCohomologyπ_apply
    (TopPair.ofSubset (X := TopCat.of B) S) K p ℓ
    (homologyThomMap F E (ModuleCat.of K K) n p m h u x)
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularKronecker_naturality]
  -- `erw`: in the goal `hEZ : zeroSectionCompl F E ⊆ Z` is used as a `MapsTo` along `𝟙`, which
  -- defeats the motive check of `rw` for `hκ`, and `hT` reads the pairing on `B` through
  -- `ModuleCat.Hom.hom` and `TopCat.of B` where the goal has `ConcreteCategory.hom` and
  -- `TopPair.fst`.
  erw [hκ, ← hπ, hT]
  rw [smul_smul, ← mul_pow]
  norm_num

end TauCeti
