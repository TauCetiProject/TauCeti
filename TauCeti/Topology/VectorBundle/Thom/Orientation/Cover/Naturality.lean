/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Descent
public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Fiberwise

/-!
# Naturality of the Thom isomorphism with orientation-twisted coefficients

Let `E → B` and `E' → B` be real vector bundles with model fibre `F` of dimension `r`, and let
`φ b : E'_b ≃ E_b` be a fibrewise isomorphism whose total-space map is continuous, with map of Thom
pairs `Φ : (E', E'₀) ⟶ (E, E₀)` (`TauCeti.thomPairMapOfFiberwise`) and isomorphism
`o(E) ≅ o(E')` of orientation local systems
(`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`). Over every commutative ring
`k`, `ℤ` included, and with no orientation of either bundle, the Thom isomorphism
`Hₚ₊ᵣ(E, E₀; k) ≅ Hₚ(B; o(E) ⊗ k)` descended from the orientation double cover
(`TauCeti.VectorBundleOrientationCover.thomPairSingularHomologyIsoTwistedHomology`) is natural
along `φ`: the square

```
Hₚ₊ᵣ(E', E'₀; k) ──Φ_*──▶ Hₚ₊ᵣ(E, E₀; k)
      │                          │
      ▼                          ▼
Hₚ(B; o(E') ⊗ k) ──────────▶ Hₚ(B; o(E) ⊗ k)
```

commutes, the bottom map being the change of coefficients along `o(E') ≅ o(E)`. The Thom cocycles
used for `E` and for `E'` must correspond: the cocycle of the orientation cover of `E'` is the
pull-back of that of `E` along the lift `Ψ` of `φ` to the Thom pairs of the orientation covers
(`TauCeti.VectorBundleOrientationCover.coverThomPairMapOfFiberwise`), and the twisted classes of
`(E, E₀)` and of `(E', E'₀)` correspond under `Φ`. The Thom classes with coefficients in the
orientation systems (`TauCeti.twistedThomClass`) always correspond, so the Thom isomorphisms they
define are natural for every fibrewise isomorphism.

When the inverses `(φ b)⁻¹ : E_b ≃ E'_b` also have a continuous total-space map, their map of Thom
pairs inverts `Φ` (`TauCeti.thomPairIsoOfFiberwise`), and the bottom map of the square is the change
of coefficients along the isomorphism `o(E') ≅ o(E)` induced by these inverses. This is the form in
which isomorphisms of orientation local systems defined from inverses enter, such as the
identification of the orientation systems of the negative normal bundles of Morse–Bott submanifolds
along a diffeomorphism
(`IsNondegenerateCriticalSubmanifold.negativeNormalSpaceSignLocalSystemIsoOfComp`, in the namespace
`TauCeti.SmoothEmbedding`).

The chain-level statement compares the chain maps `thomPairTwistedChainMap` from which these
isomorphisms are built. Each is the descent through tensor coinvariants of the equivariant cap
product with a deck-negated cocycle (`TopPair.coinvariantsTwistedChainMap`), between two
identifications of local systems. The lift `Ψ` is equivariant for the deck involutions, so the
equivariant cap products commute with the pushforwards along `Ψ` and along the induced map of
orientation covers (`TopPair.singularChainsRepMap_comp_singularChainsRepCap`), and so do their
descents (`TopPair.coinvariantsTwistedChainMap_naturality`). On the source, the identification of
the local system of the trivial representation with the constant system is natural in the cover
(`IsQuotientCoveringMap.associatedLocalSystemTrivialIso_hom_naturality_over`); on the target, the
identification of the local system of the sign representation with the orientation system is
natural in the bundle
(`TauCeti.VectorBundleOrientationCover.associatedLocalSystemSignIso_hom_naturality_of_fiberwise`).

This is the naturality needed to compare the identifications of the relative homology across a
Morse–Bott critical level with the twisted homology of the critical submanifolds made from two
choices of data, whose negative normal bundles are identified by a fibrewise isomorphism.

## Main results

In the namespace `TauCeti.VectorBundleOrientationCover`:

* `isSemiInvariantCocycle_cyclesMap_coverThomPairMapOfFiberwise`: the lift `Ψ` pulls deck-negated
  cocycles back to deck-negated cocycles.
* `isThomClass_homologyπ_cyclesMap_coverThomPairMapOfFiberwise`,
  `isThomClass_thomPairSignCohomologyMap_twistedCohomologyMap_thomPairMapOfFiberwise`: the
  pull-backs along `Ψ` of Thom cocycles, and along `Φ` of twisted classes whose lift is a Thom
  class, are again of this kind; they supply the Thom hypotheses on `E'` of the naturality
  statements below.
* `thomPairTwistedChainMap_thomPairMapOfFiberwise`: naturality of the chain-level Thom map
  `C(E, E₀; k) ⟶ C(B; o(E) ⊗ k)[r]`.
* `thomPairSingularHomologyIsoTwistedHomology_thomPairMapOfFiberwise`: naturality of the Thom
  isomorphism of a deck-negated Thom cocycle of the orientation cover.
* `isThomClass_thomPairSignCohomologyMap_twistedCohomologyMap_thomPairMapOfFiberwise`: the
  pull-back along `Φ` of a twisted class whose lift is a Thom class again has a Thom class as its
  lift.
* `thomPairSingularHomologyIsoTwistedHomologyOfClass_thomPairMapOfFiberwise`: naturality of the
  Thom isomorphism of a twisted class whose lift is a Thom class.
* `thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_thomPairMapOfFiberwise`:
  naturality of the Thom isomorphism of the Thom class with coefficients in the orientation system.
* `thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_thomPairIsoOfFiberwise`:
  the same square for the isomorphism of Thom pairs `TauCeti.thomPairIsoOfFiberwise`, when the
  inverses `(φ b)⁻¹` have a continuous total-space map, with the change of coefficients along the
  isomorphism `o(E') ≅ o(E)` that these inverses induce.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (the Thom isomorphism and bundle maps) and §12 (the orientation double
  cover and twisted coefficients).
* E. H. Spanier, *Algebraic Topology*, McGraw-Hill (1966), Chapter 5, Section 7 (the Thom
  isomorphism with local coefficients).
* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer (1982), Sections II.4 and III.1.
-/

public section

noncomputable section

open Bundle CategoryTheory Module MonoidalCategory TauCeti.LocalCoefficientSystem

namespace TauCeti.VectorBundleOrientationCover

universe w

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E E' : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  [TopologicalSpace (TotalSpace F E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F E'] [VectorBundle ℝ F E']
  {ι : Type} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F) {φ : ∀ b, E' b ≃L[ℝ] E b}
  (hφ : Continuous fun v : TotalSpace F E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))
  (k : Type w) [CommRing k]

-- The actions of `ℤˣ` on the Thom pairs of the orientation covers, and their continuity: the
-- instances through which `isQuotientCoveringMap_coverThomPairMap_fst` and
-- `thomPairTwistedChainMap` are stated.
attribute [local instance] instMulActionUnitsIntThomPairFst instMulActionUnitsIntThomPairSnd
  instContinuousConstSMulUnitsIntThomPairFst instContinuousConstSMulUnitsIntThomPairSnd

omit [FiniteDimensional ℝ F] in
/-- **The lift of `φ` pulls deck-negated cocycles back to deck-negated cocycles.** A relative
cocycle, of any degree, of the Thom pair of the orientation cover of `E` which the deck involution
negates (`TopPair.IsSemiInvariantCocycle` for the sign character) pulls back along the lift
`coverThomPairMapOfFiberwise` of `φ`, which commutes with the deck involutions, to a cocycle of the
Thom pair of the orientation cover of `E'` which the deck involution negates. -/
theorem isSemiInvariantCocycle_cyclesMap_coverThomPairMapOfFiberwise {n : ℕ}
    {u : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles n}
    (hu : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) u) :
    TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k)
      (HomologicalComplex.cyclesMap (TopPair.singularCochainComplexMap
        (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)) n u) :=
  MonoidHom.comp_id (uliftIntUnitsSign k) ▸ hu.cyclesMap_singularCochainComplexMap _
    (MonoidHom.id _) fun g x ↦ coverThomPairMapOfFiberwise_fst_smul hι hφ g.down x

omit [FiniteDimensional ℝ F] in
/-- **Thom cocycles pull back along the lift of a fibrewise isomorphism.** If the class of a
relative cocycle `ψ` of the Thom pair of the orientation cover of `E` is a Thom class, so is the
class of its pull-back along the lift `Ψ` of `φ` to the Thom pair of the orientation cover of
`E'`. -/
theorem isThomClass_homologyπ_cyclesMap_coverThomPairMapOfFiberwise
    {ψ : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles (finrank ℝ F)}
    (hu : IsThomClass F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
      ((TopPair.singularCochainComplex
        (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ (finrank ℝ F) ψ)) :
    IsThomClass F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E')
      ((TopPair.singularCochainComplex
        (thomPair F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E'))
        (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ (finrank ℝ F)
          (HomologicalComplex.cyclesMap (TopPair.singularCochainComplexMap
            (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)) (finrank ℝ F)
            ψ)) := by
  convert hu.coverThomPairMapOfFiberwise (g := ContinuousMap.id B) hι hφ using 1
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (TopPair.singularCochainComplexMap
      (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)) (finrank ℝ F)) ψ).symm

omit [FiniteDimensional ℝ F] in
/-- The equivariant cap products with a deck-negated cocycle `u` of the orientation cover of `E`
and with its pull-back along the lift `Ψ` of `φ` commute with the pushforwards along `Ψ` and along
the induced map of orientation covers: the instance of
`TopPair.singularChainsRepMap_comp_singularChainsRepCap` that the descent needs. -/
private theorem singularChainsRepMap_coverThomPairMapOfFiberwise_comp_singularChainsRepCap
    {u : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles (finrank ℝ F)}
    (hu : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) u) :
    TopPair.singularChainsRepMap k (ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _)
        (fun _ ↦ thomPair_map_smul _)
        (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)
        (fun g x ↦ coverThomPairMapOfFiberwise_fst_smul hι hφ g.down x) ≫
      TopPair.singularChainsRepCap
        (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        (p₀ := thomPairProj F _) (fun _ ↦ thomPairProj_smul _) (uliftIntUnitsSign k) hu
        (fun _ ↦ thomPair_map_smul _) =
    TopPair.singularChainsRepCap
        (thomPair F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E'))
        (p₀ := thomPairProj F _) (fun _ ↦ thomPairProj_smul _) (uliftIntUnitsSign k)
        (isSemiInvariantCocycle_cyclesMap_coverThomPairMapOfFiberwise hι hφ k hu)
        (fun _ ↦ thomPair_map_smul _) ≫
      HomologicalComplex.extendMap
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter (uliftIntUnitsSign k)))
          ).mapHomologicalComplex _).map (TauCeti.singularChainsRepMap k _
            (TopCat.ofHom (map (g := ContinuousMap.id B) hι hφ))
            (fun g p ↦ map_units_smul hι hφ g.down p)))
        (ComplexShape.embeddingDownNatAdd (finrank ℝ F)) :=
  TopPair.singularChainsRepMap_comp_singularChainsRepCap _ _ _ _ _ _
    (TopCat.ofHom (map (g := ContinuousMap.id B) hι hφ)) (fun g p ↦ map_units_smul hι hφ g.down p)
    (coverThomPairMapOfFiberwise_fst_comp_thomPairProj (g := ContinuousMap.id B) hι hφ) _ hu

omit [FiniteDimensional ℝ F] in
/-- The ambient maps of the projections `(P', P'₀) ⟶ (E', E'₀)` and `(P, P₀) ⟶ (E, E₀)` of the
orientation covers commute with the map of Thom pairs `Φ` and its lift `Ψ`. -/
private theorem coverThomPairMap_fst_comp_thomPairMapOfFiberwise_fst :
    TopPair.Hom.fst (coverThomPairMap F E' ι) ≫
      TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) =
      TopPair.Hom.fst (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ) ≫
        TopPair.Hom.fst (coverThomPairMap F E ι) := by
  rw [← TopPair.Hom.fst_comp, ← TopPair.Hom.fst_comp,
    coverThomPairMapOfFiberwise_comp_coverThomPairMap (g := ContinuousMap.id B) hι hφ]

/-- **The source side of the naturality square.** Reading the constant system `k` on `(E, E₀)` as
the local system of the trivial representation and pulling it back along `Φ` is reading the constant
system on `(E', E'₀)` as that local system and comparing it with the pull-back along the lift of
`Φ` to the orientation covers. -/
private theorem pullbackConstantIso_inv_comp_associatedLocalSystemTrivialIso_inv :
    (pullbackConstantIso
        (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom
        (ModuleCat.of k k)).inv ≫
      (pullback (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).map
        ((isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift.associatedLocalSystemTrivialIso
          k k).inv =
      ((isQuotientCoveringMap_coverThomPairMap_fst F E' ι hι).ulift.associatedLocalSystemTrivialIso
          k k).inv ≫
        (isQuotientCoveringMap_coverThomPairMap_fst F E' ι hι).ulift.associatedLocalSystemMapOver k
          (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift (φ := MonoidHom.id _) _
          (fun g x ↦ coverThomPairMapOfFiberwise_fst_smul hι hφ g.down x) _
          (coverThomPairMap_fst_comp_thomPairMapOfFiberwise_fst hι hφ) (𝟙 _) := by
  rw [Iso.eq_inv_comp, ← (isQuotientCoveringMap_coverThomPairMap_fst F E' ι hι).ulift
    |>.associatedLocalSystemTrivialIso_hom_naturality_over k k
      (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift (φ := MonoidHom.id _) _
      (fun g x ↦ coverThomPairMapOfFiberwise_fst_smul hι hφ g.down x) _
      (coverThomPairMap_fst_comp_thomPairMapOfFiberwise_fst hι hφ)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id,
    IsQuotientCoveringMap.associatedLocalSystemBaseChangeIso_hom]
  exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

/-- **The target side of the naturality square.** For a representation `A` of `ULift ℤˣ`
identified with the sign representation by `β`, pushing the chains of the orientation cover of `E'`
with coefficients in the local system of `A` forward to the cover of `E`, and reading the local
system of `A` on `B` as the orientation system `o(E)` through `β`, is reading it as `o(E')` and
changing coefficients along `o(E') ≅ o(E)`. -/
private theorem associatedTwistedChainMap_comp_associatedLocalSystemSignIso
    {A : Rep.{w} k (ULift.{w} ℤˣ)} (β : A ≅ Rep.ofDistribMulAction k (ULift.{w} ℤˣ) k) :
    (isQuotientCoveringMap_proj (F := F) (E := E') hι).ulift.associatedTwistedChainMap
        (E := TopCat.of (VectorBundleOrientationCover F E' ι)) (p := TopCat.ofHom projection)
        (F := TopCat.of (VectorBundleOrientationCover F E ι)) (q := TopCat.ofHom projection)
        (isQuotientCoveringMap_proj hι).ulift k
        (TopCat.ofHom (map (g := ContinuousMap.id B) hι hφ)) (φ := MonoidHom.id _)
        (fun u p ↦ map_units_smul hι hφ u.down p) (𝟙 _)
        (by ext p; exact (proj_map (g := ContinuousMap.id B) hι hφ p).symm) (𝟙 A) ≫
      (twistedChainComplexCoefficientIso
        (((isQuotientCoveringMap_proj hι).ulift.associatedLocalSystemFunctor
          (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
          k).mapIso β ≪≫ associatedLocalSystemSignIso hι k)).hom =
    (twistedChainComplexCoefficientIso
        (((isQuotientCoveringMap_proj (F := F) (E := E') hι).ulift.associatedLocalSystemFunctor
          (E := TopCat.of (VectorBundleOrientationCover F E' ι)) (p := TopCat.ofHom projection)
          k).mapIso β ≪≫ associatedLocalSystemSignIso hι k)).hom ≫
      twistedChainComplexCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv := by
  -- Both sides are changes of coefficients: compare the maps of local systems, using that the sign
  -- identification of `E'` is that of `E` after the base change along the map of covers.
  rw [IsQuotientCoveringMap.associatedTwistedChainMap_def, twistedChainComplexMap_id,
    twistedChainComplexCoefficientIso_hom, twistedChainComplexCoefficientIso_hom,
    ← twistedChainComplexCoefficientMap_comp, ← twistedChainComplexCoefficientMap_comp,
    ← twistedChainComplexCoefficientMap_comp]
  congr 1
  -- Move the identification of the local systems past `pullbackIdIso` by naturality.
  refine Eq.trans ?_ (IsQuotientCoveringMap.associatedLocalSystemMapOver_comp_map_comp_pullbackIdIso
    _ k _ _ _ _ β _ _ _ (associatedLocalSystemSignIso_hom_naturality_of_fiberwise hι k hι hφ))
  rw [Category.assoc]
  exact congrArg (_ ≫ ·) ((pullbackIdIso.{w, w, w} (TopCat.of B)).hom.naturality _).symm

/-- **Naturality of the chain-level Thom map with orientation-twisted coefficients.** Let
`φ b : E'_b ≃ E_b` be a fibrewise isomorphism with continuous total-space map, with map of Thom
pairs `Φ` and lift `Ψ` to the Thom pairs of the pull-backs to the orientation covers
(`coverThomPairMapOfFiberwise`). For a relative cocycle `u` of degree `r` of the Thom pair of the
orientation cover of `E` which the deck involution negates, the chain map
`C(E, E₀; k) ⟶ C(B; o(E) ⊗ k)[r]` of `u` (`thomPairTwistedChainMap`), precomposed with `Φ_*`, is
the chain map of `Ψ^* u` for `E'` followed by the change of coefficients along `o(E') ≅ o(E)`
(`signLocalSystemIsoOfFiberwise`). This holds over every commutative ring `k`. -/
@[reassoc]
theorem thomPairTwistedChainMap_thomPairMapOfFiberwise
    {u : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles (finrank ℝ F)}
    (hu : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) u) :
    TopPair.singularChainComplexMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (ModuleCat.of k k) ≫ thomPairTwistedChainMap F E hι k hu =
      thomPairTwistedChainMap F E' hι k
          (isSemiInvariantCocycle_cyclesMap_coverThomPairMapOfFiberwise hι hφ k hu) ≫
        HomologicalComplex.extendMap
          (twistedChainComplexCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv)
          (ComplexShape.embeddingDownNatAdd (finrank ℝ F)) := by
  -- The descents of the two equivariant cap products commute with the pushforwards.
  have hnat := TopPair.coinvariantsTwistedChainMap_naturality
    (isQuotientCoveringMap_coverThomPairMap_fst F E' ι hι).ulift
    (isQuotientCoveringMap_coverThomPairMap_snd F E' ι hι).ulift (fun _ ↦ thomPair_map_smul _)
    (Y := TopCat.of (VectorBundleOrientationCover F E' ι)) (p := TopCat.ofHom projection)
    (isQuotientCoveringMap_proj hι).ulift (uliftIntUnitsSign k) (Rep.trivial k (ULift.{w} ℤˣ) k)
    (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift
    (isQuotientCoveringMap_coverThomPairMap_snd F E ι hι).ulift (fun _ ↦ thomPair_map_smul _)
    (Y' := TopCat.of (VectorBundleOrientationCover F E ι)) (p' := TopCat.ofHom projection)
    (isQuotientCoveringMap_proj hι).ulift
    (TopPair.Hom.fst (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ))
    (fun g x ↦ coverThomPairMapOfFiberwise_fst_smul hι hφ g.down x)
    (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
    (coverThomPairMap_fst_comp_thomPairMapOfFiberwise_fst hι hφ)
    (TopCat.ofHom (map (g := ContinuousMap.id B) hι hφ))
    (fun g p ↦ map_units_smul hι hφ g.down p) (𝟙 _)
    (by ext p; exact (proj_map (g := ContinuousMap.id B) hι hφ p).symm)
    (TauCeti.singularChainsRepMap k _ (TopCat.ofHom (map (g := ContinuousMap.id B) hι hφ))
      (fun g p ↦ map_units_smul hι hφ g.down p))
    (fun m c ↦ TauCeti.singularChainsRepMap_f_hom_apply k _ _ m c) _ _ _
    (by
      have := TopPair.singularChainsRepπ_comp_singularChainsRepMap (k := k) (G := ULift.{w} ℤˣ)
        (fun _ ↦ thomPair_map_smul _) (fun _ ↦ thomPair_map_smul _)
        (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)
        (fun g x ↦ coverThomPairMapOfFiberwise_fst_smul hι hφ g.down x)
      rwa [TauCeti.singularChainsRepMap_def] at this)
    (singularChainsRepMap_coverThomPairMapOfFiberwise_comp_singularChainsRepCap hι hφ k hu)
  -- Move the pushforward along `Φ` past the source identifications, then apply `hnat`.
  rw [thomPairTwistedChainMap_def, thomPairTwistedChainMap_def,
    TopPair.twistedChainComplexConstantIso_inv_pair_naturality_assoc,
    TopPair.twistedChainComplexCoefficientIso_inv, TopPair.twistedChainComplexCoefficientIso_inv,
    TopPair.twistedChainComplexMap_naturality_assoc,
    ← TopPair.twistedChainComplexCoefficientMap_comp_assoc,
    pullbackConstantIso_inv_comp_associatedLocalSystemTrivialIso_inv hι hφ k,
    TopPair.twistedChainComplexCoefficientMap_comp_assoc, ← reassoc_of% hnat]
  simp only [Category.assoc]
  -- What remains is the target side, after the common factors.
  congr 3
  rw [ComplexShape.Embedding.extendFunctor_map, ComplexShape.Embedding.extendFunctor_map,
    ← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp]
  exact congrArg (HomologicalComplex.extendMap · _)
    (associatedTwistedChainMap_comp_associatedLocalSystemSignIso hι hφ k _)

/-- **Naturality of the Thom isomorphism of a deck-negated Thom cocycle.** Let `φ b : E'_b ≃ E_b` be
a fibrewise isomorphism with continuous total-space map, with map of Thom pairs `Φ` and lift `Ψ` to
the Thom pairs of the orientation covers. Let `u` be a deck-negated Thom cocycle of the orientation
cover of `E` and `u' = Ψ^* u`, a deck-negated Thom cocycle of the orientation cover of `E'`. Then
`Φ_* : Hₚ₊ᵣ(E', E'₀; k) ⟶ Hₚ₊ᵣ(E, E₀; k)` followed by the Thom isomorphism of `u` is the Thom
isomorphism of `u'` followed by the change of coefficients along `o(E') ≅ o(E)`. -/
@[reassoc]
theorem thomPairSingularHomologyIsoTwistedHomology_thomPairMapOfFiberwise
    {u : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles (finrank ℝ F)}
    {u' : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E'))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles (finrank ℝ F)}
    (hu : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) u)
    (hu' : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) u')
    (hU : IsThomClass F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
      ((TopPair.singularCochainComplex
        (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ (finrank ℝ F) u))
    (hU' : IsThomClass F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E')
      ((TopPair.singularCochainComplex
        (thomPair F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E'))
        (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ (finrank ℝ F) u'))
    (huu' : HomologicalComplex.cyclesMap (TopPair.singularCochainComplexMap
      (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)) (finrank ℝ F) u = u')
    (p : ℕ) :
    TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (ModuleCat.of k k) (p + finrank ℝ F) ≫
        (thomPairSingularHomologyIsoTwistedHomology F E hι k hu hU p).hom =
      (thomPairSingularHomologyIsoTwistedHomology F E' hι k hu' hU' p).hom ≫
        twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv p := by
  subst huu'
  rw [thomPairSingularHomologyIsoTwistedHomology_hom,
    thomPairSingularHomologyIsoTwistedHomology_hom, Category.assoc,
    ← HomologicalComplex.extendHomologyIso_hom_naturality,
    ← HomologicalComplex.homologyMap_comp_assoc, ← HomologicalComplex.homologyMap_comp_assoc,
    thomPairTwistedChainMap_thomPairMapOfFiberwise]

/-- The pull-back along the map of Thom pairs `Φ` of a twisted class `U ∈ Hʳ(E, E₀; π^*o(E), k)`
whose lift to the orientation cover is a Thom class, read with coefficients in `π'^*o(E')`
(`TauCeti.thomPairSignLocalSystemIsoOfFiberwise`), again has a Thom class as its lift: that lift is
the pull-back of the lift of `U` along the lift of `φ` to the covers. -/
theorem isThomClass_thomPairSignCohomologyMap_twistedCohomologyMap_thomPairMapOfFiberwise
    {U : (thomPair F E).twistedCohomology (thomPairSignLocalSystem F E k hι) k (ModuleCat.of k k)
      (finrank ℝ F)}
    (hU : IsThomClass F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
      (thomPairSignCohomologyMap F E hι k k (ModuleCat.of k k) (finrank ℝ F) U)) :
    IsThomClass F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E')
      (thomPairSignCohomologyMap F E' hι k k (ModuleCat.of k k) (finrank ℝ F)
        ((thomPair F E').twistedCohomologyCoefficientMap k (ModuleCat.of k k)
          (thomPairSignLocalSystemIsoOfFiberwise k hι hφ).inv (finrank ℝ F)
          (TopPair.twistedCohomologyMap k (ModuleCat.of k k)
            (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
            (thomPairSignLocalSystem F E k hι) (finrank ℝ F) U))) := by
  have h := ConcreteCategory.congr_hom
    (thomPairSignCohomologyMap_comp_singularCohomologyMap_coverThomPairMapOfFiberwise hι hφ k k
      (ModuleCat.of k k) (finrank ℝ F)) U
  simp only [ConcreteCategory.comp_apply] at h
  rw [← h]
  exact hU.coverThomPairMapOfFiberwise hι hφ

/-- **Naturality of the Thom isomorphism of a twisted class.** Let `φ b : E'_b ≃ E_b` be a fibrewise
isomorphism with continuous total-space map and map of Thom pairs `Φ`. Let
`U ∈ Hʳ(E, E₀; π^*o(E), k)` and `U' ∈ Hʳ(E', E'₀; π'^*o(E'), k)` be classes whose lifts to the
orientation covers are Thom classes, with `U'` the pull-back of `U` along `Φ`, read through
`Φ^*π^*o(E) ≅ π'^*o(E')` (`TauCeti.thomPairSignLocalSystemIsoOfFiberwise`). Then
`Φ_* : Hₚ₊ᵣ(E', E'₀; k) ⟶ Hₚ₊ᵣ(E, E₀; k)` followed by the Thom isomorphism of `U` is the Thom
isomorphism of `U'` followed by the change of coefficients along `o(E') ≅ o(E)`. -/
@[reassoc]
theorem thomPairSingularHomologyIsoTwistedHomologyOfClass_thomPairMapOfFiberwise
    (U : (thomPair F E).twistedCohomology (thomPairSignLocalSystem F E k hι) k (ModuleCat.of k k)
      (finrank ℝ F))
    (U' : (thomPair F E').twistedCohomology (thomPairSignLocalSystem F E' k hι) k
      (ModuleCat.of k k) (finrank ℝ F))
    (hU : IsThomClass F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
      (thomPairSignCohomologyMap F E hι k k (ModuleCat.of k k) (finrank ℝ F) U))
    (hU' : IsThomClass F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E')
      (thomPairSignCohomologyMap F E' hι k k (ModuleCat.of k k) (finrank ℝ F) U'))
    (hUU' : (thomPair F E').twistedCohomologyCoefficientMap k (ModuleCat.of k k)
        (thomPairSignLocalSystemIsoOfFiberwise k hι hφ).inv (finrank ℝ F)
        (TopPair.twistedCohomologyMap k (ModuleCat.of k k)
          (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
          (thomPairSignLocalSystem F E k hι) (finrank ℝ F) U) = U') (p : ℕ) :
    TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (ModuleCat.of k k) (p + finrank ℝ F) ≫
        (thomPairSingularHomologyIsoTwistedHomologyOfClass F E hι k U hU p).hom =
      (thomPairSingularHomologyIsoTwistedHomologyOfClass F E' hι k U' hU' p).hom ≫
        twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv p := by
  -- Represent `U` by a cocycle `ψ`; then `U'` is represented by the pull-back of `ψ` along `Φ`.
  obtain ⟨ψ, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi (((thomPair F E).twistedCochainComplex (thomPairSignLocalSystem F E k hι)
      k (ModuleCat.of k k)).homologyπ (finrank ℝ F))) U
  obtain rfl : ((thomPair F E').twistedCochainComplex (thomPairSignLocalSystem F E' k hι) k
      (ModuleCat.of k k)).homologyπ (finrank ℝ F)
      (HomologicalComplex.cyclesMap (TopPair.twistedCochainComplexMap k (ModuleCat.of k k)
        (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) (thomPairSignLocalSystem F E k hι) ≫
          (thomPair F E').twistedCochainComplexCoefficientMap k (ModuleCat.of k k)
            (thomPairSignLocalSystemIsoOfFiberwise k hι hφ).inv) (finrank ℝ F) ψ) = U' := by
    rw [← hUU', ← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyπ_naturality,
      HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  rw [thomPairSingularHomologyIsoTwistedHomologyOfClass_eq,
    thomPairSingularHomologyIsoTwistedHomologyOfClass_eq,
    thomPairSingularHomologyIsoTwistedHomologyOfIsThomClass_def,
    thomPairSingularHomologyIsoTwistedHomologyOfIsThomClass_def]
  -- The lift of the pulled-back cocycle to the cover of `E'` is the pull-back along `Ψ` of the lift
  -- of `ψ` to the cover of `E`.
  refine thomPairSingularHomologyIsoTwistedHomology_thomPairMapOfFiberwise hι hφ k _ _ _ _ ?_ p
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← HomologicalComplex.cyclesMap_comp, ← HomologicalComplex.cyclesMap_comp,
    thomPairSignCochainMap_comp_singularCochainComplexMap_coverThomPairMapOfFiberwise,
    Category.assoc]

/-- **Naturality of the Thom isomorphism of the twisted Thom class.** For a fibrewise isomorphism
`φ b : E'_b ≃ E_b` with continuous total-space map and map of Thom pairs `Φ`, and an orientation `ω`
of the model fibre, the Thom isomorphisms `Hₚ₊ᵣ(E, E₀; k) ≅ Hₚ(B; o(E) ⊗ k)` and
`Hₚ₊ᵣ(E', E'₀; k) ≅ Hₚ(B; o(E') ⊗ k)` of the Thom classes with coefficients in the orientation
systems (`TauCeti.twistedThomClass`) commute with `Φ_*` and the change of coefficients along
`o(E') ≅ o(E)`, over every commutative ring `k` and without orientations of the bundles. -/
@[reassoc]
theorem thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_thomPairMapOfFiberwise
    (ω : Orientation ℝ F ι) (p : ℕ) :
    TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (ModuleCat.of k k) (p + finrank ℝ F) ≫
        (thomPairSingularHomologyIsoTwistedHomologyOfClass F E hι k (twistedThomClass F E k hι ω)
          (isThomClass_thomPairSignCohomologyMap_twistedThomClass hι ω) p).hom =
      (thomPairSingularHomologyIsoTwistedHomologyOfClass F E' hι k (twistedThomClass F E' k hι ω)
          (isThomClass_thomPairSignCohomologyMap_twistedThomClass hι ω) p).hom ≫
        twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv p :=
  thomPairSingularHomologyIsoTwistedHomologyOfClass_thomPairMapOfFiberwise hι hφ k _ _ _ _
    (twistedCohomologyMap_thomPairMapOfFiberwise_twistedThomClass k hι hφ ω) p

/-- **Naturality of the Thom isomorphism of the twisted Thom class, with coefficients changed along
the inverse.** Let `φ b : E'_b ≃ E_b` be a fibrewise isomorphism whose total-space map and that of
its inverse are both continuous, with isomorphism of Thom pairs `Φ : (E', E'₀) ≅ (E, E₀)`
(`TauCeti.thomPairIsoOfFiberwise`, whose `hom` is `TauCeti.thomPairMapOfFiberwise`). Then `Φ_*`
followed by the Thom isomorphism `Hₚ₊ᵣ(E, E₀; k) ≅ Hₚ(B; o(E) ⊗ k)` of the twisted Thom class is
the Thom isomorphism of `E'` followed by the change of coefficients along the isomorphism
`o(E') ≅ o(E)` that the inverses `(φ b)⁻¹ : E_b ≃ E'_b` induce
(`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`). Isomorphisms of orientation
local systems defined from the inverses, such as those identifying the negative normal bundles of
Morse–Bott submanifolds along a diffeomorphism, thus enter the square as they are, not inverted. -/
@[reassoc]
theorem thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_thomPairIsoOfFiberwise
    (hφ' : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F v.proj ((φ v.proj).symm v.snd))
    (ω : Orientation ℝ F ι) (p : ℕ) :
    TopPair.singularHomologyMap (thomPairIsoOfFiberwise hφ hφ').hom
        (ModuleCat.of k k) (p + finrank ℝ F) ≫
        (thomPairSingularHomologyIsoTwistedHomologyOfClass F E hι k (twistedThomClass F E k hι ω)
          (isThomClass_thomPairSignCohomologyMap_twistedThomClass hι ω) p).hom =
      (thomPairSingularHomologyIsoTwistedHomologyOfClass F E' hι k (twistedThomClass F E' k hι ω)
          (isThomClass_thomPairSignCohomologyMap_twistedThomClass hι ω) p).hom ≫
        twistedHomologyCoefficientMap
          (signLocalSystemIsoOfFiberwise k hι hι (φ := fun b ↦ (φ b).symm) hφ').hom p := by
  -- Naturality along the inverses, followed by the change of coefficients back along them.
  have h :=
    thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_thomPairMapOfFiberwise_assoc
      hι (φ := fun b ↦ (φ b).symm) hφ' k ω p (twistedHomologyCoefficientMap
        (signLocalSystemIsoOfFiberwise k hι hι (φ := fun b ↦ (φ b).symm) hφ').hom p)
  rw [twistedHomologyCoefficientMap_inv_hom_id, Category.comp_id] at h
  -- The map of Thom pairs of the inverses is a left inverse of `Φ`.
  rw [← h, ← TopPair.singularHomologyMap_comp_assoc, thomPairIsoOfFiberwise_hom,
    thomPairMapOfFiberwise_comp_thomPairMapOfFiberwise_symm, TopPair.singularHomologyMap_id,
    Category.id_comp]

end TauCeti.VectorBundleOrientationCover
