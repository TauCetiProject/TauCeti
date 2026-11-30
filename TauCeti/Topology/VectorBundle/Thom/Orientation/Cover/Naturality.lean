/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Descent
public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Fiberwise

/-!
# Naturality of the twisted Thom isomorphism along fibrewise isomorphisms

Let `E → B` and `E' → B` be real vector bundles of rank `r` with model fibre `F`, and let
`φ b : E'_b ≃ E_b` be a fibrewise isomorphism whose total-space map is continuous, with map of
Thom pairs `Φ : (E', E'₀) ⟶ (E, E₀)` (`TauCeti.thomPairMapOfFiberwise`) and isomorphism
`ψ : o(E) ≅ o(E')` of orientation local systems
(`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`). For every commutative ring
`k`, `ℤ` included, the Thom isomorphism with orientation-twisted coefficients
`Hₚ₊ᵣ(E, E₀; k) ≅ Hₚ(B; o(E) ⊗ k)`, descended from the orientation double cover
(`TauCeti.VectorBundleOrientationCover.thomPairSingularHomologyIsoTwistedHomologyOfClass`), is
natural along `φ`: the square

`Hₚ₊ᵣ(E', E'₀; k) ⟶ Hₚ(B; o(E') ⊗ k)`, `Φ_*` on the left, `(ψ⁻¹)_*` on the right,
`Hₚ₊ᵣ(E, E₀; k) ⟶ Hₚ(B; o(E) ⊗ k)`

commutes for the Thom classes with coefficients in the orientation systems
(`thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_hom_naturality_of_fiberwise`),
and more generally for any class `U` of `E` whose lift is a Thom class and its pull-back along
`Φ` (`thomPairSingularHomologyIsoTwistedHomologyOfClass_hom_naturality_of_fiberwise`). No
orientation of `E` or `E'` is needed. This is what compares the Thom isomorphisms of two bundles
known to be isomorphic, such as the negative normal bundles of a Morse–Bott critical submanifold
for two choices of data, or for a function and its composite with a diffeomorphism.

The square already commutes at the level of chains
(`thomPairTwistedChainMap_naturality_of_fiberwise`). The chain-level Thom map
`C(E, E₀; k) ⟶ C(B; o(E) ⊗ k)[r]` (`TauCeti.VectorBundleOrientationCover.thomPairTwistedChainMap`)
is the sign coinvariants of the equivariant cap product with a cocycle `θ` on the Thom pair of the
orientation cover, between two coefficient identifications. The lift `Ψ` of `φ` to the orientation
covers (`TauCeti.VectorBundleOrientationCover.coverThomPairMapOfFiberwise`) is equivariant, so
the equivariant cap products with `θ` and `Ψ^*θ` correspond
(`TopPair.singularChainsRepMap_comp_singularChainsRepCap`), and so do their coinvariants
(`TopPair.coinvariantsTwistedChainMap_naturality`). The identification of the constant system `k`
with the local system of the trivial representation is natural on the source
(`TopPair.associatedLocalSystemTrivialIso_twistedChainComplex_inv_naturality_over`),
and the identification of `o(E)` with the local system of the sign representation on the target
(`TauCeti.VectorBundleOrientationCover.associatedLocalSystemSignIso_hom_naturality_of_fiberwise`).

## Main results

In the namespace `TauCeti.VectorBundleOrientationCover`:

* `thomPairTwistedChainMap_naturality_of_fiberwise`: naturality of the chain-level Thom map.
* `isThomClass_thomPairSignCohomologyMap_twistedCohomologyMap_thomPairMapOfFiberwise`: the
  pull-back along `Φ` of a twisted class whose lift is a Thom class again has a Thom class as its
  lift.
* `thomPairSingularHomologyIsoTwistedHomologyOfClass_hom_naturality_of_fiberwise`: naturality of
  the Thom isomorphism of a twisted class whose lift is a Thom class.
* `thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_hom_naturality_of_fiberwise`:
  naturality of the Thom isomorphism of the Thom class with coefficients in the orientation system.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (Thom classes and bundle maps) and §12 (the orientation double cover).
* E. H. Spanier, *Algebraic Topology*, McGraw-Hill (1966), Chapter 5, Section 7 (the Thom
  isomorphism with local coefficients).
-/

public section

noncomputable section

open Bundle CategoryTheory Module MonoidalCategory TauCeti.LocalCoefficientSystem

universe w

namespace TauCeti.VectorBundleOrientationCover

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E E' : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  [TopologicalSpace (TotalSpace F E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F E'] [VectorBundle ℝ F E']
  {ι : Type} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F) {φ : ∀ b, E' b ≃L[ℝ] E b}
  (hφ : Continuous fun v : TotalSpace F E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))
  (k : Type w) [CommRing k]

/-- The action of `ℤˣ` on the total space of the Thom pair of the orientation cover. -/
local instance instMulActionUnitsIntThomPairFstOfFiberwise {E : B → Type w}
    [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] :
    MulAction ℤˣ
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst :=
  thomPairFstMulAction

/-- The action of `ℤˣ` on the nonzero vectors of the Thom pair of the orientation cover. -/
local instance instMulActionUnitsIntThomPairSndOfFiberwise {E : B → Type w}
    [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] :
    MulAction ℤˣ
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).snd :=
  thomPairSndMulAction

/-- The units act continuously on the total space of the Thom pair of the orientation cover. -/
local instance instContinuousConstSMulUnitsIntThomPairFstOfFiberwise {E : B → Type w}
    [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] :
    ContinuousConstSMul ℤˣ
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst :=
  thomPairFstMulAction_continuousConstSMul

/-- The units act continuously on the nonzero vectors of the Thom pair of the orientation cover. -/
local instance instContinuousConstSMulUnitsIntThomPairSndOfFiberwise {E : B → Type w}
    [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] :
    ContinuousConstSMul ℤˣ
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).snd :=
  thomPairSndMulAction_continuousConstSMul

omit [FiniteDimensional ℝ F] in
/-- The lift of `φ` to the Thom pairs of the orientation covers lies over the map of orientation
covers induced by `φ`, as a square of maps of spaces. -/
private theorem coverThomPairMapOfFiberwise_fst_comp_thomPairProj :
    TopPair.Hom.fst (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ) ≫
        thomPairProj F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E) =
      thomPairProj F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E') ≫
        TopCat.ofHom (map (g := ContinuousMap.id B) hι hφ) :=
  TopCat.ext fun v ↦ (thomPairProj_apply _ _ _).trans
    ((coverThomPairMapOfFiberwise_fst_proj (g := ContinuousMap.id B) hι hφ v).trans
      (congrArg (map (g := ContinuousMap.id B) hι hφ) (thomPairProj_apply _ _ v).symm))

/-- The identifications of the sign coinvariants on the base, which end the chain-level Thom maps
of `E` and `E'`, are compatible with the push-forward along an equivariant map `y` of orientation
covers over the identity of `B` and an isomorphism `ψ : o(E) ≅ o(E')` of orientation local systems,
as soon as `y` and `ψ` are compatible with the identifications of `o(E)` and `o(E')` with the local
systems of the sign representation. -/
private theorem associatedTwistedChainMap_comp_twistedChainComplexCoefficientIso_hom
    (y : TopCat.of (VectorBundleOrientationCover F E' ι) ⟶
      TopCat.of (VectorBundleOrientationCover F E ι))
    (hy : ∀ (u : ULift.{w} ℤˣ) p, y (u • p) = u • y p)
    (hz : TopCat.ofHom projection ≫ 𝟙 (TopCat.of B) = y ≫ TopCat.ofHom projection)
    (ψ : signLocalSystem F E k hι ≅ signLocalSystem F E' k hι)
    (hψ : (IsQuotientCoveringMap.associatedLocalSystemBaseChangeIso
          (E := TopCat.of (VectorBundleOrientationCover F E' ι)) (p := TopCat.ofHom projection)
          (F := TopCat.of (VectorBundleOrientationCover F E ι)) (q := TopCat.ofHom projection)
          (isQuotientCoveringMap_proj (F := F) (E := E') hι).ulift k
          (isQuotientCoveringMap_proj hι).ulift (φ := MonoidHom.id _) y hy (𝟙 _) hz
          (Rep.ofDistribMulAction k (ULift.{w} ℤˣ) k)).hom ≫
        (LocalCoefficientSystem.pullback (ContinuousMap.id (TopCat.of B))).map
          (associatedLocalSystemSignIso hι k).hom ≫
        (LocalCoefficientSystem.pullbackIdIso.{w, w, w} (TopCat.of B)).hom.app _ ≫ ψ.hom =
      (associatedLocalSystemSignIso hι k).hom) :
    (isQuotientCoveringMap_proj (F := F) (E := E') hι).ulift.associatedTwistedChainMap
        (E := TopCat.of (VectorBundleOrientationCover F E' ι)) (p := TopCat.ofHom projection)
        (F := TopCat.of (VectorBundleOrientationCover F E ι)) (q := TopCat.ofHom projection)
        (isQuotientCoveringMap_proj hι).ulift k (φ := MonoidHom.id _) y hy (𝟙 _) hz
        (𝟙 (Rep.trivial k (ULift.{w} ℤˣ) k ⊗
          Rep.of (Representation.ofLinearCharacter (uliftIntUnitsSign k)))) ≫
      (twistedChainComplexCoefficientIso
        ((((isQuotientCoveringMap_proj hι).ulift.associatedLocalSystemFunctor
            (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
            k).mapIso
          (λ_ _ ≪≫ Rep.mkIso (Representation.ofLinearCharacterEquivOfDistribMulAction
            (uliftIntUnitsSign k) fun _ _ ↦ by simp [Units.smul_def]))) ≪≫
          associatedLocalSystemSignIso hι k)).hom =
    (twistedChainComplexCoefficientIso
        ((((isQuotientCoveringMap_proj hι).ulift.associatedLocalSystemFunctor
            (E := TopCat.of (VectorBundleOrientationCover F E' ι)) (p := TopCat.ofHom projection)
            k).mapIso
          (λ_ _ ≪≫ Rep.mkIso (Representation.ofLinearCharacterEquivOfDistribMulAction
            (uliftIntUnitsSign k) fun _ _ ↦ by simp [Units.smul_def]))) ≪≫
          associatedLocalSystemSignIso hι k)).hom ≫
      twistedChainComplexCoefficientMap ψ.inv := by
  simp only [IsQuotientCoveringMap.associatedTwistedChainMap_def, twistedChainComplexMap_id,
    twistedChainComplexCoefficientIso_hom, ← twistedChainComplexCoefficientMap_comp, Category.assoc]
  congr 1
  rw [IsQuotientCoveringMap.associatedLocalSystemBaseChangeIso_hom] at hψ
  have hid : ∀ {L L' : LocalCoefficientSystem.{w, w, w} k (TopCat.of B)} (f : L ⟶ L'),
      (LocalCoefficientSystem.pullbackIdIso.{w, w, w} (TopCat.of B)).hom.app L ≫ f =
        (LocalCoefficientSystem.pullback (TopCat.Hom.hom (𝟙 (TopCat.of B)))).map f ≫
          (LocalCoefficientSystem.pullbackIdIso.{w, w, w} (TopCat.of B)).hom.app L' :=
    fun f ↦ ((LocalCoefficientSystem.pullbackIdIso _).hom.naturality f).symm
  -- `erw`: the composite of local systems is stated between objects of the functor category that
  -- match the intermediate local system only up to unfolding `Functor.mapIso`.
  erw [Iso.trans_hom, Iso.trans_hom]
  rw [Functor.mapIso_hom, Functor.mapIso_hom,
    IsQuotientCoveringMap.associatedLocalSystemFunctor_map,
    IsQuotientCoveringMap.associatedLocalSystemFunctor_map, hid, Functor.map_comp, Category.assoc,
    IsQuotientCoveringMap.associatedLocalSystemMapOver_comp_pullback_map_assoc, Iso.eq_comp_inv,
    Category.id_comp]
  have h := congrArg (fun t ↦ IsQuotientCoveringMap.associatedLocalSystemMap
    (E := TopCat.of (VectorBundleOrientationCover F E' ι)) (p := TopCat.ofHom projection)
    (isQuotientCoveringMap_proj (F := F) (E := E') hι).ulift k
    (λ_ _ ≪≫ Rep.mkIso (Representation.ofLinearCharacterEquivOfDistribMulAction
      (uliftIntUnitsSign k) fun _ _ ↦ by simp [Units.smul_def])).hom ≫ t) hψ
  refine Eq.trans ?_ ((IsQuotientCoveringMap.associatedLocalSystemMap_comp_mapOver_assoc
    (isQuotientCoveringMap_proj (F := F) (E := E') hι).ulift k
    (isQuotientCoveringMap_proj hι).ulift y hy (𝟙 _) hz _ _ _).symm.trans h)
  -- Both sides are now the same composite up to `Rep.resMap (MonoidHom.id _) β = β ≫ 𝟙 _` and the
  -- two spellings `TopCat.Hom.hom (𝟙 B)` and `ContinuousMap.id B` of the identity, which agree by
  -- definition.
  rw [Category.assoc, Category.assoc]
  congr 2

/-- **Naturality of the chain-level twisted Thom map along fibrewise isomorphisms.** Let
`φ b : E'_b ≃ E_b` be a fibrewise isomorphism of real vector bundles over `B` with model fibre `F`
of dimension `r`, whose total-space map is continuous, with map of Thom pairs
`Φ : (E', E'₀) ⟶ (E, E₀)` and lift `Ψ` to the Thom pairs of the pull-backs to the orientation
double covers (`coverThomPairMapOfFiberwise`). Let `θ` be a relative cocycle of degree `r` of the
Thom pair of the cover of `E` which the deck involution negates, and `θ' = Ψ^*θ`. Then pushing
chains forward along `Φ` and applying the chain-level Thom map `C(E, E₀; k) ⟶ C(B; o(E) ⊗ k)[r]`
of `θ` is applying that of `θ'` and changing coefficients along the isomorphism
`o(E') ≅ o(E)` induced by `φ` (`signLocalSystemIsoOfFiberwise`). -/
@[reassoc]
theorem thomPairTwistedChainMap_naturality_of_fiberwise
    {θ : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles (finrank ℝ F)}
    (hθ : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) θ)
    {θ' : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E'))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles (finrank ℝ F)}
    (hθ' : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) θ')
    (h : HomologicalComplex.cyclesMap (TopPair.singularCochainComplexMap
      (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)) (finrank ℝ F) θ =
        θ') :
    TopPair.singularChainComplexMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (ModuleCat.of k k) ≫ thomPairTwistedChainMap F E hι k hθ =
      thomPairTwistedChainMap F E' hι k hθ' ≫
        HomologicalComplex.extendMap
          (twistedChainComplexCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv)
          (ComplexShape.embeddingDownNatAdd (finrank ℝ F)) := by
  subst h
  have hcap := _root_.TopPair.singularChainsRepMap_comp_singularChainsRepCap (G := ULift.{w} ℤˣ)
    (fun _ ↦ thomPair_map_smul _) (fun _ ↦ thomPair_map_smul _)
    (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)
    (fun u v ↦ coverThomPairMapOfFiberwise_fst_smul hι hφ u.down v)
    (fun _ ↦ thomPairProj_smul _) (fun _ ↦ thomPairProj_smul _)
    (TopCat.ofHom (map (g := ContinuousMap.id B) hι hφ))
    (fun u p ↦ map_units_smul hι hφ u.down p)
    (coverThomPairMapOfFiberwise_fst_comp_thomPairProj hι hφ) (uliftIntUnitsSign k) hθ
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
    (fun u v ↦ coverThomPairMapOfFiberwise_fst_smul hι hφ u.down v)
    (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
    (congrArg TopPair.Hom.fst
      (coverThomPairMapOfFiberwise_comp_coverThomPairMap (g := ContinuousMap.id B) hι hφ)).symm
    (TopCat.ofHom (map (g := ContinuousMap.id B) hι hφ)) (fun u p ↦ map_units_smul hι hφ u.down p)
    (𝟙 _) (by ext p; exact (proj_map (g := ContinuousMap.id B) hι hφ p).symm)
    (singularChainsRepMap k (ULift.{w} ℤˣ) (TopCat.ofHom (map (g := ContinuousMap.id B) hι hφ))
      (fun u p ↦ map_units_smul hι hφ u.down p))
    (singularChainsRepMap_f_hom_apply k _ _)
    _ _ _
    ((_root_.TopPair.singularChainsRepπ_comp_singularChainsRepMap ..).trans
      (congrArg (· ≫ _) (singularChainsRepMap_def ..)))
    hcap
  rw [thomPairTwistedChainMap_def, thomPairTwistedChainMap_def,
    TopPair.associatedLocalSystemTrivialIso_twistedChainComplex_inv_naturality_over_assoc
      (isQuotientCoveringMap_coverThomPairMap_fst F E' ι hι).ulift
      (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift
      (TopPair.Hom.fst (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ))
      (fun u v ↦ coverThomPairMapOfFiberwise_fst_smul hι hφ u.down v)
      (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
      (congrArg TopPair.Hom.fst
        (coverThomPairMapOfFiberwise_comp_coverThomPairMap (g := ContinuousMap.id B) hι hφ)).symm]
  simp only [Category.assoc]
  -- `erw`: the actions of `ℤˣ` on the Thom pairs of the covers enter `hnat` through the local
  -- instances of this file and `thomPairTwistedChainMap_def` through those of its own file, which
  -- agree only after unfolding them.
  erw [← reassoc_of% hnat]
  rw [ComplexShape.Embedding.extendFunctor_map, ComplexShape.Embedding.extendFunctor_map,
    ← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
    associatedTwistedChainMap_comp_twistedChainComplexCoefficientIso_hom hι k _ _ _ _
      (associatedLocalSystemSignIso_hom_naturality_of_fiberwise hι k hι hφ)]
  -- The two sides differ only in the proofs of semi-invariance passed to the cap products.
  rfl

/-- Naturality of the twisted Thom isomorphism of a cocycle along fibrewise isomorphisms: for a
fibrewise isomorphism `φ b : E'_b ≃ E_b` with continuous total-space map and map of Thom pairs `Φ`,
and a relative cocycle `ψ` of `(E, E₀)` of degree `r` with coefficients in `π^*o(E)` whose lift is a
Thom cocycle, the Thom isomorphisms `Hₚ₊ᵣ(E, E₀; k) ≅ Hₚ(B; o(E) ⊗ k)` of `ψ` and
`Hₚ₊ᵣ(E', E'₀; k) ≅ Hₚ(B; o(E') ⊗ k)` of its pull-back `ψ'` along `Φ`, read with coefficients in
`π'^*o(E')` (`TauCeti.thomPairSignLocalSystemIsoOfFiberwise`), commute with `Φ_*` and with the
isomorphism `o(E') ≅ o(E)` induced by `φ`. -/
private theorem thomPairSingularHomologyIsoTwistedHomologyOfIsThomClass_hom_naturality_of_fiberwise
    (ψ : ((thomPair F E).twistedCochainComplex (thomPairSignLocalSystem F E k hι) k
      (ModuleCat.of k k)).cycles (finrank ℝ F))
    (hu : IsThomClass F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
      (thomPairSignCohomologyMap F E hι k k (ModuleCat.of k k) (finrank ℝ F)
        (((thomPair F E).twistedCochainComplex (thomPairSignLocalSystem F E k hι) k
          (ModuleCat.of k k)).homologyπ (finrank ℝ F) ψ)))
    (hu' : IsThomClass F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E')
      (thomPairSignCohomologyMap F E' hι k k (ModuleCat.of k k) (finrank ℝ F)
        (((thomPair F E').twistedCochainComplex (thomPairSignLocalSystem F E' k hι) k
          (ModuleCat.of k k)).homologyπ (finrank ℝ F)
          (HomologicalComplex.cyclesMap
            (TopPair.twistedCochainComplexMap k (ModuleCat.of k k)
                (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
                (thomPairSignLocalSystem F E k hι) ≫
              (thomPair F E').twistedCochainComplexCoefficientMap k (ModuleCat.of k k)
                (thomPairSignLocalSystemIsoOfFiberwise k hι hφ).inv) (finrank ℝ F) ψ))))
    (p : ℕ) :
    (thomPair F E').singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (ModuleCat.of k k) (p + finrank ℝ F) ≫
      (thomPairSingularHomologyIsoTwistedHomologyOfIsThomClass F E hι k ψ hu p).hom =
    (thomPairSingularHomologyIsoTwistedHomologyOfIsThomClass F E' hι k _ hu' p).hom ≫
      twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv p := by
  have hc := thomPairTwistedChainMap_naturality_of_fiberwise hι hφ k
    (isSemiInvariantCocycle_cyclesMap_thomPairSignCochainMap hι k ψ)
    (isSemiInvariantCocycle_cyclesMap_thomPairSignCochainMap hι k
      (HomologicalComplex.cyclesMap
        (TopPair.twistedCochainComplexMap k (ModuleCat.of k k)
            (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
            (thomPairSignLocalSystem F E k hι) ≫
          (thomPair F E').twistedCochainComplexCoefficientMap k (ModuleCat.of k k)
            (thomPairSignLocalSystemIsoOfFiberwise k hι hφ).inv) (finrank ℝ F) ψ))
    (by simp only [← ConcreteCategory.comp_apply, ← HomologicalComplex.cyclesMap_comp,
      thomPairSignCochainMap_comp_singularCochainComplexMap_coverThomPairMapOfFiberwise,
      Category.assoc])
  rw [thomPairSingularHomologyIsoTwistedHomologyOfIsThomClass_def,
    thomPairSingularHomologyIsoTwistedHomologyOfIsThomClass_def,
    thomPairSingularHomologyIsoTwistedHomology_hom, thomPairSingularHomologyIsoTwistedHomology_hom]
  -- `erw`: `TopPair.singularHomologyMap` is the homology map of `TopPair.singularChainComplexMap`
  -- only after unfolding both abbreviations.
  erw [← HomologicalComplex.homologyMap_comp_assoc, hc, HomologicalComplex.homologyMap_comp_assoc,
    HomologicalComplex.extendHomologyIso_hom_naturality]
  -- `twistedHomologyCoefficientMap` is the homology map of `twistedChainComplexCoefficientMap`.
  rfl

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

/-- **Naturality of the twisted Thom isomorphism of a class along fibrewise isomorphisms.** For a
fibrewise isomorphism `φ b : E'_b ≃ E_b` with continuous total-space map and map of Thom pairs `Φ`,
and a class `U ∈ Hʳ(E, E₀; π^*o(E), k)` whose lift is a Thom class, the Thom isomorphisms
`Hₚ₊ᵣ(E, E₀; k) ≅ Hₚ(B; o(E) ⊗ k)` of `U` and `Hₚ₊ᵣ(E', E'₀; k) ≅ Hₚ(B; o(E') ⊗ k)` of its pull-back
`U'` along `Φ`, read with coefficients in `π'^*o(E')`, satisfy `T_U ∘ Φ_* = ψ_* ∘ T_{U'}`, where
`ψ : o(E') ≅ o(E)` is induced by `φ`. -/
@[reassoc]
theorem thomPairSingularHomologyIsoTwistedHomologyOfClass_hom_naturality_of_fiberwise
    (U : (thomPair F E).twistedCohomology (thomPairSignLocalSystem F E k hι) k (ModuleCat.of k k)
      (finrank ℝ F))
    (hU : IsThomClass F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
      (thomPairSignCohomologyMap F E hι k k (ModuleCat.of k k) (finrank ℝ F) U))
    (p : ℕ) :
    (thomPair F E').singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (ModuleCat.of k k) (p + finrank ℝ F) ≫
      (thomPairSingularHomologyIsoTwistedHomologyOfClass F E hι k U hU p).hom =
    (thomPairSingularHomologyIsoTwistedHomologyOfClass F E' hι k _
        (isThomClass_thomPairSignCohomologyMap_twistedCohomologyMap_thomPairMapOfFiberwise hι hφ k
          hU) p).hom ≫
      twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv p := by
  generalize isThomClass_thomPairSignCohomologyMap_twistedCohomologyMap_thomPairMapOfFiberwise hι hφ
    k hU = hU'
  obtain ⟨ψ, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi (((thomPair F E).twistedCochainComplex (thomPairSignLocalSystem F E k hι) k
      (ModuleCat.of k k)).homologyπ (finrank ℝ F))) U
  have hψ : (thomPair F E').twistedCohomologyCoefficientMap k (ModuleCat.of k k)
        (thomPairSignLocalSystemIsoOfFiberwise k hι hφ).inv (finrank ℝ F)
        (TopPair.twistedCohomologyMap k (ModuleCat.of k k)
          (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
          (thomPairSignLocalSystem F E k hι) (finrank ℝ F)
          ((((thomPair F E).twistedCochainComplex (thomPairSignLocalSystem F E k hι) k
            (ModuleCat.of k k)).homologyπ (finrank ℝ F) ψ))) =
      ((thomPair F E').twistedCochainComplex (thomPairSignLocalSystem F E' k hι) k
        (ModuleCat.of k k)).homologyπ (finrank ℝ F) (HomologicalComplex.cyclesMap
        (TopPair.twistedCochainComplexMap k (ModuleCat.of k k)
            (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
            (thomPairSignLocalSystem F E k hι) ≫
          (thomPair F E').twistedCochainComplexCoefficientMap k (ModuleCat.of k k)
            (thomPairSignLocalSystemIsoOfFiberwise k hι hφ).inv) (finrank ℝ F) ψ) := by
    simp only [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyπ_naturality]
    rw [HomologicalComplex.homologyMap_comp, Category.assoc]
  generalize hV : (thomPair F E').twistedCohomologyCoefficientMap k (ModuleCat.of k k)
    (thomPairSignLocalSystemIsoOfFiberwise k hι hφ).inv (finrank ℝ F)
    (TopPair.twistedCohomologyMap k (ModuleCat.of k k)
      (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
      (thomPairSignLocalSystem F E k hι) (finrank ℝ F)
      (((thomPair F E).twistedCochainComplex (thomPairSignLocalSystem F E k hι) k
        (ModuleCat.of k k)).homologyπ (finrank ℝ F) ψ)) = V at hU'
  rw [hψ] at hV
  subst hV
  rw [thomPairSingularHomologyIsoTwistedHomologyOfClass_eq,
    thomPairSingularHomologyIsoTwistedHomologyOfClass_eq]
  exact thomPairSingularHomologyIsoTwistedHomologyOfIsThomClass_hom_naturality_of_fiberwise
    hι hφ k ψ hU hU' p

/-- **Naturality of the twisted Thom isomorphism along fibrewise isomorphisms.** Let
`φ b : E'_b ≃ E_b` be a fibrewise isomorphism of real vector bundles of rank `r` over `B`, with
continuous total-space map and map of Thom pairs `Φ : (E', E'₀) ⟶ (E, E₀)`, and let `ω` orient the
model fibre. The Thom isomorphisms `Hₚ₊ᵣ(E, E₀; k) ≅ Hₚ(B; o(E) ⊗ k)` and
`Hₚ₊ᵣ(E', E'₀; k) ≅ Hₚ(B; o(E') ⊗ k)` of the Thom classes with coefficients in the orientation
systems (`TauCeti.twistedThomClass`), over any commutative ring `k`, `ℤ` included, commute with
`Φ_*` and with the isomorphism `o(E') ≅ o(E)` induced by `φ`. Neither bundle needs to be
orientable. -/
@[reassoc]
theorem
    thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_hom_naturality_of_fiberwise
    (ω : Orientation ℝ F ι) (p : ℕ) :
    (thomPair F E').singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (ModuleCat.of k k) (p + finrank ℝ F) ≫
      (thomPairSingularHomologyIsoTwistedHomologyOfClass F E hι k (twistedThomClass F E k hι ω)
        (isThomClass_thomPairSignCohomologyMap_twistedThomClass hι ω) p).hom =
    (thomPairSingularHomologyIsoTwistedHomologyOfClass F E' hι k (twistedThomClass F E' k hι ω)
        (isThomClass_thomPairSignCohomologyMap_twistedThomClass hι ω) p).hom ≫
      twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv p := by
  have h := thomPairSingularHomologyIsoTwistedHomologyOfClass_hom_naturality_of_fiberwise
    hι hφ k _ (isThomClass_thomPairSignCohomologyMap_twistedThomClass hι ω) p
  simp only [twistedCohomologyMap_thomPairMapOfFiberwise_twistedThomClass] at h
  exact h

end TauCeti.VectorBundleOrientationCover
