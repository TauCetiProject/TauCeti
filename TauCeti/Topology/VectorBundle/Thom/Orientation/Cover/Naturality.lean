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

Let `E` and `E'` be real vector bundles of rank `r` over the same base `B`, with the same model
fibre, and let `φ b : E'_b ≃ E_b` be a fibrewise isomorphism whose total-space map is continuous.
Its map of Thom pairs `Φ : (E', E'₀) ⟶ (E, E₀)` (`TauCeti.thomPairMapOfFiberwise`) lies over the
identity of `B`, and transporting orientations by `φ` identifies the orientation local systems,
`o(E) ≅ o(E')` (`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`). For every
commutative ring `k`, `ℤ` included, and with no orientation of `E` or `E'`, this file proves that
the Thom isomorphisms `Hₚ₊ᵣ(E, E₀; k) ≅ Hₚ(B; o(E) ⊗ k)` with orientation-twisted coefficients
(`TauCeti.VectorBundleOrientationCover.thomPairSingularHomologyIsoTwistedHomologyOfClass`) are
natural along `φ`: writing `θ` and `θ'` for the Thom isomorphisms of `E` and `E'` and `c` for the
change of coefficients `Hₚ(B; o(E') ⊗ k) ⟶ Hₚ(B; o(E) ⊗ k)` along `o(E') ≅ o(E)`,

`θ ∘ Φ_* = c ∘ θ'`,

where the class defining `θ'` is the pull-back along `Φ` of the class defining `θ`
(`thomPairSingularHomologyIsoTwistedHomologyOfClass_hom_naturality_of_fiberwise`). For the Thom
classes with coefficients in the orientation systems (`TauCeti.twistedThomClass`), which
correspond under `Φ`, this compares the Thom isomorphisms of `E` and `E'` themselves
(`thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_hom_naturality`). Over a
Morse–Bott critical submanifold the relative homology across the critical level is computed by
these Thom isomorphisms of the negative normal bundle, and two choices of data, such as two fibre
metrics or a function and its composite with a diffeomorphism, give negative normal bundles
identified by such a fibrewise isomorphism.

The Thom isomorphism of `E` is induced by a chain map `C(E, E₀; k) ⟶ C(B; o(E) ⊗ k)[r]`
(`TauCeti.VectorBundleOrientationCover.thomPairTwistedChainMap`), the sign coinvariants of the
equivariant cap product with a deck-anti-invariant Thom cocycle `ψ` on the pull-back of `E` to its
orientation double cover. The naturality holds at the level of chains
(`thomPairTwistedChainMap_naturality_of_fiberwise`): the lift `Ψ` of `φ` to the Thom pairs of the
orientation covers (`TauCeti.VectorBundleOrientationCover.coverThomPairMapOfFiberwise`) pulls `ψ`
back to a deck-anti-invariant Thom cocycle of `E'`
(`isSemiInvariantCocycle_cyclesMap_coverThomPairMapOfFiberwise`,
`isThomClass_homologyπ_cyclesMap_coverThomPairMapOfFiberwise`), the equivariant cap products
commute with the push-forwards along `Ψ` and along the induced map of orientation covers
(`TopPair.singularChainsRepMap_comp_singularChainsRepCap`), so their sign coinvariants do
(`TopPair.coinvariantsTwistedChainMap_naturality`), and the identifications of the coinvariants
with the constant coefficients on the Thom pairs and with the orientation systems on the base are
natural along these maps
(`IsQuotientCoveringMap.associatedLocalSystemTrivialIso_hom_naturality_over` and
`associatedLocalSystemSignIso_hom_naturality_of_fiberwise`). In homology this gives the
naturality for every deck-anti-invariant Thom cocycle
(`thomPairSingularHomologyIsoTwistedHomology_hom_naturality_of_fiberwise`); lifting cocycles with
coefficients in `π^*o(E)` commutes with `Φ` and `Ψ`
(`thomPairSignCochainMap_comp_singularCochainComplexMap_coverThomPairMapOfFiberwise`), which gives
the naturality for classes.

## Main results

In the namespace `TauCeti.VectorBundleOrientationCover`:

* `thomPairTwistedChainMap_naturality_of_fiberwise`: the chain-level Thom maps of `E` and of `E'`
  commute with `Φ_*` and the change of coefficients `o(E') ≅ o(E)`.
* `thomPairSingularHomologyIsoTwistedHomology_hom_naturality_of_fiberwise`: the same for the Thom
  isomorphisms of a deck-anti-invariant Thom cocycle and of its pull-back along `Ψ`.
* `thomPairSingularHomologyIsoTwistedHomologyOfClass_hom_naturality_of_fiberwise`: the same for
  the Thom isomorphisms of a class of `Hʳ(E, E₀; π^*o(E), k)` and of its pull-back along `Φ`.
* `thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_hom_naturality`: the same for
  the Thom isomorphisms of the Thom classes with coefficients in the orientation systems.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (the Thom isomorphism and bundle maps) and §12 (the orientation double
  cover).
* E. H. Spanier, *Algebraic Topology*, McGraw-Hill (1966), Chapter 5, Section 7 (the Thom
  isomorphism with local coefficients).
* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer (1982), Sections II.4 and III.1.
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

attribute [local instance] instMulActionUnitsIntCoverThomPairFst

/-- The action `thomPairSndMulAction` of `ℤˣ` on the nonzero vectors of the Thom pair of the
pull-back of a bundle to its orientation cover. -/
local instance instMulActionUnitsIntCoverThomPairSnd : MulAction ℤˣ
    (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).snd :=
  thomPairSndMulAction

/-- The units act continuously on the total space of the Thom pair of the pull-back of a bundle to
its orientation cover. -/
local instance instContinuousConstSMulUnitsIntCoverThomPairFst : ContinuousConstSMul ℤˣ
    (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst :=
  thomPairFstMulAction_continuousConstSMul

/-- The units act continuously on the nonzero vectors of the Thom pair of the pull-back of a bundle
to its orientation cover. -/
local instance instContinuousConstSMulUnitsIntCoverThomPairSnd : ContinuousConstSMul ℤˣ
    (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).snd :=
  thomPairSndMulAction_continuousConstSMul

omit [FiniteDimensional ℝ F] in
/-- The lift `Ψ` of `φ` to the Thom pairs of the orientation covers is equivariant for the copy
`ULift ℤˣ` of the units, acting through `ℤˣ`. -/
private theorem coverThomPairMapOfFiberwise_fst_uliftSmul (u : ULift.{w} ℤˣ)
    (v : (thomPair F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E')).fst) :
    TopPair.Hom.fst (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)
        (u • v) =
      u • TopPair.Hom.fst (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)
        v :=
  coverThomPairMapOfFiberwise_fst_smul hι hφ u.down v

omit [FiniteDimensional ℝ F] in
/-- **Semi-invariant cocycles pull back along the lift of a fibrewise isomorphism.** If a relative
cocycle `ψ` of the Thom pair of the orientation cover of `E` is negated by the deck involution, so
is its pull-back along the lift `Ψ` of `φ` to the Thom pair of the orientation cover of `E'`
(`TauCeti.VectorBundleOrientationCover.coverThomPairMapOfFiberwise`). -/
theorem isSemiInvariantCocycle_cyclesMap_coverThomPairMapOfFiberwise {n : ℕ}
    {ψ : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles n}
    (hψ : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) ψ) :
    TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k)
      (HomologicalComplex.cyclesMap (TopPair.singularCochainComplexMap
        (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)) n ψ) :=
  MonoidHom.comp_id (uliftIntUnitsSign.{w} k) ▸
    hψ.cyclesMap_singularCochainComplexMap _ (MonoidHom.id _)
      (coverThomPairMapOfFiberwise_fst_uliftSmul hι hφ)

/-- On the constant coefficients of the source of the chain-level Thom maps, pushing chains forward
along the map of Thom pairs `Φ` of `φ` is, after the identifications of the constant system with
the local systems of the trivial representation, the change of coefficients along the lift `Ψ` of
`Φ` to the orientation covers followed by the push-forward along `Φ`. -/
private theorem singularChainComplexMap_thomPairMapOfFiberwise_comp_trivialIso_inv :
    TopPair.singularChainComplexMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (ModuleCat.of k k) ≫
      ((thomPair F E).twistedChainComplexConstantIso (ModuleCat.of k k)).inv ≫
      ((thomPair F E).twistedChainComplexCoefficientIso
        ((isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift.associatedLocalSystemTrivialIso
          k k)).inv =
    ((thomPair F E').twistedChainComplexConstantIso (ModuleCat.of k k)).inv ≫
      ((thomPair F E').twistedChainComplexCoefficientIso
        ((isQuotientCoveringMap_coverThomPairMap_fst F E' ι hι).ulift
          |>.associatedLocalSystemTrivialIso k k)).inv ≫
      (thomPair F E').twistedChainComplexCoefficientMap
        ((isQuotientCoveringMap_coverThomPairMap_fst F E' ι hι).ulift.associatedLocalSystemMapOver k
          (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift
          (TopPair.Hom.fst (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ))
          (φ := MonoidHom.id _) (coverThomPairMapOfFiberwise_fst_uliftSmul hι hφ)
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ))
          (congrArg TopPair.Hom.fst
            (coverThomPairMapOfFiberwise_comp_coverThomPairMap (g := ContinuousMap.id B) hι
              hφ)).symm
          (𝟙 (Rep.trivial k (ULift.{w} ℤˣ) k))) ≫
      TopPair.twistedChainComplexMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        ((isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift.associatedLocalSystem k
          (Rep.trivial k (ULift.{w} ℤˣ) k)) := by
  rw [TopPair.twistedChainComplexConstantIso_inv_pair_naturality_assoc,
    TopPair.twistedChainComplexCoefficientIso_inv, TopPair.twistedChainComplexCoefficientIso_inv,
    TopPair.twistedChainComplexMap_naturality,
    ← TopPair.twistedChainComplexCoefficientMap_comp_assoc,
    ← TopPair.twistedChainComplexCoefficientMap_comp_assoc]
  congr 3
  -- What remains is the naturality of the identification of the local system of the trivial
  -- representation with the constant system.
  have h := (isQuotientCoveringMap_coverThomPairMap_fst F E' ι hι).ulift
    |>.associatedLocalSystemTrivialIso_hom_naturality_over k k
      (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift
      (TopPair.Hom.fst (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ))
      (φ := MonoidHom.id _) (coverThomPairMapOfFiberwise_fst_uliftSmul hι hφ)
      (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ))
      (congrArg TopPair.Hom.fst
        (coverThomPairMapOfFiberwise_comp_coverThomPairMap (g := ContinuousMap.id B) hι hφ)).symm
  rw [Iso.eq_inv_comp, ← h, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  exact IsQuotientCoveringMap.associatedLocalSystemBaseChangeIso_hom _ _ _ _ _ _ _ _

/-- Along an equivariant map `y` of quotient covers of the same base over its identity, the change
of coefficients `y^*` on associated local systems commutes with identifications `σ`, `σ'` of the
local systems of a representation `D` with local systems `L`, `L'` on the base, once these are
compared by an isomorphism `s : L ≅ L'` compatible with `y^*`, and with any change `β : A ⟶ D` of
representations. -/
private theorem associatedLocalSystemMapOver_comp_map_comp_pullbackIdIso
    {X X' C : TopCat.{w}} {p : X ⟶ C} {p' : X' ⟶ C} {G : Type w} [Group G] [MulAction G X]
    [MulAction G X'] (hG : IsQuotientCoveringMap p G) (hG' : IsQuotientCoveringMap p' G)
    (y : X' ⟶ X) (hy : ∀ g x, y (g • x) = g • y x) (hz : p' ≫ 𝟙 C = y ≫ p)
    {A D : Rep.{w} k G} (β : A ≅ D) {L L' : LocalCoefficientSystem.{w, w, w} k C}
    (σ : hG.associatedLocalSystem k D ≅ L) (σ' : hG'.associatedLocalSystem k D ≅ L') (s : L ≅ L')
    (h : (hG'.associatedLocalSystemBaseChangeIso k hG y (φ := MonoidHom.id G) hy (𝟙 C) hz D).hom ≫
      (LocalCoefficientSystem.pullback (ContinuousMap.id C)).map σ.hom ≫
      (LocalCoefficientSystem.pullbackIdIso.{w, w, w} C).hom.app L ≫ s.hom = σ'.hom) :
    hG'.associatedLocalSystemMapOver k hG y (φ := MonoidHom.id G) hy (𝟙 C) hz
        (𝟙 (Rep.res (MonoidHom.id G) A)) ≫
      (LocalCoefficientSystem.pullback (TopCat.Hom.hom (𝟙 C))).map
        (((hG.associatedLocalSystemFunctor k).mapIso β) ≪≫ σ).hom ≫
      (LocalCoefficientSystem.pullbackIdIso.{w, w, w} C).hom.app L =
    (((hG'.associatedLocalSystemFunctor k).mapIso β) ≪≫ σ').hom ≫ s.inv := by
  rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom,
    IsQuotientCoveringMap.associatedLocalSystemFunctor_map,
    IsQuotientCoveringMap.associatedLocalSystemFunctor_map, Functor.map_comp, Category.assoc,
    IsQuotientCoveringMap.associatedLocalSystemMapOver_comp_pullback_map_assoc,
    Category.id_comp, ← Category.comp_id (Rep.resMap (MonoidHom.id G) β.hom),
    ← IsQuotientCoveringMap.associatedLocalSystemMap_comp_mapOver, ← h,
    IsQuotientCoveringMap.associatedLocalSystemBaseChangeIso_hom]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- `rfl`: restriction of representations along the identity of `G` is the identity, and
  -- `(𝟙 C).hom` is `ContinuousMap.id C`, both only up to unfolding the definitions
  rfl

/-- On the target of the chain-level Thom maps, pushing chains of the orientation cover of `E'`
forward to the orientation cover of `E` is, after the identifications of the local systems of the
representation `k ⊗ k_sign` with the orientation systems, the change of coefficients
`o(E') ≅ o(E)` induced by `φ`. -/
private theorem associatedTwistedChainMap_comp_twistedChainComplexCoefficientMap_signIso :
    (isQuotientCoveringMap_proj (F := F) (E := E') hι).ulift.associatedTwistedChainMap
        (E := TopCat.of (VectorBundleOrientationCover F E' ι)) (p := TopCat.ofHom projection)
        (F := TopCat.of (VectorBundleOrientationCover F E ι)) (q := TopCat.ofHom projection)
        (isQuotientCoveringMap_proj hι).ulift k (φ := MonoidHom.id _)
        (TopCat.ofHom (map (g := ContinuousMap.id B) hι hφ))
        (fun u p ↦ map_units_smul hι hφ u.down p) (𝟙 (TopCat.of B))
        (by ext p; exact (proj_map (g := ContinuousMap.id B) hι hφ p).symm)
        (𝟙 (Rep.trivial k (ULift.{w} ℤˣ) k ⊗
          Rep.of (Representation.ofLinearCharacter (uliftIntUnitsSign k)))) ≫
      twistedChainComplexCoefficientMap
        ((((isQuotientCoveringMap_proj hι).ulift.associatedLocalSystemFunctor
            (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
            k).mapIso
          (λ_ _ ≪≫ Rep.mkIso (Representation.ofLinearCharacterEquivOfDistribMulAction
            (uliftIntUnitsSign k) fun _ _ ↦ by simp [Units.smul_def]))) ≪≫
          associatedLocalSystemSignIso hι k).hom =
    twistedChainComplexCoefficientMap
        ((((isQuotientCoveringMap_proj hι).ulift.associatedLocalSystemFunctor
            (E := TopCat.of (VectorBundleOrientationCover F E' ι)) (p := TopCat.ofHom projection)
            k).mapIso
          (λ_ _ ≪≫ Rep.mkIso (Representation.ofLinearCharacterEquivOfDistribMulAction
            (uliftIntUnitsSign k) fun _ _ ↦ by simp [Units.smul_def]))) ≪≫
          associatedLocalSystemSignIso hι k).hom ≫
      twistedChainComplexCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv := by
  rw [IsQuotientCoveringMap.associatedTwistedChainMap_def, Category.assoc,
    twistedChainComplexMap_naturality, twistedChainComplexMap_id,
    ← twistedChainComplexCoefficientMap_comp, ← twistedChainComplexCoefficientMap_comp,
    ← twistedChainComplexCoefficientMap_comp]
  congr 1
  exact associatedLocalSystemMapOver_comp_map_comp_pullbackIdIso k _ _ _ _ _ _ _ _ _
    (associatedLocalSystemSignIso_hom_naturality_of_fiberwise hι k hι hφ)

omit [FiniteDimensional ℝ F] in
/-- The lift `Ψ` of `φ` to the Thom pairs of the orientation covers lies over the map of
orientation covers induced by `φ`. -/
private theorem coverThomPairMapOfFiberwise_fst_comp_thomPairProj :
    TopPair.Hom.fst (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ) ≫
        thomPairProj F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E) =
      thomPairProj F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E') ≫
        TopCat.ofHom (map (g := ContinuousMap.id B) hι hφ) :=
  TopCat.ext fun v ↦ by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    -- `erw`: the carriers of the Thom pairs are the total spaces only up to unfolding `thomPair`
    erw [thomPairProj_apply, thomPairProj_apply]
    exact coverThomPairMapOfFiberwise_fst_proj (g := ContinuousMap.id B) hι hφ v

/-- **Naturality of the chain-level Thom map with coefficients in the orientation system.** Let
`φ b : E'_b ≃ E_b` be a fibrewise isomorphism of real vector bundles over `B` with continuous
total-space map, with map of Thom pairs `Φ : (E', E'₀) ⟶ (E, E₀)`
(`TauCeti.thomPairMapOfFiberwise`) and lift `Ψ` to the Thom pairs of the pull-backs to the
orientation double covers (`TauCeti.VectorBundleOrientationCover.coverThomPairMapOfFiberwise`).
For a relative cocycle `ψ` of the Thom pair of the orientation cover of `E` which the deck
involution negates, pushing chains forward along `Φ` and applying the chain-level Thom map
`C(E, E₀; k) ⟶ C(B; o(E) ⊗ k)[r]` of `ψ` is applying the chain-level Thom map
`C(E', E'₀; k) ⟶ C(B; o(E') ⊗ k)[r]` of the pull-back `Ψ^*ψ` and then changing coefficients
along the isomorphism `o(E') ≅ o(E)` induced by `φ`
(`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`). This holds over every
commutative ring `k`, with no orientation of `E` or `E'`. -/
theorem thomPairTwistedChainMap_naturality_of_fiberwise
    {ψ : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles (finrank ℝ F)}
    (hψ : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) ψ) :
    TopPair.singularChainComplexMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (ModuleCat.of k k) ≫ thomPairTwistedChainMap F E hι k hψ =
      thomPairTwistedChainMap F E' hι k
          (isSemiInvariantCocycle_cyclesMap_coverThomPairMapOfFiberwise hι hφ k hψ) ≫
        HomologicalComplex.extendMap
          (twistedChainComplexCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv)
          (ComplexShape.embeddingDownNatAdd (finrank ℝ F)) := by
  -- Descend the naturality of the equivariant cap products along `Ψ` through the sign
  -- coinvariants.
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
    (coverThomPairMapOfFiberwise_fst_uliftSmul hι hφ)
    (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
    (congrArg TopPair.Hom.fst
      (coverThomPairMapOfFiberwise_comp_coverThomPairMap (g := ContinuousMap.id B) hι hφ)).symm
    (TopCat.ofHom (map (g := ContinuousMap.id B) hι hφ)) (fun u p ↦ map_units_smul hι hφ u.down p)
    (𝟙 (TopCat.of B)) (by ext p; exact (proj_map (g := ContinuousMap.id B) hι hφ p).symm)
    (TauCeti.singularChainsRepMap k _ (TopCat.ofHom (map (g := ContinuousMap.id B) hι hφ))
      (fun u p ↦ map_units_smul hι hφ u.down p))
    (fun m c ↦ singularChainsRepMap_f_hom_apply (k := k) (G := ULift.{w} ℤˣ) _ _ m c)
    (TopPair.singularChainsRepCap
        (thomPair F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E'))
        (p₀ := thomPairProj F _) (fun _ ↦ thomPairProj_smul _) (uliftIntUnitsSign k)
        (isSemiInvariantCocycle_cyclesMap_coverThomPairMapOfFiberwise hι hφ k hψ)
        (fun _ ↦ thomPair_map_smul _))
    (TopPair.singularChainsRepCap
        (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        (p₀ := thomPairProj F _) (fun _ ↦ thomPairProj_smul _) (uliftIntUnitsSign k) hψ
        (fun _ ↦ thomPair_map_smul _))
    (TopPair.singularChainsRepMap k _ (fun _ ↦ thomPair_map_smul _) (fun _ ↦ thomPair_map_smul _)
      (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)
      (coverThomPairMapOfFiberwise_fst_uliftSmul hι hφ))
    -- `rfl`: the two sides agree up to the instance arguments of the relative chains
    ((TopPair.singularChainsRepπ_comp_singularChainsRepMap _ _ _ _).trans
      (by rw [singularChainsRepMap_def]; rfl))
    (TopPair.singularChainsRepMap_comp_singularChainsRepCap _ _ _ _ _ _ _ _
      (coverThomPairMapOfFiberwise_fst_comp_thomPairProj hι hφ) _ hψ)
  rw [thomPairTwistedChainMap_def, thomPairTwistedChainMap_def,
    reassoc_of% singularChainComplexMap_thomPairMapOfFiberwise_comp_trivialIso_inv hι hφ k,
    ← reassoc_of% hnat]
  simp only [Category.assoc]
  rw [ComplexShape.Embedding.extendFunctor_map, ComplexShape.Embedding.extendFunctor_map,
    ← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
    twistedChainComplexCoefficientIso_hom, twistedChainComplexCoefficientIso_hom,
    associatedTwistedChainMap_comp_twistedChainComplexCoefficientMap_signIso hι hφ k]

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

/-- **Naturality of the Thom isomorphism with coefficients in the orientation system, from a
semi-invariant Thom cocycle.** For a fibrewise isomorphism `φ b : E'_b ≃ E_b` with map of Thom
pairs `Φ` and lift `Ψ` to the Thom pairs of the orientation covers, and a relative cocycle `ψ` of
the Thom pair of the orientation cover of `E` which the deck involution negates and whose class is
a Thom class, the Thom isomorphism `Hₚ₊ᵣ(E, E₀; k) ≅ Hₚ(B; o(E) ⊗ k)` of `ψ` and the Thom
isomorphism `Hₚ₊ᵣ(E', E'₀; k) ≅ Hₚ(B; o(E') ⊗ k)` of `Ψ^*ψ` correspond under `Φ_*` and the change
of coefficients along `o(E') ≅ o(E)`. -/
theorem thomPairSingularHomologyIsoTwistedHomology_hom_naturality_of_fiberwise
    {ψ : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles (finrank ℝ F)}
    (hψ : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) ψ)
    (hu : IsThomClass F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
      ((TopPair.singularCochainComplex
        (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ (finrank ℝ F) ψ)) (p : ℕ) :
    TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (ModuleCat.of k k) (p + finrank ℝ F) ≫
      (thomPairSingularHomologyIsoTwistedHomology F E hι k hψ hu p).hom =
    (thomPairSingularHomologyIsoTwistedHomology F E' hι k
        (isSemiInvariantCocycle_cyclesMap_coverThomPairMapOfFiberwise hι hφ k hψ)
        (isThomClass_homologyπ_cyclesMap_coverThomPairMapOfFiberwise hι hφ k hu) p).hom ≫
      twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv p := by
  rw [thomPairSingularHomologyIsoTwistedHomology_hom,
    thomPairSingularHomologyIsoTwistedHomology_hom, Category.assoc,
    ← HomologicalComplex.extendHomologyIso_hom_naturality,
    ← HomologicalComplex.homologyMap_comp_assoc,
    thomPairTwistedChainMap_naturality_of_fiberwise,
    HomologicalComplex.homologyMap_comp_assoc]

/-- Lifting a cocycle of `(E, E₀)` with coefficients in `π^*o(E)` to the orientation cover of `E`
and pulling it back along the lift `Ψ` of `φ` is pulling it back along `Φ`, reading it with
coefficients in `π'^*o(E')` and lifting it to the orientation cover of `E'`. -/
private theorem cyclesMap_coverThomPairMapOfFiberwise_cyclesMap_thomPairSignCochainMap
    (ψ : ((thomPair F E).twistedCochainComplex (thomPairSignLocalSystem F E k hι) k
      (ModuleCat.of k k)).cycles (finrank ℝ F)) :
    HomologicalComplex.cyclesMap (TopPair.singularCochainComplexMap
        (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)) (finrank ℝ F)
        (HomologicalComplex.cyclesMap (thomPairSignCochainMap F E hι k k (ModuleCat.of k k))
          (finrank ℝ F) ψ) =
      HomologicalComplex.cyclesMap (thomPairSignCochainMap F E' hι k k (ModuleCat.of k k))
        (finrank ℝ F)
        (HomologicalComplex.cyclesMap
          ((thomPair F E').twistedCochainComplexCoefficientMap k (ModuleCat.of k k)
            (thomPairSignLocalSystemIsoOfFiberwise k hι hφ).inv) (finrank ℝ F)
          (HomologicalComplex.cyclesMap
            (TopPair.twistedCochainComplexMap k (ModuleCat.of k k)
              (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
              (thomPairSignLocalSystem F E k hι)) (finrank ℝ F) ψ)) := by
  have h := congrArg (fun f ↦ HomologicalComplex.cyclesMap f (finrank ℝ F))
    (thomPairSignCochainMap_comp_singularCochainComplexMap_coverThomPairMapOfFiberwise hι hφ k k
      (ModuleCat.of k k))
  simp only [HomologicalComplex.cyclesMap_comp] at h
  exact ConcreteCategory.congr_hom h ψ

/-- The isomorphism `thomPairSingularHomologyIsoTwistedHomology` depends on the semi-invariant
Thom cocycle only through the cocycle itself. -/
private theorem thomPairSingularHomologyIsoTwistedHomology_congr
    {φ φ' : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles (finrank ℝ F)} (h : φ = φ')
    (hφ : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) φ)
    (hφ' : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) φ')
    (hu : IsThomClass F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
      ((TopPair.singularCochainComplex
        (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ (finrank ℝ F) φ))
    (hu' : IsThomClass F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
      ((TopPair.singularCochainComplex
        (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ (finrank ℝ F) φ')) (p : ℕ) :
    thomPairSingularHomologyIsoTwistedHomology F E hι k hφ hu p =
      thomPairSingularHomologyIsoTwistedHomology F E hι k hφ' hu' p := by
  subst h
  rfl

/-- The isomorphism `thomPairSingularHomologyIsoTwistedHomologyOfClass` depends on the class only
through the class itself. -/
private theorem thomPairSingularHomologyIsoTwistedHomologyOfClass_congr
    {U U' : (thomPair F E).twistedCohomology (thomPairSignLocalSystem F E k hι) k
      (ModuleCat.of k k) (finrank ℝ F)} (h : U = U')
    (hU : IsThomClass F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
      (thomPairSignCohomologyMap F E hι k k (ModuleCat.of k k) (finrank ℝ F) U))
    (hU' : IsThomClass F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
      (thomPairSignCohomologyMap F E hι k k (ModuleCat.of k k) (finrank ℝ F) U')) (p : ℕ) :
    thomPairSingularHomologyIsoTwistedHomologyOfClass F E hι k U hU p =
      thomPairSingularHomologyIsoTwistedHomologyOfClass F E hι k U' hU' p := by
  subst h
  rfl

/-- Naturality of `thomPairSingularHomologyIsoTwistedHomologyOfClass` along `φ`, for classes `U` of
`E` and `U'` of `E'` represented by a twisted cocycle `ψ` and by its pull-back along `Φ`, read with
coefficients in `π'^*o(E')`. -/
private theorem thomPairSingularHomologyIsoTwistedHomologyOfClass_hom_naturality_aux
    {U : (thomPair F E).twistedCohomology (thomPairSignLocalSystem F E k hι) k (ModuleCat.of k k)
      (finrank ℝ F)}
    (hU : IsThomClass F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
      (thomPairSignCohomologyMap F E hι k k (ModuleCat.of k k) (finrank ℝ F) U))
    {U' : (thomPair F E').twistedCohomology (thomPairSignLocalSystem F E' k hι) k
      (ModuleCat.of k k) (finrank ℝ F)}
    (hU' : IsThomClass F ((projection : C(VectorBundleOrientationCover F E' ι, B)) *ᵖ E')
      (thomPairSignCohomologyMap F E' hι k k (ModuleCat.of k k) (finrank ℝ F) U'))
    (ψ : ((thomPair F E).twistedCochainComplex (thomPairSignLocalSystem F E k hι) k
      (ModuleCat.of k k)).cycles (finrank ℝ F))
    (hψ : ((thomPair F E).twistedCochainComplex (thomPairSignLocalSystem F E k hι) k
      (ModuleCat.of k k)).homologyπ (finrank ℝ F) ψ = U)
    (hψ' : ((thomPair F E').twistedCochainComplex (thomPairSignLocalSystem F E' k hι) k
      (ModuleCat.of k k)).homologyπ (finrank ℝ F)
        (HomologicalComplex.cyclesMap
          ((thomPair F E').twistedCochainComplexCoefficientMap k (ModuleCat.of k k)
            (thomPairSignLocalSystemIsoOfFiberwise k hι hφ).inv) (finrank ℝ F)
          (HomologicalComplex.cyclesMap
            (TopPair.twistedCochainComplexMap k (ModuleCat.of k k)
              (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
              (thomPairSignLocalSystem F E k hι)) (finrank ℝ F) ψ)) = U') (p : ℕ) :
    TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (ModuleCat.of k k) (p + finrank ℝ F) ≫
      (thomPairSingularHomologyIsoTwistedHomologyOfClass F E hι k U hU p).hom =
    (thomPairSingularHomologyIsoTwistedHomologyOfClass F E' hι k U' hU' p).hom ≫
      twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv p := by
  subst hψ hψ'
  rw [thomPairSingularHomologyIsoTwistedHomologyOfClass_eq,
    thomPairSingularHomologyIsoTwistedHomologyOfClass_eq,
    thomPairSingularHomologyIsoTwistedHomologyOfIsThomClass_def,
    thomPairSingularHomologyIsoTwistedHomologyOfIsThomClass_def,
    thomPairSingularHomologyIsoTwistedHomology_hom_naturality_of_fiberwise,
    thomPairSingularHomologyIsoTwistedHomology_congr hι k
      (cyclesMap_coverThomPairMapOfFiberwise_cyclesMap_thomPairSignCochainMap hι hφ k ψ)]

/-- **Twisted Thom classes pull back along fibrewise isomorphisms.** If the lift to the orientation
cover of a class `U ∈ Hʳ(E, E₀; π^*o(E), k)` is a Thom class, so is the lift of its pull-back along
the map of Thom pairs `Φ` of `φ`, read with coefficients in `π'^*o(E')`. -/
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
  convert hU.coverThomPairMapOfFiberwise (g := ContinuousMap.id B) hι hφ using 1
  exact (ConcreteCategory.congr_hom
    (thomPairSignCohomologyMap_comp_singularCohomologyMap_coverThomPairMapOfFiberwise hι hφ k k
      (ModuleCat.of k k) (finrank ℝ F)) U).symm

/-- **Naturality of the Thom isomorphism with coefficients in the orientation system.** Let
`φ b : E'_b ≃ E_b` be a fibrewise isomorphism of real vector bundles of rank `r` over `B` with
continuous total-space map and map of Thom pairs `Φ : (E', E'₀) ⟶ (E, E₀)`
(`TauCeti.thomPairMapOfFiberwise`), and let `k` be any commutative ring, `ℤ` included. Let
`U ∈ Hʳ(E, E₀; π^*o(E), k)` be a class whose lift to the orientation cover is a Thom class, and
`U'` its pull-back along `Φ`, read with coefficients in `π'^*o(E')`. Then the Thom isomorphisms
`Hₚ₊ᵣ(E, E₀; k) ≅ Hₚ(B; o(E) ⊗ k)` of `U` and `Hₚ₊ᵣ(E', E'₀; k) ≅ Hₚ(B; o(E') ⊗ k)` of `U'`
correspond: `Φ_*` on the left and the change of coefficients along the isomorphism `o(E') ≅ o(E)`
induced by `φ` (`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`) on the right
make the square commute. No orientation of `E` or `E'` is needed. -/
theorem thomPairSingularHomologyIsoTwistedHomologyOfClass_hom_naturality_of_fiberwise
    (U : (thomPair F E).twistedCohomology (thomPairSignLocalSystem F E k hι) k (ModuleCat.of k k)
      (finrank ℝ F))
    (hU : IsThomClass F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
      (thomPairSignCohomologyMap F E hι k k (ModuleCat.of k k) (finrank ℝ F) U)) (p : ℕ) :
    TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (ModuleCat.of k k) (p + finrank ℝ F) ≫
      (thomPairSingularHomologyIsoTwistedHomologyOfClass F E hι k U hU p).hom =
    (thomPairSingularHomologyIsoTwistedHomologyOfClass F E' hι k
        ((thomPair F E').twistedCohomologyCoefficientMap k (ModuleCat.of k k)
          (thomPairSignLocalSystemIsoOfFiberwise k hι hφ).inv (finrank ℝ F)
          (TopPair.twistedCohomologyMap k (ModuleCat.of k k)
            (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
            (thomPairSignLocalSystem F E k hι) (finrank ℝ F) U))
        (isThomClass_thomPairSignCohomologyMap_twistedCohomologyMap_thomPairMapOfFiberwise hι hφ k
          hU) p).hom ≫
      twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv p := by
  -- Represent `U` by a cocycle `ψ`; the pull-back of `ψ` along `Φ`, read with coefficients in
  -- `π'^*o(E')`, represents the pull-back of `U`.
  obtain ⟨ψ, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi (((thomPair F E).twistedCochainComplex (thomPairSignLocalSystem F E k hι)
      k (ModuleCat.of k k)).homologyπ (finrank ℝ F))) U
  refine thomPairSingularHomologyIsoTwistedHomologyOfClass_hom_naturality_aux hι hφ k _ _ ψ rfl ?_ p
  refine (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    ((thomPair F E').twistedCochainComplexCoefficientMap k (ModuleCat.of k k)
      (thomPairSignLocalSystemIsoOfFiberwise k hι hφ).inv) (finrank ℝ F)) _).symm.trans ?_
  exact congrArg _ (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (TopPair.twistedCochainComplexMap k (ModuleCat.of k k)
      (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) (thomPairSignLocalSystem F E k hι))
    (finrank ℝ F)) ψ).symm

/-- **Naturality of the Thom isomorphism of the twisted Thom classes.** For a fibrewise isomorphism
`φ b : E'_b ≃ E_b` with map of Thom pairs `Φ`, the Thom isomorphisms
`Hₚ₊ᵣ(E, E₀; k) ≅ Hₚ(B; o(E) ⊗ k)` and `Hₚ₊ᵣ(E', E'₀; k) ≅ Hₚ(B; o(E') ⊗ k)` of the Thom classes
with coefficients in the orientation systems (`TauCeti.twistedThomClass`), normalized by the same
orientation `ω` of the model fibre, correspond under `Φ_*` and the change of coefficients along
`o(E') ≅ o(E)`, over every commutative ring `k`. -/
theorem thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_hom_naturality
    (ω : Orientation ℝ F ι) (p : ℕ) :
    TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (ModuleCat.of k k) (p + finrank ℝ F) ≫
      (thomPairSingularHomologyIsoTwistedHomologyOfClass F E hι k (twistedThomClass F E k hι ω)
        (isThomClass_thomPairSignCohomologyMap_twistedThomClass hι ω) p).hom =
    (thomPairSingularHomologyIsoTwistedHomologyOfClass F E' hι k (twistedThomClass F E' k hι ω)
        (isThomClass_thomPairSignCohomologyMap_twistedThomClass hι ω) p).hom ≫
      twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv p := by
  rw [thomPairSingularHomologyIsoTwistedHomologyOfClass_hom_naturality_of_fiberwise,
    thomPairSingularHomologyIsoTwistedHomologyOfClass_congr hι k
      (twistedCohomologyMap_thomPairMapOfFiberwise_twistedThomClass k hι hφ ω)]

end TauCeti.VectorBundleOrientationCover
