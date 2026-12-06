/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Descent

/-!
# The descended Thom map on chains lifted to the orientation cover

Let `E → B` be a real vector bundle of rank `r`, `B'` its orientation double cover, `E'` the
pull-back of `E` to `B'`, `q : (E', E'₀) ⟶ (E, E₀)` the map of Thom pairs and `k` a commutative
ring. For a relative cocycle `φ` of degree `r` of `(E', E'₀)` which the deck involution negates,
the Thom isomorphism with orientation-twisted coefficients
`Hₚ₊ᵣ(E, E₀; k) ≅ Hₚ(B; o(E) ⊗ k)` of `TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Descent`
is induced by a chain map `C(E, E₀; k) ⟶ C(B; o(E) ⊗ k)[r]`
(`TauCeti.VectorBundleOrientationCover.thomPairTwistedChainMap`), defined by descending the
equivariant cap product with `φ` through tensor coinvariants. This file computes that chain map
explicitly on the chains that come from `(E', E'₀)`.

Let `S : C(B'; k) ⟶ C(B; o(E) ⊗ k)` be the chain map sending a simplex `τ` of `B'` with coefficient
`a` to the simplex `p ∘ τ` of `B`, with the coefficient of `o(E)` whose value at the initial
orientation of `τ` is `a` (`TauCeti.VectorBundleOrientationCover.coverSignChainMap`). Then the
descended Thom map, precomposed with the push-forward `q_* : C(E', E'₀; k) ⟶ C(E, E₀; k)`, is
capping with `φ`, pushing forward along `E' ⟶ B'` and applying `S`
(`singularChainComplexMap_coverThomPairMap_comp_thomPairTwistedChainMap`):

`thomPairTwistedChainMap φ (q_* x) = S(π'_*(x ⌢ φ))`,  up to the sign `(-1)^(r p)` of
`TopPair.pushforwardCapChainMap` in degree `p + r`.

Every relative chain of `(E, E₀)` is such a push-forward
(`epi_singularChainComplexMap_coverThomPairMap`, an instance of
`TopPair.epi_singularChainComplexMap_of_isQuotientCoveringMap`), since the relative chains of
`(E, E₀)` are the coinvariants of those of `(E', E'₀)` under the deck involution. So this formula
determines the descended Thom map, and with it the Thom isomorphism with orientation-twisted
coefficients, through an ordinary cap product on `E'`. In particular the comparison with the
homology Thom map `x ↦ π_*(x ⌢ U)` of `TauCeti.twistedHomologyThomMap` reduces to a computation on
lifted chains.

The proof unwinds the three identifications in the definition of `thomPairTwistedChainMap`. On the
source, the class of `1 ⊗ x` in the coinvariants `(k ⊗ C(E', E'₀; k))_{ℤˣ}` is `q_* x`, read
through the identification of the local system of the trivial representation with the constant
system `k`
(`TopPair.coinvariantsTensorMkChainMap_comp_coinvariantsTensorSingularChainsRepIsoTwisted_hom`). On
the target, the class of `1 ⊗ (a ⊗ τ)` in `(k ⊗ (k_sign ⊗ C(B'; k)))_{ℤˣ}` is `S(a τ)`, read
through the identification of the local system of `k ⊗ k_sign` with `o(E)`. Between them, taking
coinvariants commutes with the equivariant cap product, and forgetting the action turns the
equivariant cap product into `TopPair.pushforwardCapChainMap`
(`TopPair.map_singularChainsRepCap_comp_singularChainsRepTwistExtendForget₂Iso_hom`).

## Main results

In the namespace `TauCeti.VectorBundleOrientationCover`:

* `singularChainComplexMap_coverThomPairMap_comp_thomPairTwistedChainMap`: on chains pushed forward
  from `(E', E'₀)`, the descended Thom map is the pushed-forward cap product followed by
  `coverSignChainMap`.
* `epi_singularChainComplexMap_coverThomPairMap`: every relative chain of `(E, E₀)` is pushed
  forward from `(E', E'₀)`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 and §12.
* E. H. Spanier, *Algebraic Topology*, McGraw-Hill (1966), Chapter 5, Section 7.
* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer (1982), Section II.2.
-/

public section

noncomputable section

open Bundle CategoryTheory Module MonoidalCategory TauCeti.LocalCoefficientSystem
open scoped TensorProduct Simplicial

namespace TauCeti.VectorBundleOrientationCover

universe w

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] {ι : Type} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F)
  (k : Type w) [CommRing k]

/-- The action of `ℤˣ` on the total space of the Thom pair of the orientation cover, lifted from the
deck involution (`TauCeti.VectorBundleOrientationCover.thomPairFstMulAction`). -/
local instance instMulActionCoverThomPairFst : MulAction ℤˣ
    (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst :=
  thomPairFstMulAction

/-- The action of `ℤˣ` on the nonzero vectors of the Thom pair of the orientation cover
(`TauCeti.VectorBundleOrientationCover.thomPairSndMulAction`). -/
local instance instMulActionCoverThomPairSnd : MulAction ℤˣ
    (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).snd :=
  thomPairSndMulAction

/-- The units act continuously on the total space of the Thom pair of the orientation cover. -/
local instance instContinuousConstSMulCoverThomPairFst : ContinuousConstSMul ℤˣ
    (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst :=
  thomPairFstMulAction_continuousConstSMul

/-- The units act continuously on the nonzero vectors of the Thom pair of the orientation cover. -/
local instance instContinuousConstSMulCoverThomPairSnd : ContinuousConstSMul ℤˣ
    (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).snd :=
  thomPairSndMulAction_continuousConstSMul

/-- The identification of the local system of `k ⊗ k_sign` with the orientation local system sends
the class of `(1 ⊗ a) ⊗ r[o]` to the element whose value at the orientation `o` is `r * a`. -/
private theorem signLocalSystemObjEquiv_coinvariantsTensorMk_trivial_tensor
    {x : FundamentalGroupoid (TopCat.of B)}
    (o : (TopCat.ofHom (projection (F := F) (E := E) (ι := ι))) ⁻¹' {x.as}) (a r : k) :
    (signLocalSystemObjEquiv (F := F) (E := E) hι x
      ((((((isQuotientCoveringMap_proj hι).ulift.associatedLocalSystemFunctor
            (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
            k).mapIso
          (λ_ _ ≪≫ Rep.mkIso (Representation.ofLinearCharacterEquivOfDistribMulAction
            (uliftIntUnitsSign k) fun _ _ ↦ by simp [Units.smul_def]))) ≪≫
          associatedLocalSystemSignIso hι k).hom.app x).hom
        (Rep.coinvariantsTensorMk (Rep.trivial k (ULift.{w} ℤˣ) k ⊗
            Rep.of (Representation.ofLinearCharacter (uliftIntUnitsSign k)))
          (Rep.of (IsQuotientCoveringMap.fiberRepresentation
            (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
            (isQuotientCoveringMap_proj hι).ulift k x.as)) ((1 : k) ⊗ₜ[k] a)
          (Finsupp.single o r))) : _ → k) o = r * a := by
  have hg : ((λ_ (Rep.of (Representation.ofLinearCharacter (uliftIntUnitsSign k))) ≪≫
      Rep.mkIso (Representation.ofLinearCharacterEquivOfDistribMulAction
        (uliftIntUnitsSign k) fun _ _ ↦ by simp [Units.smul_def])).hom.hom ((1 : k) ⊗ₜ[k] a)) =
      a := by
    simp
  -- `Eq.trans` and `congrArg` steps rather than `rw`: the coefficient identification goes through
  -- `Rep.ofDistribMulAction k G k`, which is `Rep.of (Representation.ofDistribMulAction k G k)`
  -- only up to unfolding, so the goal is not type-correct at instance transparency.
  refine Eq.trans ?_ ((associatedLocalSystemSignIso_hom_app_coinvariantsTensorMk hι k o a r))
  refine congrArg (fun v ↦ (signLocalSystemObjEquiv (F := F) (E := E) hι x
    (((associatedLocalSystemSignIso hι k).hom.app x).hom v) : _ → k) o) ?_
  refine (IsQuotientCoveringMap.associatedLocalSystemMap_app_coinvariantsTensorMk
    _ k _ x _ _).trans ?_
  rw [hg]
  -- `Rep.ofDistribMulAction k G k` is `Rep.of (Representation.ofDistribMulAction k G k)` by
  -- definition
  rfl

private theorem coinvariantsTensorMkChainMap_comp_sign :
    HomologicalComplex.coinvariantsTensorMkChainMap
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter
          (uliftIntUnitsSign k)))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k (TopCat.of (VectorBundleOrientationCover F E ι))
            (ULift.{w} ℤˣ))) ≫
      ((Functor.mapHomologicalComplexCompIso
          (Rep.tensorLeftCompCoinvariantsTensorObjIso (Rep.trivial k (ULift.{w} ℤˣ) k)
            (Rep.of (Representation.ofLinearCharacter (uliftIntUnitsSign k)))) _).app
          (TauCeti.singularChainsRep k (TopCat.of (VectorBundleOrientationCover F E ι))
            (ULift.{w} ℤˣ)) ≪≫
        (isQuotientCoveringMap_proj hι).ulift.coinvariantsTensorSingularChainsRepIsoTwisted k
          (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
          (Rep.trivial k (ULift.{w} ℤˣ) k ⊗
            Rep.of (Representation.ofLinearCharacter (uliftIntUnitsSign k)))).hom ≫
      (twistedChainComplexCoefficientIso
        ((((isQuotientCoveringMap_proj hι).ulift.associatedLocalSystemFunctor
            (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
            k).mapIso
          (λ_ _ ≪≫ Rep.mkIso (Representation.ofLinearCharacterEquivOfDistribMulAction
            (uliftIntUnitsSign k) fun _ _ ↦ by simp [Units.smul_def]))) ≪≫
          associatedLocalSystemSignIso hι k)).hom =
    (singularChainsRepTwistForget₂Iso k (TopCat.of (VectorBundleOrientationCover F E ι))
        (uliftIntUnitsSign k)).hom ≫ coverSignChainMap F E ι hι k := by
  ext n : 1
  refine singularChainsRepTwist_hom_ext k _ _ n fun a τ ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, Iso.trans_hom]
  have h1 : (((Functor.mapHomologicalComplexCompIso
        (Rep.tensorLeftCompCoinvariantsTensorObjIso (Rep.trivial k (ULift.{w} ℤˣ) k)
          (Rep.of (Representation.ofLinearCharacter (uliftIntUnitsSign k))))
        (ComplexShape.down ℕ)).app
        (TauCeti.singularChainsRep k (TopCat.of (VectorBundleOrientationCover F E ι))
          (ULift.{w} ℤˣ))).hom.f n).hom
      (((HomologicalComplex.coinvariantsTensorMkChainMap
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter
          (uliftIntUnitsSign k)))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k (TopCat.of (VectorBundleOrientationCover F E ι))
            (ULift.{w} ℤˣ)))).f n).hom (a ⊗ₜ[k] simplexChain τ 1)) =
      Rep.coinvariantsTensorMk (Rep.trivial k (ULift.{w} ℤˣ) k ⊗
          Rep.of (Representation.ofLinearCharacter (uliftIntUnitsSign k)))
        (Rep.of (singularChainsRepresentation k (TopCat.of (VectorBundleOrientationCover F E ι))
          (ULift.{w} ℤˣ) n)) ((1 : k) ⊗ₜ[k] a) (simplexChain τ 1) := by
    simp only [Iso.app_hom, Functor.mapHomologicalComplexCompIso_hom_app_f,
      Rep.tensorLeftCompCoinvariantsTensorObjIso_hom_app,
      HomologicalComplex.coinvariantsTensorMkChainMap_f_hom_apply]
    -- the associator `k ⊗ (k_sign ⊗ C) ≅ (k ⊗ k_sign) ⊗ C` sends `1 ⊗ (a ⊗ τ)` to `(1 ⊗ a) ⊗ τ`,
    -- and both classes are formed by the same quotient map
    rfl
  rw [h1, IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk,
    twistedChainComplexCoefficientIso_hom]
  refine (twistedChainComplexCoefficientMap_f_ι_apply _ n _ _).trans ?_
  have h2 : ((singularChainsRepTwistForget₂Iso k (TopCat.of (VectorBundleOrientationCover F E ι))
      (uliftIntUnitsSign k)).hom.f n).hom (a ⊗ₜ[k] simplexChain τ 1) = simplexChain τ a := by
    rw [singularChainsRepTwistForget₂Iso_hom_f]
    exact (TensorProduct.lid_tmul (R := k) (simplexChain τ (1 : k)) a).trans
      (simplexChain_eq_smul τ a).symm
  rw [h2, coverSignChainMap_f_simplexChain]
  refine congrArg (ιTwistedChainComplex (signLocalSystem F E k hι) n _).hom ?_
  -- Both sides are compared through evaluation at the initial sheet of `τ`. The evaluation
  -- lemmas are composed with `Eq.trans` rather than `rw`: the fibres of `o(E)` here sit over
  -- `initialVertex` of `p ∘ τ`, the evaluation lemmas over `FundamentalGroupoid.mk`, and the
  -- coefficient identification through `Rep.ofDistribMulAction`, which agree only up to
  -- unfolding, so the goal is not type-correct at instance transparency and `rw` finds no pattern.
  refine (liftFiberEquiv hι (initialSheet (p := TopCat.ofHom projection) τ).val rfl).injective ?_
  refine ((liftFiberEquiv_apply hι _ _ _).trans
    ((signLocalSystemObjEquiv_coinvariantsTensorMk_trivial_tensor hι k _ a 1).trans
      (one_mul a))).trans ?_
  refine ((liftFiberEquiv_apply hι _ _ _).trans ?_).symm
  -- `erw`: the fibre of `o(E)` over `initialVertex` of `p ∘ τ` is only definitionally the fibre
  -- over the projection of the initial sheet of `τ`
  erw [LinearEquiv.apply_symm_apply]
  exact (signFiberEquiv_apply _ _ _ _).symm.trans
    ((signFiberEquiv deck_ne_self (fun _ _ h ↦ eq_or_eq_deck hι h)
      (initialSheet (p := TopCat.ofHom projection) τ)).apply_symm_apply a)

variable (F E) in
/-- **The descended Thom map on lifted chains.** For a relative cocycle `φ` of degree `r` of the
Thom pair `(E', E'₀)` of the pull-back of `E` to its orientation double cover, which the deck
involution negates, the chain-level Thom map `thomPairTwistedChainMap` applied to the push-forward
`q_* x` of a relative chain `x` of `(E', E'₀)` is `±π'_*(x ⌢ φ)`
(`TopPair.pushforwardCapChainMap`) read in the chains of `B` with coefficients in `o(E)` through
`coverSignChainMap`. Every relative chain of `(E, E₀)` is of the form `q_* x`
(`epi_singularChainComplexMap_coverThomPairMap`), so this determines the chain-level Thom map. -/
theorem singularChainComplexMap_coverThomPairMap_comp_thomPairTwistedChainMap
    {φ : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles (finrank ℝ F)}
    (hφ : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) φ) :
    TopPair.singularChainComplexMap (coverThomPairMap F E ι) (ModuleCat.of k k) ≫
        thomPairTwistedChainMap F E hι k hφ =
      TopPair.pushforwardCapChainMap
          (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
          (thomPairProj F _) (ModuleCat.of k k) (finrank ℝ F)
          ((TopPair.singularCochainComplex
            (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
            (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles (finrank ℝ F) φ)
          (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles _ _ φ) ≫
        HomologicalComplex.extendMap (coverSignChainMap F E ι hι k)
          (ComplexShape.embeddingDownNatAdd (finrank ℝ F)) := by
  have := (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift.toContinuousConstSMul
  have := (isQuotientCoveringMap_coverThomPairMap_snd F E ι hι).ulift.toContinuousConstSMul
  have := (isQuotientCoveringMap_proj (F := F) (E := E) hι).ulift.toContinuousConstSMul
  rw [thomPairTwistedChainMap_def]
  -- `erw`: `thomPairTwistedChainMap` reads the zeros of the fibres of `E'` through
  -- `pullbackFiberZero`, which agrees with the zero of the pulled-back module structure only up to
  -- unfolding, so `rw` cannot match the instance arguments of `coinvariantsTwistedChainMap_def`
  erw [TopPair.coinvariantsTwistedChainMap_def]
  rw [← Iso.inv_hom_id_assoc (TopPair.singularChainsRepForget₂Iso
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      k (ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _))
      (TopPair.singularChainComplexMap (coverThomPairMap F E ι) (ModuleCat.of k k))]
  -- On the source, `q_*` is the class `[1 ⊗ x]` read through the trivial local system; move the
  -- class `[1 ⊗ -]` past the cap product and the shift.
  simp only [Category.assoc, ← reassoc_of%
      (TopPair.coinvariantsTensorMkChainMap_comp_coinvariantsTensorSingularChainsRepIsoTwisted_hom
        (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)) k
        (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift
        (isQuotientCoveringMap_coverThomPairMap_snd F E ι hι).ulift (fun _ ↦ thomPair_map_smul _)),
    Iso.hom_inv_id_assoc, HomologicalComplex.coinvariantsTensorMkChainMap_naturality_assoc,
    HomologicalComplex.coinvariantsTensorMkChainMap_extend_assoc,
    ComplexShape.Embedding.extendFunctor_map]
  -- On the target, the class `[1 ⊗ (a ⊗ τ)]` is `coverSignChainMap` of `a τ`.
  rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
    coinvariantsTensorMkChainMap_comp_sign, HomologicalComplex.extendMap_comp]
  -- Forgetting the action, the equivariant cap product is the pushed-forward cap product.
  have h := TopPair.map_singularChainsRepCap_comp_singularChainsRepTwistExtendForget₂Iso_hom
    (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
    (p₀ := thomPairProj F _) (fun _ ↦ thomPairProj_smul _) (uliftIntUnitsSign k) hφ
    (fun _ ↦ thomPair_map_smul _)
  rw [singularChainsRepTwistExtendForget₂Iso_hom] at h
  rw [reassoc_of% h]
  exact Iso.inv_hom_id_assoc _ _

include hι in
variable (F E) in
/-- **Every relative chain of the Thom pair lifts to the orientation cover**: the push-forward
`C(E', E'₀; k) ⟶ C(E, E₀; k)` along the map of Thom pairs of the orientation double cover is an
epimorphism. The relative chains of `(E, E₀)` are the coinvariants of those of `(E', E'₀)` under
the deck involution (`TopPair.coinvariantsTensorSingularChainsRepIsoTwisted`), and the push-forward
is the quotient map onto them. -/
theorem epi_singularChainComplexMap_coverThomPairMap :
    Epi (TopPair.singularChainComplexMap (coverThomPairMap F E ι) (ModuleCat.of k k)) :=
  TopPair.epi_singularChainComplexMap_of_isQuotientCoveringMap k
    (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift
    (isQuotientCoveringMap_coverThomPairMap_snd F E ι hι).ulift (fun _ ↦ thomPair_map_smul _)

end TauCeti.VectorBundleOrientationCover
