/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Descent

/-!
# The descended Thom map on chains lifted from the orientation cover

Let `E → B` be a real vector bundle of rank `r`, `B'` its orientation double cover, `E'` the
pull-back of `E` to `B'` and `q : (E', E'₀) ⟶ (E, E₀)` the map of Thom pairs. For a commutative
ring `k` and a relative cocycle `φ` of degree `r` of `(E', E'₀)` which the deck involution negates,
the integral Thom isomorphism with orientation-twisted coefficients
`Hₚ₊ᵣ(E, E₀; k) ≅ Hₚ(B; o(E) ⊗ k)` is induced by the chain map
`thomPairTwistedChainMap : C(E, E₀; k) ⟶ C(B; o(E) ⊗ k)[r]`, obtained by descending the
equivariant cap product with `φ` through coinvariants of the deck involution. This file computes
that chain map on the chains which come from the orientation cover: pushing a relative chain of
`(E', E'₀)` forward along `q` and applying `thomPairTwistedChainMap` is capping with `φ` and pushing
forward to `B'` (`TopPair.pushforwardCapChainMap`), followed by the chain map
`C(B'; k) ⟶ C(B; o(E) ⊗ k)` which reads a simplex `τ` of `B'` as the simplex `p ∘ τ` of `B` with
the coefficient of `o(E)` taking the value `1` at the orientation `τ(0)`
(`TauCeti.VectorBundleOrientationCover.coverSignChainMap`):

`thomPairTwistedChainMap φ (q_* x) = Λ(p₀_*(x ⌢ φ))`

(`TauCeti.VectorBundleOrientationCover.singularChainComplexMap_comp_thomPairTwistedChainMap`), with
the sign `(-1)^(r s)` in degree `r + s` built into `TopPair.pushforwardCapChainMap`. Every simplex
of `E` lifts to `E'`, so this describes the descended Thom map by a formula in terms of `φ`
alone; it is the step that compares it with other descriptions of the homology Thom map, such as
the cap product with a Thom class with coefficients in the orientation system.

The chain map `coverSignChainMap` is the composite of the comparison of singular chains with
chains twisted by the constant system, the trivialization of the orientation system pulled back to
`B'` by evaluation at the tautological orientation (`pullbackSignLocalSystemIsoOfLift`) and the
push-forward along the projection `p : B' ⟶ B`. On the sign coinvariants of the chains of `B'` it
is the identification `(k_sign ⊗ C(B'; k))_{ℤˣ} ≅ C(B; o(E))` of
`TauCeti.VectorBundleOrientationCover.coinvariantsTensorSingularChainsRepIsoTwisted`, read on the
class of `1 ⊗ c` (`coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk_one`).

## Main definitions and results

In the namespace `TauCeti.VectorBundleOrientationCover`:

* `coverSignChainMap`: the chain map `C(B'; k) ⟶ C(B; o(E))` reading a simplex of the orientation
  cover as a simplex of `B` with the coefficient given by its initial orientation, with
  `coverSignChainMap_f_simplexChain` its value on a simplex.
* `coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk_one`: the identification of sign
  coinvariants of the chains of `B'` with orientation-twisted chains of `B` is `coverSignChainMap`
  on the class of `1 ⊗ c`.
* `singularChainComplexMap_comp_thomPairTwistedChainMap`: on chains lifted from the orientation
  cover, the descended chain-level Thom map is capping with `φ` upstairs followed by
  `coverSignChainMap`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 and §12.
* E. H. Spanier, *Algebraic Topology*, McGraw-Hill (1966), Chapter 5, Section 7.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Section 3.H.
-/

public section

noncomputable section

open Bundle CategoryTheory Module MonoidalCategory Simplicial TauCeti.LocalCoefficientSystem

namespace TauCeti.VectorBundleOrientationCover

universe w

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] {ι : Type} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F)
  (k : Type w) [CommRing k]

variable (F E ι) in
/-- **The chain map from the orientation cover to orientation-twisted chains of the base.** It
sends a singular simplex `τ` of the orientation double cover `B'` with coefficient `a` to the
simplex `p ∘ τ` of `B` with the coefficient of `o(E)` whose value at the orientation `τ(0)` is `a`
(`coverSignChainMap_f_simplexChain`): the comparison of `C(B'; k)` with chains twisted by the
constant system, the inverse of the trivialization of `p^*o(E)` by evaluation at the tautological
orientation, and the push-forward along `p`. -/
def coverSignChainMap :
    (TopCat.toSSet.obj (TopCat.of (VectorBundleOrientationCover F E ι))).chainComplex
        (ModuleCat.of k k) ⟶
      twistedChainComplex (signLocalSystem F E k hι) :=
  (twistedChainComplexConstantIso (TopCat.of (VectorBundleOrientationCover F E ι))
      (ModuleCat.of k k)).inv ≫
    twistedChainComplexCoefficientMap
      (pullbackSignLocalSystemIsoOfLift k hι (projection : C(VectorBundleOrientationCover F E ι, B))
        (ContinuousMap.id _) (fun _ ↦ rfl)).inv ≫
    twistedChainComplexMap (TopCat.ofHom (projection : C(VectorBundleOrientationCover F E ι, B)))
      (signLocalSystem F E k hι)

omit [FiniteDimensional ℝ F] in
/-- `coverSignChainMap` is the comparison with constant-coefficient chains, the inverse of the
trivialization of `p^*o(E)` by the tautological orientation, and the push-forward along `p`. -/
theorem coverSignChainMap_def :
    coverSignChainMap F E ι hι k =
      (twistedChainComplexConstantIso (TopCat.of (VectorBundleOrientationCover F E ι))
          (ModuleCat.of k k)).inv ≫
        twistedChainComplexCoefficientMap
          (pullbackSignLocalSystemIsoOfLift k hι
            (projection : C(VectorBundleOrientationCover F E ι, B)) (ContinuousMap.id _)
            (fun _ ↦ rfl)).inv ≫
        twistedChainComplexMap
          (TopCat.ofHom (projection : C(VectorBundleOrientationCover F E ι, B)))
          (signLocalSystem F E k hι) :=
  (rfl)


omit [FiniteDimensional ℝ F] in
/-- The chain map from the orientation cover sends a simplex `τ` with coefficient `a` to `p ∘ τ`
with the coefficient of `o(E)` whose value at the initial orientation of `τ` is `a`. -/
theorem coverSignChainMap_f_simplexChain (s : ℕ)
    (τ : (TopCat.toSSet.obj (TopCat.of (VectorBundleOrientationCover F E ι))) _⦋s⦌) (a : k) :
    ((coverSignChainMap F E ι hι k).f s).hom (simplexChain τ a) =
      (ιTwistedChainComplex (signLocalSystem F E k hι) s
        ((TopCat.toSSet.map (TopCat.ofHom projection)).app _ τ)).hom
          ((signLocalSystemObjEquiv hι _).symm
            ((signFiberEquiv deck_ne_self (fun _ _ h ↦ eq_or_eq_deck hι h)
              (initialSheet τ)).symm a)) := by
  rw [coverSignChainMap]
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  have h1 := congrArg (fun g ↦ g.hom a) (ι_twistedChainComplexConstantIso_inv_f
    (TopCat.of (VectorBundleOrientationCover F E ι)) (ModuleCat.of k k) s τ)
  erw [h1, twistedChainComplexCoefficientMap_f_ι_apply, twistedChainComplexMap_f_ι_apply]
  -- both coefficients take the value `a` at the initial orientation of `τ`
  congr 1
  apply (signLocalSystemObjEquiv hι _).injective
  erw [LinearEquiv.apply_symm_apply]
  apply (signFiberEquiv deck_ne_self (fun _ _ h ↦ eq_or_eq_deck hι h)
    (⟨(initialVertex τ).as, rfl⟩ :
      proj ⁻¹' {((FundamentalGroupoid.map projection).obj (initialVertex τ)).as})).injective
  erw [LinearEquiv.apply_symm_apply, signFiberEquiv_apply]
  have h2 := congrArg (fun φ ↦ ModuleCat.Hom.hom φ a)
    ((pullbackSignLocalSystemIsoOfLift k hι (projection : C(VectorBundleOrientationCover F E ι, B))
      (ContinuousMap.id _) (fun _ ↦ rfl)).inv_hom_id_app (initialVertex τ))
  exact (pullbackSignLocalSystemIsoOfLift_hom_app_apply hι
    (projection : C(VectorBundleOrientationCover F E ι, B)) (ContinuousMap.id _) (fun _ ↦ rfl)
    (initialVertex τ).as _).symm.trans h2

/-- The identification of the sign coinvariants of the chains of the orientation cover with the
orientation-twisted chains of the base sends the class of `1 ⊗ c` to the image of `c` under
`coverSignChainMap`. -/
theorem coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk_one (s : ℕ)
    (c : ((singularChains k).obj (TopCat.of (VectorBundleOrientationCover F E ι))).X s) :
    ((coinvariantsTensorSingularChainsRepIsoTwisted hι k).hom.f s).hom
        (Rep.coinvariantsTensorMk (Rep.ofDistribMulAction k (ULift.{w} ℤˣ) k)
          (Rep.of (singularChainsRepresentation k
            (TopCat.of (VectorBundleOrientationCover F E ι)) (ULift.{w} ℤˣ) s)) (1 : k) c) =
      ((coverSignChainMap F E ι hι k).f s).hom c := by
  refine LinearMap.congr_fun (singularChains_linearMap_ext (L :=
    ((coinvariantsTensorSingularChainsRepIsoTwisted hι k).hom.f s).hom ∘ₗ
      Rep.coinvariantsTensorMk (Rep.ofDistribMulAction k (ULift.{w} ℤˣ) k)
          (Rep.of (singularChainsRepresentation k
            (TopCat.of (VectorBundleOrientationCover F E ι)) (ULift.{w} ℤˣ) s)) (1 : k))
    (L' := ((coverSignChainMap F E ι hι k).f s).hom) fun τ ↦ ?_) c
  exact (coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk hι k s 1 τ).trans
    (coverSignChainMap_f_simplexChain hι k s τ 1).symm

/-- On the sign coinvariants of the chains of the orientation cover, written with the trivial
representation and the sign character as in `thomPairTwistedChainMap`, the class of `1 ⊗ (1 ⊗ c)`
goes to the image of `c` under `coverSignChainMap`. -/
private theorem coinvariantsTensorSingularChainsRepIsoTwisted_trivial_sign_mk (s : ℕ)
    (c : ((singularChains k).obj (TopCat.of (VectorBundleOrientationCover F E ι))).X s) :
    (((Functor.mapHomologicalComplexCompIso
          (Rep.tensorLeftCompCoinvariantsTensorObjIso (Rep.trivial k (ULift.{w} ℤˣ) k)
            (Rep.of (Representation.ofLinearCharacter (uliftIntUnitsSign.{w} k)))) _).app
          (singularChainsRep k (TopCat.of (VectorBundleOrientationCover F E ι)) (ULift.{w} ℤˣ)) ≪≫
        (isQuotientCoveringMap_proj hι).ulift.coinvariantsTensorSingularChainsRepIsoTwisted
          (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection) k
          (Rep.trivial k (ULift.{w} ℤˣ) k ⊗
            Rep.of (Representation.ofLinearCharacter (uliftIntUnitsSign k)))).hom.f s ≫
      (twistedChainComplexCoefficientIso
        ((((isQuotientCoveringMap_proj hι).ulift.associatedLocalSystemFunctor
            (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
            k).mapIso
          (λ_ _ ≪≫ Rep.mkIso (Representation.ofLinearCharacterEquivOfDistribMulAction
            (uliftIntUnitsSign k) fun _ _ ↦ by simp [Units.smul_def]))) ≪≫
          associatedLocalSystemSignIso hι k)).hom.f s).hom
        (Rep.coinvariantsTensorMk (Rep.trivial k (ULift.{w} ℤˣ) k) _ (1 : k)
          ((1 : k) ⊗ₜ[k] c)) =
      ((coverSignChainMap F E ι hι k).f s).hom c := by
  rw [← coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk_one]
  simp only [Iso.trans_hom, twistedChainComplexCoefficientIso_hom]
  erw [Iso.trans_hom]
  rw [twistedChainComplexCoefficientMap_comp, Functor.mapIso_hom,
    IsQuotientCoveringMap.associatedLocalSystemFunctor_map]
  erw [← HomologicalComplex.comp_f]
  simp only [Category.assoc]
  rw [← IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_assoc,
    ]
  have hV : (IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted
      (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
      (isQuotientCoveringMap_proj hι).ulift k
      (Rep.of (Representation.ofDistribMulAction k (ULift.{w} ℤˣ) k))).hom ≫
        twistedChainComplexCoefficientMap (associatedLocalSystemSignIso hι k).hom =
      (coinvariantsTensorSingularChainsRepIsoTwisted hι k).hom :=
    (coinvariantsTensorSingularChainsRepIsoTwisted_hom hι k).symm
  rw [hV]
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    ModuleCat.comp_apply]
  congr 1
  simp only [Iso.app_hom, Functor.mapHomologicalComplexCompIso_hom_app_f,
    NatTrans.mapHomologicalComplex_app_f,
    Rep.tensorLeftCompCoinvariantsTensorObjIso_hom_app]
  simp only [Functor.mapHomologicalComplex_obj_X, Functor.postcompose₂_obj_obj_obj_obj,
    curriedTensor_obj_obj, Rep.coinvariantsFunctor_obj_carrier, Rep.tensor_V, Rep.tensor_ρ,
    Iso.trans_hom, Rep.mkIso_hom, Functor.map_comp, NatTrans.comp_app,
    Functor.postcompose₂_obj_obj_map_app, curriedTensor_map_app, leftUnitor_whiskerRight,
    Category.assoc, ModuleCat.hom_comp, Rep.tensorUnit_V, Rep.tensorUnit_ρ,
    Rep.coinvariantsFunctor_map_hom, Rep.hom_whiskerRight, ConcreteCategory.hom_ofHom,
    Rep.hom_hom_leftUnitor, Representation.Coinvariants.map_comp, Rep.hom_hom_associator,
    Functor.comp_obj, Rep.hom_inv_associator, LinearMap.compr₂_apply, TensorProduct.mk_apply,
    Representation.Coinvariants.map_mk, Representation.Equiv.coe_toIntertwiningMap,
    Representation.IntertwiningMap.comp_apply, Representation.Equiv.apply_symm_apply,
    Representation.TensorProduct.lid_apply, one_smul]
  erw [Representation.IntertwiningMap.rTensor_apply]
  -- the identification of the sign representations is the identity of `k`
  erw [Representation.ofLinearCharacterEquivOfDistribMulAction_apply]
  rfl

/-- The action of `ℤˣ` on the total space of the Thom pair of the orientation cover, lifted from the
deck involution (`TauCeti.VectorBundleOrientationCover.thomPairFstMulAction`), through which
`thomPairTwistedChainMap` is defined. -/
local instance coverThomPairFstMulAction : MulAction ℤˣ
    (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst :=
  thomPairFstMulAction

/-- The action of `ℤˣ` on the nonzero vectors of the Thom pair of the orientation cover
(`TauCeti.VectorBundleOrientationCover.thomPairSndMulAction`). -/
local instance coverThomPairSndMulAction : MulAction ℤˣ
    (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).snd :=
  thomPairSndMulAction

/-- The units act continuously on the total space of the Thom pair of the orientation cover. -/
local instance coverThomPairFstContinuousConstSMul : ContinuousConstSMul ℤˣ
    (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst :=
  thomPairFstMulAction_continuousConstSMul

/-- The units act continuously on the nonzero vectors of the Thom pair of the orientation cover. -/
local instance coverThomPairSndContinuousConstSMul : ContinuousConstSMul ℤˣ
    (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).snd :=
  thomPairSndMulAction_continuousConstSMul

/-- The identification of the coinvariant relative chains of `(E', E'₀)` with the relative chains of
`(E, E₀)` sends the class of `1 ⊗ σ`, for a simplex `σ` of `E'`, to the image of `q ∘ σ` in the
relative chains of `(E, E₀)` with coefficients in the local system of the trivial representation. -/
private theorem coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk_singularChainsRepπ
    (m : ℕ)
    (σ : (TopCat.toSSet.obj
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst) _⦋m⦌) :
    (((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        |>.coinvariantsTensorSingularChainsRepIsoTwisted k
          (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift
          (isQuotientCoveringMap_coverThomPairMap_snd F E ι hι).ulift
          (fun _ ↦ thomPair_map_smul _) (Rep.trivial k (ULift.{w} ℤˣ) k)).hom.f m).hom
        (Rep.coinvariantsTensorMk (Rep.trivial k (ULift.{w} ℤˣ) k) _ (1 : k)
          ((((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
            |>.singularChainsRepπ k (ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _)).f m).hom
              (simplexChain σ 1))) =
      (((thomPair F E).twistedChainComplexCoefficientMap
          ((isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift
            |>.associatedLocalSystemTrivialIso k k).inv).f m).hom
        ((((thomPair F E).twistedChainComplexConstantIso (ModuleCat.of k k)).inv.f m).hom
          (((thomPair F E).singularChainComplexπ (ModuleCat.of k k)).f m
            (simplexChain ((TopCat.toSSet.map (TopPair.Hom.fst (coverThomPairMap F E ι))).app _ σ)
              1))) := by
  -- the relative identification is the absolute one read through the quotient maps
  have h := congrArg (fun f ↦ (f.f m).hom (Rep.coinvariantsTensorMk
      (Rep.trivial k (ULift.{w} ℤˣ) k) _ (1 : k) (simplexChain σ 1)))
    (TopPair.singularChainsRepπ_coinvariantsTensorSingularChainsRepIsoTwisted_hom
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)) k
      (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift
      (isQuotientCoveringMap_coverThomPairMap_snd F E ι hι).ulift
      (fun _ ↦ thomPair_map_smul _) (Rep.trivial k (ULift.{w} ℤˣ) k))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  erw [IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk] at h
  refine (Eq.trans ?_ h).trans ?_
  · rfl
  · -- `C(E, E₀; k)` and the relative chains twisted by the constant system have the same quotient
    -- maps from the chains of `E`
    have hc := congrArg (fun f ↦ (f.f m).hom
        ((ιTwistedChainComplex ((constantFunctor _).obj (ModuleCat.of k k)) m
          ((TopCat.toSSet.map (TopPair.Hom.fst (coverThomPairMap F E ι))).app _ σ)).hom (1 : k)))
      ((thomPair F E).twistedChainComplexπ_comp_twistedChainComplexConstantIso_hom
          (ModuleCat.of k k))
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hc
    have hc2 : ((thomPair F E).singularChainComplexπ (ModuleCat.of k k)).f m
        (simplexChain ((TopCat.toSSet.map (TopPair.Hom.fst (coverThomPairMap F E ι))).app _ σ) 1) =
          (((thomPair F E).twistedChainComplexConstantIso (ModuleCat.of k k)).hom.f m).hom
            ((((thomPair F E).twistedChainComplexπ ((constantFunctor _).obj (ModuleCat.of k k))).f
              m).hom ((ιTwistedChainComplex ((constantFunctor _).obj (ModuleCat.of k k)) m
                ((TopCat.toSSet.map (TopPair.Hom.fst (coverThomPairMap F E ι))).app _ σ)).hom
                  (1 : k))) := by
      rw [hc]
      exact (congrArg (fun g ↦ (g ≫ ((thomPair F E).singularChainComplexπ
        (ModuleCat.of k k)).f m).hom
        (1 : k)) (ιTwistedChainComplex_twistedChainComplexConstantIso_hom_f _ (ModuleCat.of k k) m
          ((TopCat.toSSet.map (TopPair.Hom.fst (coverThomPairMap F E ι))).app _ σ))).symm
    erw [hc2]
    have hid := congrArg (fun g ↦ (g.f m).hom
        ((((thomPair F E).twistedChainComplexπ ((constantFunctor _).obj (ModuleCat.of k k))).f
              m).hom ((ιTwistedChainComplex ((constantFunctor _).obj (ModuleCat.of k k)) m
                ((TopCat.toSSet.map (TopPair.Hom.fst (coverThomPairMap F E ι))).app _ σ)).hom
                  (1 : k))))
      ((thomPair F E).twistedChainComplexConstantIso (ModuleCat.of k k)).hom_inv_id
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp,
      ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply] at hid
    erw [hid]
    have hπ := congrArg (fun g ↦ g.hom
        ((ιTwistedChainComplex ((constantFunctor _).obj (ModuleCat.of k k)) m
                ((TopCat.toSSet.map (TopPair.Hom.fst (coverThomPairMap F E ι))).app _ σ)).hom
                  (1 : k)))
      (TopPair.twistedChainComplexπ_f_comp_twistedChainComplexCoefficientMap_f (thomPair F E)
        ((isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift
            |>.associatedLocalSystemTrivialIso k k).inv m)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπ
    erw [hπ, twistedChainComplexCoefficientMap_f_ι_apply]
    congr 2
    exact (IsQuotientCoveringMap.associatedLocalSystemTrivialIso_inv_app_apply _ k k
      (initialSheet σ) 1).symm

omit [FiniteDimensional ℝ F] [Fintype ι] in
/-- Pushing the image of a simplex `σ` of `E'` in the relative chains of `(E', E'₀)` forward to
`(E, E₀)` gives the image of `q ∘ σ`. -/
private theorem singularChainComplexMap_coverThomPairMap_f_singularChainComplexπ (s : ℕ)
    (σ : (TopCat.toSSet.obj
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst)
        _⦋s + finrank ℝ F⦌) :
    ((TopPair.singularChainComplexMap (coverThomPairMap F E ι) (ModuleCat.of k k)).f
      (s + finrank ℝ F)).hom ((((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B))
        *ᵖ E)).singularChainComplexπ (ModuleCat.of k k)).f (s + finrank ℝ F)).hom
          (simplexChain σ 1)) =
      (((thomPair F E).singularChainComplexπ (ModuleCat.of k k)).f (s + finrank ℝ F)).hom
        (simplexChain ((TopCat.toSSet.map (TopPair.Hom.fst (coverThomPairMap F E ι))).app _ σ)
          1) := by
  have hQ := congrArg (fun f ↦ (f.f (s + finrank ℝ F)).hom (simplexChain σ (1 : k)))
    (TopPair.singularChainComplexπ_pair_naturality (coverThomPairMap F E ι) (ModuleCat.of k k))
  simp only [HomologicalComplex.comp_f] at hQ
  have h1 : ((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (coverThomPairMap F E ι)))
      (ModuleCat.of k k)).f (s + finrank ℝ F)).hom (simplexChain σ 1) =
        simplexChain ((TopCat.toSSet.map (TopPair.Hom.fst (coverThomPairMap F E ι))).app _ σ) 1 :=
    singularChains_map_f_simplexChain _ σ 1
  exact hQ.symm.trans (congrArg (((thomPair F E).singularChainComplexπ (ModuleCat.of k k)).f
      (s + finrank ℝ F)).hom h1)

omit [FiniteDimensional ℝ F] [Fintype ι] in
/-- Forgetting the action, the equivariant cap product with `φ` on the image of a simplex `σ` of
`E'` is `1 ⊗ x` for the pushed-forward cap product `x` of `σ` with `φ`. -/
private theorem extendXIso_hom_singularChainsRepCap_f_singularChainsRepπ (s : ℕ)
    {φ : (TopPair.singularCochainComplex
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      (ModuleCat.of k k) k (ModuleCat.of k k)).cycles (finrank ℝ F)}
    (hφ : TopPair.IsSemiInvariantCocycle (uliftIntUnitsSign.{w} k) φ)
    (σ : (TopCat.toSSet.obj
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst)
        _⦋s + finrank ℝ F⦌) :
    ((((tensorLeft (Rep.of (Representation.ofLinearCharacter
      (uliftIntUnitsSign k)))).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (singularChainsRep k (TopCat.of (VectorBundleOrientationCover F E ι))
        (ULift.{w} ℤˣ))).extendXIso (ComplexShape.embeddingDownNatAdd (finrank ℝ F))
          (ComplexShape.embeddingDownNatAdd_f _ s)).hom.hom
      ((((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        |>.singularChainsRepCap
        (p₀ := thomPairProj F _) (fun _ ↦ thomPairProj_smul _) (uliftIntUnitsSign k) hφ
        (fun _ ↦ thomPair_map_smul _)).f (s + finrank ℝ F)).hom
      ((((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        |>.singularChainsRepπ
        k (ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _)).f (s + finrank ℝ F)).hom
          (simplexChain σ 1))) =
      (1 : k) ⊗ₜ[k] ((HomologicalComplex.extendXIso
        ((TopCat.toSSet.obj (TopCat.of (VectorBundleOrientationCover F E ι))).chainComplex
          (ModuleCat.of k k)) (ComplexShape.embeddingDownNatAdd (finrank ℝ F))
            (ComplexShape.embeddingDownNatAdd_f _ s)).hom.hom
        ((((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
          |>.pushforwardCapChainMap
          (thomPairProj F _) (ModuleCat.of k k) (finrank ℝ F)
          ((TopPair.singularCochainComplex
            (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
            (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles (finrank ℝ F) φ)
          (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles _ _ φ)).f (s + finrank ℝ F)).hom
          ((((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
            |>.singularChainComplexπ
            (ModuleCat.of k k)).f (s + finrank ℝ F)).hom (simplexChain σ 1)))) := by
  -- forgetting the action, the equivariant cap product is the pushed-forward cap product
  have hF := congrArg (fun g ↦ (g.f (s + finrank ℝ F)).hom
      ((((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        |>.singularChainsRepπ k (ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _)).f
          (s + finrank ℝ F)).hom (simplexChain σ 1)))
    (TopPair.map_singularChainsRepCap_comp_singularChainsRepTwistExtendForget₂Iso_hom
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      (p₀ := thomPairProj F _) (fun _ ↦ thomPairProj_smul _) (uliftIntUnitsSign k) hφ
      (fun _ ↦ thomPair_map_smul _))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    singularChainsRepTwistExtendForget₂Iso_hom_f] at hF
  -- forgetting the action, the relative chains are the relative singular chains
  have hπ := congrArg (fun g ↦ (g.f (s + finrank ℝ F)).hom (simplexChain σ (1 : k)))
    (TopPair.map_singularChainsRepπ_singularChainsRepForget₂Iso_hom
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)) k
      (G := ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp] at hπ
  erw [HomologicalComplex.comp_f, singularChainsRepForget₂Iso_hom_f, Category.id_comp] at hπ
  erw [hπ, singularChainsRepTwistForget₂Iso_hom_f] at hF
  have hz := congrArg (HomologicalComplex.extendXIso
    ((TopCat.toSSet.obj (TopCat.of (VectorBundleOrientationCover F E ι))).chainComplex
      (ModuleCat.of k k)) (ComplexShape.embeddingDownNatAdd (finrank ℝ F))
        (ComplexShape.embeddingDownNatAdd_f _ s)).hom.hom hF
  rw [ModuleCat.hom_inv_apply] at hz
  refine (TensorProduct.lid k _).injective ?_
  erw [TensorProduct.lid_tmul, one_smul]
  exact hz

variable (F E) in
/-- **The chain-level Thom map on chains lifted from the orientation cover.** For a semi-invariant
cocycle `φ` of `(E', E'₀)`, pushing the relative chains of `(E', E'₀)` forward to `(E, E₀)` and
applying `thomPairTwistedChainMap` is capping with `φ`, pushing forward to the orientation cover
`B'` (`TopPair.pushforwardCapChainMap`), and reading a simplex `τ` of `B'` as `p ∘ τ` with the
coefficient of `o(E)` taking the value `1` at the initial orientation of `τ`
(`coverSignChainMap`). -/
theorem singularChainComplexMap_comp_thomPairTwistedChainMap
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
  ext m : 1
  rcases lt_or_ge m (finrank ℝ F) with hm | hm
  · exact (HomologicalComplex.isZero_extend_embeddingDownNatAdd_X _ hm).eq_of_tgt _ _
  obtain ⟨s, rfl⟩ : ∃ s, m = s + finrank ℝ F := ⟨m - finrank ℝ F, by omega⟩
  have : Epi (((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      |>.singularChainComplexπ (ModuleCat.of k k)).f (s + finrank ℝ F)) :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
      ((TopPair.toSSetPair.obj _).shortExact_chainComplexShortComplex (ModuleCat.of k k))
        (s + finrank ℝ F)).epi_g
  rw [← cancel_epi (((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      |>.singularChainComplexπ (ModuleCat.of k k)).f (s + finrank ℝ F))]
  refine SSet.chainComplex_hom_ext fun σ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [singularChainComplexMap_coverThomPairMap_f_singularChainComplexπ (F := F) (E := E) k s σ]
  rw [thomPairTwistedChainMap_def]
  erw [TopPair.coinvariantsTwistedChainMap_def]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [TopPair.twistedChainComplexCoefficientIso_inv]
  erw [← coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk_singularChainsRepπ hι k _ σ,
    ModuleCat.inv_hom_apply (HomologicalComplex.Hom.isoApp _ _)]
  rw [HomologicalComplex.mapExtendIso_hom_f _ _ _ (ComplexShape.embeddingDownNatAdd_f _ s),
    ComplexShape.Embedding.extendFunctor_map, ComplexShape.Embedding.extendFunctor_map,
    HomologicalComplex.extendMap_f _ _ (ComplexShape.embeddingDownNatAdd_f _ s),
    HomologicalComplex.extendMap_f _ _ (ComplexShape.embeddingDownNatAdd_f _ s),
    HomologicalComplex.extendMap_f _ _ (ComplexShape.embeddingDownNatAdd_f _ s)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_inv_apply]
  congr 1
  have hmk : ∀ {X Y : Rep.{w} k (ULift.{w} ℤˣ)} (g : X ⟶ Y) (x : X),
      (((Rep.coinvariantsTensor k (ULift.{w} ℤˣ)).obj (Rep.trivial k (ULift.{w} ℤˣ) k)).map g).hom
        (Rep.coinvariantsTensorMk (Rep.trivial k (ULift.{w} ℤˣ) k) X (1 : k) x) =
      Rep.coinvariantsTensorMk (Rep.trivial k (ULift.{w} ℤˣ) k) Y (1 : k) (g.hom x) :=
    fun _ _ ↦ rfl
  rw [Functor.mapHomologicalComplex_map_f, hmk, hmk]
  erw [extendXIso_hom_singularChainsRepCap_f_singularChainsRepπ (F := F) (E := E) k s hφ σ]
  exact coinvariantsTensorSingularChainsRepIsoTwisted_trivial_sign_mk hι k s _

end TauCeti.VectorBundleOrientationCover
