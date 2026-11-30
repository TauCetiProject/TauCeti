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
orientation of `τ` is `a` (`coverSignChainMap`, `coverSignChainMap_f_simplexChain`). Then the
descended Thom map, precomposed with the push-forward `q_* : C(E', E'₀; k) ⟶ C(E, E₀; k)`, is
capping with `φ`, pushing forward along `E' ⟶ B'` and applying `S`
(`singularChainComplexMap_coverThomPairMap_comp_thomPairTwistedChainMap`):

`thomPairTwistedChainMap φ (q_* x) = S(π'_*(x ⌢ φ))`,  up to the sign `(-1)^(r p)` of
`TopPair.pushforwardCapChainMap` in degree `p + r`.

Every relative chain of `(E, E₀)` is such a push-forward
(`epi_singularChainComplexMap_coverThomPairMap`), since the relative chains of `(E, E₀)` are the
coinvariants of those of `(E', E'₀)` under the deck involution. So this formula determines the
descended Thom map, and with it the Thom isomorphism with orientation-twisted coefficients, through
an ordinary cap product on `E'`. In particular the comparison with the homology Thom map
`x ↦ π_*(x ⌢ U)` of `TauCeti.twistedHomologyThomMap` reduces to a computation on lifted chains.

The proof unwinds the three identifications in the definition of `thomPairTwistedChainMap`. On the
source, the class of `1 ⊗ x` in the coinvariants `(k ⊗ C(E', E'₀; k))_{ℤˣ}` is `q_* x`, read
through the identification of the local system of the trivial representation with the constant
system `k`. On the target, the class of `1 ⊗ (a ⊗ τ)` in `(k ⊗ (k_sign ⊗ C(B'; k)))_{ℤˣ}` is
`S(a τ)`, read through the identification of the local system of `k ⊗ k_sign` with `o(E)`.
Between them, taking coinvariants commutes with the equivariant cap product, and forgetting the
action turns the equivariant cap product into `TopPair.pushforwardCapChainMap`
(`TopPair.map_singularChainsRepCap_comp_singularChainsRepTwistExtendForget₂Iso_hom`).

## Main definitions and results

In the namespace `TauCeti.VectorBundleOrientationCover`:

* `coverSignChainMap`: the chain map `C(B'; k) ⟶ C(B; o(E) ⊗ k)`, and
  `coverSignChainMap_f_simplexChain`: its value on a simplex.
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

variable (F E) in
/-- **The orientation-twisted push-forward from the orientation cover.** The chain map
`C(B'; k) ⟶ C(B; o(E) ⊗ k)` from the singular chains of the orientation double cover `B'` to the
chains of `B` with coefficients in the orientation local system `o(E)`: a simplex `τ` of `B'` with
coefficient `a` goes to the simplex `p ∘ τ` of `B`, with the coefficient of `o(E)` whose value at
the orientation `τ(0)` is `a` (`coverSignChainMap_f_simplexChain`). It is the push-forward along
`p : B' ⟶ B` of the chains of `B'` with coefficients in `p^*o(E)`, trivialized by evaluation at
the tautological orientation (`pullbackSignLocalSystemIsoOfLift` for the identity of `B'`). -/
def coverSignChainMap :
    (TopCat.toSSet.obj (TopCat.of (VectorBundleOrientationCover F E ι))).chainComplex
        (ModuleCat.of k k) ⟶
      twistedChainComplex (signLocalSystem F E k hι) :=
  (twistedChainComplexConstantIso (TopCat.of (VectorBundleOrientationCover F E ι))
      (ModuleCat.of k k)).inv ≫
    twistedChainComplexCoefficientMap
      (pullbackSignLocalSystemIsoOfLift k hι (TopCat.ofHom projection).hom (ContinuousMap.id _)
        (fun _ ↦ rfl)).inv ≫
    twistedChainComplexMap (TopCat.ofHom projection) (signLocalSystem F E k hι)



omit [FiniteDimensional ℝ F] in
variable (F E) in
/-- `coverSignChainMap` sends a simplex `τ` of `B'` with coefficient `a` to the simplex `p ∘ τ`,
with the coefficient of `o(E)` which the trivialization along the identity of `B'` sends to `a`:
its value at the orientation `τ(0)` is `a`
(`signLocalSystemObjEquiv_pullbackSignLocalSystemIsoOfLift_inv_app_apply`). -/
theorem coverSignChainMap_f_simplexChain (n : ℕ)
    (τ : (TopCat.toSSet.obj (TopCat.of (VectorBundleOrientationCover F E ι))) _⦋n⦌) (a : k) :
    ((coverSignChainMap F E hι k).f n).hom (simplexChain τ a) =
      (ιTwistedChainComplex (signLocalSystem F E k hι) n
        ((TopCat.toSSet.map (TopCat.ofHom projection)).app _ τ)).hom
        (((pullbackSignLocalSystemIsoOfLift k hι (TopCat.ofHom projection).hom
          (ContinuousMap.id _) (fun _ ↦ rfl)).inv.app (initialVertex τ)).hom a) := by
  rw [coverSignChainMap]
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  rw [show simplexChain τ a = (Limits.Sigma.ι (fun _ ↦ ModuleCat.of k k) τ).hom a from rfl,
    ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Category.assoc,
    ι_twistedChainComplexConstantIso_inv_f]
  erw [ιTwistedChainComplex_twistedChainComplexCoefficientMap_f_assoc,
    ιTwistedChainComplex_twistedChainComplexMap_f]
  rfl

/-- Morphisms out of the singular chains twisted by a character agree when they agree on the tensors
`a ⊗ σ` of scalars and simplices. -/
private theorem hom_ext_tensor_singularChains {G : Type w} [Group G] (χ : G →* kˣ)
    (X : TopCat.{w}) [MulAction G X] [ContinuousConstSMul G X] (n : ℕ) {T : ModuleCat.{w} k}
    {f g : (forget₂ (Rep.{w} k G) (ModuleCat.{w} k)).obj
      ((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).obj
        ((TauCeti.singularChainsRep k X G).X n)) ⟶ T}
    (h : ∀ (a : k) (τ : (TopCat.toSSet.obj X) _⦋n⦌),
      f.hom (a ⊗ₜ[k] TauCeti.simplexChain τ (1 : k)) =
        g.hom (a ⊗ₜ[k] TauCeti.simplexChain τ (1 : k))) :
    f = g :=
  ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext fun a ↦
    TauCeti.singularChains_linearMap_ext (fun τ ↦ h a τ)))

variable {k} in
/-- The class `[1 ⊗ x]` in the tensor coinvariants with the trivial representation, as a chain
map. -/
private def coinvariantsTensorMkChainMap {G : Type w} [Group G]
    (K : ChainComplex (Rep.{w} k G) ℕ) :
    ((forget₂ (Rep.{w} k G) (ModuleCat.{w} k)).mapHomologicalComplex _).obj K ⟶
      (((Rep.coinvariantsTensor k G).obj (Rep.trivial k G k)).mapHomologicalComplex _).obj K where
  f n := ModuleCat.ofHom (Rep.coinvariantsTensorMk (Rep.trivial k G k) (K.X n) (1 : k))
  comm' i j _ := by
    ext x
    rfl

/-- The identification of the shifted twisted chains, forgetting the action, with the shifted
singular chains is the commutation of the forgetful functor with the shift followed by the shifted
untwisting. -/
private theorem mapExtendIso_hom_comp_extendMap_singularChainsRepTwistForget₂Iso_hom
    {G : Type w} [Group G] (Y : TopCat.{w}) [MulAction G Y] [ContinuousConstSMul G Y]
    (χ : G →* kˣ) (r : ℕ) :
    (HomologicalComplex.mapExtendIso (forget₂ (Rep.{w} k G) (ModuleCat.{w} k))
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)) (ComplexShape.embeddingDownNatAdd r)).hom ≫
      HomologicalComplex.extendMap (singularChainsRepTwistForget₂Iso k Y χ).hom
        (ComplexShape.embeddingDownNatAdd r) =
    (singularChainsRepTwistExtendForget₂Iso k Y χ r).hom := by
  ext n : 1
  by_cases hn : r ≤ n
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + r := ⟨n - r, by omega⟩
    have h := ComplexShape.embeddingDownNatAdd_f r q
    rw [HomologicalComplex.comp_f, HomologicalComplex.mapExtendIso_hom_f _ _ _ h,
      HomologicalComplex.extendMap_f _ _ h, singularChainsRepTwistExtendForget₂Iso_hom_f]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · exact (HomologicalComplex.isZero_extend_embeddingDownNatAdd_X _ (by omega)).eq_of_tgt _ _

variable {k} in
/-- The class `[1 ⊗ x]` is natural in the complex of representations. -/
@[reassoc]
private theorem coinvariantsTensorMkChainMap_naturality {G : Type w} [Group G]
    {K L : ChainComplex (Rep.{w} k G) ℕ} (f : K ⟶ L) :
    coinvariantsTensorMkChainMap K ≫
        (((Rep.coinvariantsTensor k G).obj (Rep.trivial k G k)).mapHomologicalComplex _).map f =
      ((forget₂ (Rep.{w} k G) (ModuleCat.{w} k)).mapHomologicalComplex _).map f ≫
        coinvariantsTensorMkChainMap L := by
  ext n x
  rfl

variable {k} in
/-- The class `[1 ⊗ x]` commutes with the shift of complexes. -/
private theorem coinvariantsTensorMkChainMap_mapExtendIso {G : Type w} [Group G]
    (K : ChainComplex (Rep.{w} k G) ℕ) (r : ℕ) :
    coinvariantsTensorMkChainMap (K.extend (ComplexShape.embeddingDownNatAdd r)) ≫
        (HomologicalComplex.mapExtendIso _ K (ComplexShape.embeddingDownNatAdd r)).hom =
      (HomologicalComplex.mapExtendIso _ K (ComplexShape.embeddingDownNatAdd r)).hom ≫
        HomologicalComplex.extendMap (coinvariantsTensorMkChainMap K)
          (ComplexShape.embeddingDownNatAdd r) := by
  ext n : 1
  by_cases hn : r ≤ n
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + r := ⟨n - r, by omega⟩
    have h := ComplexShape.embeddingDownNatAdd_f r q
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      HomologicalComplex.mapExtendIso_hom_f _ _ _ h, HomologicalComplex.mapExtendIso_hom_f _ _ _ h,
      HomologicalComplex.extendMap_f _ _ h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    ext x
    rfl
  · exact (HomologicalComplex.isZero_extend_embeddingDownNatAdd_X _ (by omega)).eq_of_tgt _ _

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
  refine Eq.trans ?_ ((associatedLocalSystemSignIso_hom_app_coinvariantsTensorMk hι k o a r))
  refine congrArg (fun v ↦ (signLocalSystemObjEquiv (F := F) (E := E) hι x
    (((associatedLocalSystemSignIso hι k).hom.app x).hom v) : _ → k) o) ?_
  refine (IsQuotientCoveringMap.associatedLocalSystemMap_app_coinvariantsTensorMk
    _ k _ x _ _).trans ?_
  rw [hg]
  rfl

private theorem coinvariantsTensorMkChainMap_comp_sign :
    coinvariantsTensorMkChainMap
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
        (uliftIntUnitsSign k)).hom ≫ coverSignChainMap F E hι k := by
  ext n : 1
  refine hom_ext_tensor_singularChains k _ _ n fun a τ ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, Iso.trans_hom]
  have h1 : (((Functor.mapHomologicalComplexCompIso
        (Rep.tensorLeftCompCoinvariantsTensorObjIso (Rep.trivial k (ULift.{w} ℤˣ) k)
          (Rep.of (Representation.ofLinearCharacter (uliftIntUnitsSign k))))
        (ComplexShape.down ℕ)).app
        (TauCeti.singularChainsRep k (TopCat.of (VectorBundleOrientationCover F E ι))
          (ULift.{w} ℤˣ))).hom.f n).hom
      (((coinvariantsTensorMkChainMap
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter
          (uliftIntUnitsSign k)))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k (TopCat.of (VectorBundleOrientationCover F E ι))
            (ULift.{w} ℤˣ)))).f n).hom (a ⊗ₜ[k] simplexChain τ 1)) =
      Rep.coinvariantsTensorMk (Rep.trivial k (ULift.{w} ℤˣ) k ⊗
          Rep.of (Representation.ofLinearCharacter (uliftIntUnitsSign k)))
        (Rep.of (singularChainsRepresentation k (TopCat.of (VectorBundleOrientationCover F E ι))
          (ULift.{w} ℤˣ) n)) ((1 : k) ⊗ₜ[k] a) (simplexChain τ 1) := by
    simp only [Iso.app_hom, Functor.mapHomologicalComplexCompIso_hom_app_f,
      Rep.tensorLeftCompCoinvariantsTensorObjIso_hom_app]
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
  refine (liftFiberEquiv hι (initialSheet (p := TopCat.ofHom projection) τ).val rfl).injective ?_
  refine ((liftFiberEquiv_apply hι _ _ _).trans
    ((signLocalSystemObjEquiv_coinvariantsTensorMk_trivial_tensor hι k _ a 1).trans
      (one_mul a))).trans ?_
  exact ((liftFiberEquiv_apply hι _ _ _).trans
    (signLocalSystemObjEquiv_pullbackSignLocalSystemIsoOfLift_inv_app_apply (R := k) hι
      (Y := TopCat.of (VectorBundleOrientationCover F E ι))
      (TopCat.ofHom projection).hom (ContinuousMap.id _) (fun _ ↦ rfl) (initialVertex τ).as a)).symm

/-- On the singular chains of `E'`, the class `[1 ⊗ x]` read as a chain of `E` with coefficients in
the local system of the trivial representation, and then as an ordinary chain of `E`, is the
push-forward of `x` along `E' ⟶ E`. -/
private theorem coinvariantsTensorMkChainMap_comp_trivial_fst :
    haveI := (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift.toContinuousConstSMul
    coinvariantsTensorMkChainMap (TauCeti.singularChainsRep k
        (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst
        (ULift.{w} ℤˣ)) ≫
      (IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted
        (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift
        k (Rep.trivial k (ULift.{w} ℤˣ) k)).hom ≫
      twistedChainComplexCoefficientMap
        ((isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift.associatedLocalSystemTrivialIso
          k k).hom ≫
      (twistedChainComplexConstantIso (thomPair F E).fst (ModuleCat.of k k)).hom =
    (TauCeti.singularChainsRepForget₂Iso k
        (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst
        (ULift.{w} ℤˣ)).hom ≫
      SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (coverThomPairMap F E ι)))
        (ModuleCat.of k k) := by
  have := (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift.toContinuousConstSMul
  ext n : 1
  refine SSet.chainComplex_hom_ext fun τ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  simp only [HomologicalComplex.comp_f]
  erw [HomologicalComplex.comp_f, singularChainsRepForget₂Iso_hom_f, Category.id_comp,
    SSet.ι_chainComplexMap_f]
  erw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
  have h1 : ((coinvariantsTensorMkChainMap (TauCeti.singularChainsRep k
        (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst
        (ULift.{w} ℤˣ))).f n).hom (simplexChain τ 1) =
      Rep.coinvariantsTensorMk (Rep.trivial k (ULift.{w} ℤˣ) k)
        (Rep.of (singularChainsRepresentation k
          (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst
          (ULift.{w} ℤˣ) n)) (1 : k) (simplexChain τ 1) := rfl
  erw [h1]
  rw [IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk]
  refine (congrArg _ (twistedChainComplexCoefficientMap_f_ι_apply _ n _ _)).trans ?_
  erw [IsQuotientCoveringMap.associatedLocalSystemTrivialIso_hom_app_coinvariantsTensorMk]
  rw [one_smul]
  erw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ιTwistedChainComplex_twistedChainComplexConstantIso_hom_f]
  rfl

/-- On the relative chains of `(E', E'₀)`, the class `[1 ⊗ x]` read as a relative chain of `(E, E₀)`
with coefficients in the local system of the trivial representation, and then as an ordinary
relative chain, is the push-forward of `x` along `(E', E'₀) ⟶ (E, E₀)`. -/
private theorem coinvariantsTensorMkChainMap_comp_trivial :
    coinvariantsTensorMkChainMap
        (TopPair.singularChainsRep
          (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
          k (ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _)) ≫
      (TopPair.coinvariantsTensorSingularChainsRepIsoTwisted
        (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        k (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift
        (isQuotientCoveringMap_coverThomPairMap_snd F E ι hι).ulift (fun _ ↦ thomPair_map_smul _)
        (Rep.trivial k (ULift.{w} ℤˣ) k)).hom ≫
      ((thomPair F E).twistedChainComplexCoefficientIso
        ((isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift.associatedLocalSystemTrivialIso
          k k)).hom ≫
      ((thomPair F E).twistedChainComplexConstantIso (ModuleCat.of k k)).hom =
    (TopPair.singularChainsRepForget₂Iso
        (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        k (ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _)).hom ≫
      TopPair.singularChainComplexMap (coverThomPairMap F E ι) (ModuleCat.of k k) := by
  have := (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift.toContinuousConstSMul
  have hπ := (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
    |>.map_singularChainsRepπ_singularChainsRepForget₂Iso_hom k (ULift.{w} ℤˣ)
      (fun _ ↦ thomPair_map_smul _)
  have : Epi (((forget₂ (Rep.{w} k (ULift.{w} ℤˣ)) (ModuleCat.{w} k)).mapHomologicalComplex _).map
      (TopPair.singularChainsRepπ
          (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        k (ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _))) := by
    have : Epi (((forget₂ (Rep.{w} k (ULift.{w} ℤˣ)) (ModuleCat.{w} k)).mapHomologicalComplex _).map
        (TopPair.singularChainsRepπ
          (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
          k (ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _)) ≫
        (TopPair.singularChainsRepForget₂Iso
          (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
          k (ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _)).hom) := by
      have : Epi ((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
          |>.singularChainComplexπ (ModuleCat.of k k)) :=
        ((TopPair.toSSetPair.obj (thomPair F
          ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)))
            |>.shortExact_chainComplexShortComplex (ModuleCat.of k k)).epi_g
      rw [hπ]
      exact @epi_comp _ _ _ _ _ _ inferInstance _ this
    exact (epi_comp_iff_of_isIso _ _).1 this
  rw [← cancel_epi
    (((forget₂ (Rep.{w} k (ULift.{w} ℤˣ)) (ModuleCat.{w} k)).mapHomologicalComplex _).map
      (TopPair.singularChainsRepπ
          (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
        k (ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _)))]
  refine Eq.trans ?_ ((reassoc_of% hπ) _).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (TopPair.singularChainComplexπ_pair_naturality _ _))
  refine Eq.trans ?_ ((reassoc_of% (coinvariantsTensorMkChainMap_comp_trivial_fst hι k)) _)
  refine ((coinvariantsTensorMkChainMap_naturality_assoc _ _).symm).trans (congrArg (_ ≫ ·) ?_)
  refine (TopPair.singularChainsRepπ_coinvariantsTensorSingularChainsRepIsoTwisted_hom_assoc
    _ k _ _ _ _ _).trans (congrArg (_ ≫ ·) ?_)
  rw [TopPair.twistedChainComplexCoefficientIso_hom,
    TopPair.twistedChainComplexπ_comp_twistedChainComplexCoefficientMap_assoc,
    TopPair.twistedChainComplexπ_comp_twistedChainComplexConstantIso_hom]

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
        HomologicalComplex.extendMap (coverSignChainMap F E hι k)
          (ComplexShape.embeddingDownNatAdd (finrank ℝ F)) := by
  have := (isQuotientCoveringMap_coverThomPairMap_fst F E ι hι).ulift.toContinuousConstSMul
  have := (isQuotientCoveringMap_coverThomPairMap_snd F E ι hι).ulift.toContinuousConstSMul
  have := (isQuotientCoveringMap_proj (F := F) (E := E) hι).ulift.toContinuousConstSMul
  rw [thomPairTwistedChainMap_def]
  erw [TopPair.coinvariantsTwistedChainMap_def]
  rw [← Iso.inv_hom_id_assoc (TopPair.singularChainsRepForget₂Iso
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
      k (ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _))
      (TopPair.singularChainComplexMap (coverThomPairMap F E ι) (ModuleCat.of k k))]
  simp only [Category.assoc, ← reassoc_of% (coinvariantsTensorMkChainMap_comp_trivial hι k),
    Iso.hom_inv_id_assoc, reassoc_of% coinvariantsTensorMkChainMap_naturality,
    reassoc_of% coinvariantsTensorMkChainMap_mapExtendIso]
  change _ ≫ _ ≫ _ ≫ HomologicalComplex.extendMap _ _ ≫ HomologicalComplex.extendMap _ _ ≫
    HomologicalComplex.extendMap _ _ = _
  rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
    coinvariantsTensorMkChainMap_comp_sign, HomologicalComplex.extendMap_comp]
  have h := TopPair.map_singularChainsRepCap_comp_singularChainsRepTwistExtendForget₂Iso_hom
    (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E))
    (p₀ := thomPairProj F _) (fun _ ↦ thomPairProj_smul _) (uliftIntUnitsSign k) hφ
    (fun _ ↦ thomPair_map_smul _)
  rw [← mapExtendIso_hom_comp_extendMap_singularChainsRepTwistForget₂Iso_hom] at h
  erw [reassoc_of% h]
  exact Iso.inv_hom_id_assoc _ _

variable {k} in
/-- The class `[1 ⊗ x]` is onto the tensor coinvariants with the trivial representation. -/
private instance epi_coinvariantsTensorMkChainMap {G : Type w} [Group G]
    (K : ChainComplex (Rep.{w} k G) ℕ) : Epi (coinvariantsTensorMkChainMap K) := by
  refine HomologicalComplex.epi_of_epi_f _ fun n ↦ (ModuleCat.epi_iff_surjective _).2 fun z ↦ ?_
  obtain ⟨t, rfl⟩ := Representation.Coinvariants.mk_surjective _ z
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    refine ⟨a • x, ?_⟩
    change Representation.Coinvariants.mk _ ((1 : k) ⊗ₜ[k] (a • x)) =
      Representation.Coinvariants.mk _ (a ⊗ₜ[k] x)
    rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  | add t t' ht ht' =>
    obtain ⟨x, hx⟩ := ht
    obtain ⟨x', hx'⟩ := ht'
    exact ⟨x + x', by rw [map_add, hx, hx', map_add]⟩

include hι in
variable (F E) in
/-- **Every relative chain of the Thom pair lifts to the orientation cover**: the push-forward
`C(E', E'₀; k) ⟶ C(E, E₀; k)` along the map of Thom pairs of the orientation double cover is an
epimorphism. The relative chains of `(E, E₀)` are the coinvariants of those of `(E', E'₀)` under
the deck involution (`TopPair.coinvariantsTensorSingularChainsRepIsoTwisted`), and the push-forward
is the quotient map onto them. -/
theorem epi_singularChainComplexMap_coverThomPairMap :
    Epi (TopPair.singularChainComplexMap (coverThomPairMap F E ι) (ModuleCat.of k k)) := by
  have h := coinvariantsTensorMkChainMap_comp_trivial (F := F) (E := E) hι k
  have : Epi (((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ
      E)).singularChainsRepForget₂Iso k (ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _)).hom ≫
      TopPair.singularChainComplexMap (coverThomPairMap F E ι) (ModuleCat.of k k)) := by
    rw [← h]
    infer_instance
  exact epi_of_epi ((thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ
      E)).singularChainsRepForget₂Iso k (ULift.{w} ℤˣ) (fun _ ↦ thomPair_map_smul _)).hom _


end TauCeti.VectorBundleOrientationCover
