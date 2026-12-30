/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.RestrictScalars
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.Restrict
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.Twist
public import TauCeti.RingTheory.Perfectoid.PadicTest.Thickening.Twist

/-!
# The rings `B_{S,M}` under twists of Hodge–Tate pairs

Let `g : R →+* R`. The twist `(gS, M)` of a Hodge–Tate pair `(S, M)` has the same rings `T`, `B_S`
and `T ⊕ M`, but `B_{S',M'}` is functorial in the pair through the inclusion `ι_S : T → B_S`, and
`ι_{gS}(t) = ι_S(θ_R(a)·t)` when `g(ξτ) ≡ a·ξτ` modulo `(ker θ_R)²`. So the identity of `B_{S,M}`
is not a natural map to the ring of the twist; the map `(b, (s, m)) ↦ (b, (s, t • m))` with
`θ_R(a)·t = 1` is. If `g` fixes the image of a ring `E` in `B_R`, it is a natural map of
`E`-algebras. This file constructs it, together with its analogue for the Hodge pairs `(T, M)`, and
compares the two along the projections `B_{S,M} → T` and `B_{S,M} → T ⊕ M`.

## Main definitions

* `TauCeti.PadicTest.HodgeTatePair.toHodgePairTwist`,
  `TauCeti.PadicTest.HodgeTatePair.toHodgePairScaleTwist`: the identity of `(T, M)`, and the map
  `(s, m) ↦ (s, t • m)`, as natural maps of Hodge pairs over `E` from the pair of `(S, M)` to that
  of `(gS, M)`.
* `TauCeti.PadicTest.HodgeTatePair.pairRingScaleTwist`: the ring map
  `(b, (s, m)) ↦ (b, (s, a • m))` from `B_{S,M}` to the ring of `(gS, M)`.
* `TauCeti.PadicTest.HodgeTatePair.pairAlgScaleTwist`: the natural map of `E`-algebras formed by the
  maps `pairRingScaleTwist g P t`.

## Main results

* `TauCeti.PadicTest.HodgeTatePair.pairRingScaleTwist_pairRingMap`: `pairRingScaleTwist g P t` is
  natural in the pair `P` when `θ_R(a)·t = 1`.
* `TauCeti.PadicTest.HodgeTatePair.whiskerRight_toHodgePairScaleTwist_comp_toHodgePairExteriorHom`:
  on `⋀_T M`, `toHodgePairScaleTwist` is the scaling of `M` by `t`.
* `TauCeti.PadicTest.HodgeTatePair.pairAlgScaleTwist_app_comp_pairAlgToGeneric_app`,
  `TauCeti.PadicTest.HodgeTatePair.pairAlgScaleTwist_app_comp_pairAlgToSqZero_app`: the projections
  `B_{S,M} → T` and `B_{S,M} → T ⊕ M` carry `pairAlgScaleTwist` to the identity and to
  `toHodgePairScaleTwist`.

## Provenance

Adapted and generalized from
<https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5>
(commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC, which descends from
<https://github.com/lsernau/grh-lean>), file `src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean`
(the maps inside the proof of `New.Variety.hodgeTateMap_galois_twist`). There the base is `O_C`, `g`
is in the Galois group and `t` is a value of the cyclotomic character.
-/

public section

noncomputable section

universe u

open CategoryTheory Ideal TrivSqZeroExt WittVector

namespace TauCeti.PadicTest.HodgeTatePair

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-- Reindexing `T ^ ULift (Fin r)` as `T ^ r` does not change under twisting. -/
theorem freeModuleULiftEquiv_twist_apply (g : R →+* R) (P : HodgeTatePair p R)
    (m : ULift.{u} (Fin P.rank) → P.GenericRing) :
    (P.twist g).freeModuleULiftEquiv m = P.freeModuleULiftEquiv m :=
  funext fun i ↦ ((P.twist g).freeModuleULiftEquiv_apply m i).trans
    (P.freeModuleULiftEquiv_apply m i).symm

/-- Reindexing `T ^ r` as `T ^ ULift (Fin r)` does not change under twisting. -/
theorem freeModuleULiftEquiv_symm_twist_apply (g : R →+* R) (P : HodgeTatePair p R)
    (m : P.FreeModule) :
    (P.twist g).freeModuleULiftEquiv.symm m = P.freeModuleULiftEquiv.symm m :=
  funext fun i ↦ ((P.twist g).freeModuleULiftEquiv_symm_apply m i).trans
    (P.freeModuleULiftEquiv_symm_apply m i).symm

/-! ### Twisting and the Hodge pair `(T, M)` -/

section ToHodgePair

variable {k E : Type u} [CommRing k] [CommRing E] (ψ : k →+* Localization.Away (p : R))
  (f : E →+* k) (g : R →+* R)
  (hg : ((Localization.awayNatCastMap p g).comp ψ).comp f = ψ.comp f)

include hg in
/-- If `g[1/p]` fixes the image of `E`, the identity of `(T, M)` is a natural map of Hodge pairs
over `E` from the pair of `(S, M)` to that of its twist. -/
def toHodgePairTwist :
    toHodgePair p R ψ ⋙ f.hodgePairRestrictScalars ⟶
      twistFunctor g ⋙ toHodgePair p R ψ ⋙ f.hodgePairRestrictScalars where
  app P :=
    { alg := (twistGenericAlgFunctorIso ψ f g hg).inv.app P.test
      mod :=
        { toFun m := m
          map_add' _ _ := rfl
          map_smul' r (m : ULift.{u} (Fin P.rank) → P.GenericRing) :=
            congrArg (fun s : P.GenericRing ↦ s • m)
              (twistGenericAlgFunctorIso_inv_app_apply ψ f g hg P.test r).symm } }
  naturality {P Q} φ := by
    refine TauCeti.CommAlgCat.HodgePair.hom_ext ?_ fun i ↦ ?_
    · refine CommAlgCat.hom_ext <| AlgHom.ext fun (x : P.GenericRing) ↦ ?_
      have h : genericRingMap (c := (P.twist g).test) (twistHom g φ).testHom x =
          genericRingMap (c := P.test) φ.testHom x := by
        rw [twistHom_testHom]
        exact RingHom.congr_fun (PadicTest.genericRingMap_twistHom g φ.testHom) x
      exact ((twistGenericAlgFunctorIso_inv_app_apply ψ f g hg Q.test _).trans h.symm).trans <|
        congrArg (genericRingMap (c := (P.twist g).test) (twistHom g φ).testHom)
          (twistGenericAlgFunctorIso_inv_app_apply ψ f g hg P.test x).symm
    · let m : ULift.{u} (Fin P.rank) → P.GenericRing := Pi.single i 1
      have h : ((toHodgePair p R ψ).map (twistHom g φ)).mod m =
          ((toHodgePair p R ψ).map φ).mod m := by
        refine (toHodgePair_map_mod_apply p R ψ (twistHom g φ) m).trans <|
          Eq.trans ?_ (toHodgePair_map_mod_apply p R ψ φ m).symm
        refine (freeModuleULiftEquiv_symm_twist_apply g Q _).trans ?_
        rw [twistHom_modHom_apply]
        exact congrArg (fun n : P.FreeModule ↦ Q.freeModuleULiftEquiv.symm (φ.modHom n).snd)
          (freeModuleULiftEquiv_twist_apply g P m)
      exact h.symm

/-- `toHodgePairTwist` is the identity on `T`. -/
@[simp]
theorem toHodgePairTwist_app_alg_apply (P : HodgeTatePair p R) (x : P.GenericRing) :
    DFunLike.coe
      (F := CommAlgCat.restrictScalarsObj f ((toHodgePair p R ψ).obj P).baseAlg →ₐ[E]
        CommAlgCat.restrictScalarsObj f ((toHodgePair p R ψ).obj (P.twist g)).baseAlg)
      ((toHodgePairTwist ψ f g hg).app P).alg.hom x = x :=
  twistGenericAlgFunctorIso_inv_app_apply ψ f g hg P.test x

/-- `toHodgePairTwist` is the identity on `M`. -/
-- not `simp`: `twistFunctor_obj` rewrites the types in the left-hand side
theorem toHodgePairTwist_app_mod_apply (P : HodgeTatePair p R)
    (m : ULift.{u} (Fin P.rank) → P.GenericRing) :
    ((toHodgePairTwist ψ f g hg).app P).mod m = m :=
  (rfl)

/-- On `⋀_T M`, `toHodgePairTwist` induces the inverse of `twistExteriorAlgIso g`. -/
@[reassoc]
theorem whiskerRight_toHodgePairTwist_comp_toHodgePairExteriorHom :
    Functor.whiskerRight (toHodgePairTwist ψ f g hg)
          TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp ≫
        (twistFunctor g).whiskerLeft
          ((toHodgePair p R ψ).whiskerLeft f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom ≫
            toHodgePairExteriorHom p R ψ) =
      ((toHodgePair p R ψ).whiskerLeft f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom ≫
          toHodgePairExteriorHom p R ψ) ≫
        (twistExteriorAlgIso g).inv := by
  refine NatTrans.ext <| funext fun P ↦ AddCommGrpCat.ext fun x ↦ ?_
  let y : ExteriorAlgebra P.GenericRing (ULift.{u} (Fin P.rank) → P.GenericRing) := x
  have h₁ : TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp.map
      ((toHodgePairTwist ψ f g hg).app P) y = y :=
    -- the order that `toHodgePair` puts on `ULift (Fin r)`
    letI : LinearOrder (ULift.{u} (Fin P.rank)) := ((toHodgePair p R ψ).obj P).linearOrderIndex
    TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp_map_apply_eq_self
      (R := P.GenericRing) (ι := ULift.{u} (Fin P.rank)) ((toHodgePairTwist ψ f g hg).app P)
      (toHodgePairTwist_app_alg_apply ψ f g hg P) (toHodgePairTwist_app_mod_apply ψ f g hg P) y
  let e : (ULift.{u} (Fin P.rank) → P.GenericRing) →ₗ[P.GenericRing] P.FreeModule :=
    (P.twist g).freeModuleULiftEquiv.toLinearMap
  have h₂ : e = P.freeModuleULiftEquiv.toLinearMap :=
    LinearMap.ext (freeModuleULiftEquiv_twist_apply g P)
  have hβ (Q : HodgeTatePair p R)
      (z : ExteriorAlgebra Q.GenericRing (ULift.{u} (Fin Q.rank) → Q.GenericRing)) :
      ((toHodgePair p R ψ).whiskerLeft f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom ≫
        toHodgePairExteriorHom p R ψ).app Q z =
          ExteriorAlgebra.map Q.freeModuleULiftEquiv.toLinearMap z :=
    (congrArg ((toHodgePairExteriorHom p R ψ).app Q)
      (f.hodgePairRestrictScalarsExteriorAddCommGrpIso_hom_app_apply
        ((toHodgePair p R ψ).obj Q) z)).trans
        (toHodgePairExteriorHom_app_apply p R ψ Q z)
  refine (congrArg _ h₁).trans <| (hβ (P.twist g) y).trans ?_
  refine Eq.trans ?_ (twistExteriorAlgIso_inv_app_apply g P _).symm
  exact (congrArg (ExteriorAlgebra.map · y) h₂).trans (hβ P y).symm

/-- Scaling `M` by `t : k`, followed by the passage to the twist: the natural map
`(s, m) ↦ (s, t • m)` of Hodge pairs over `E` from the pair of `(S, M)` to that of its twist. -/
def toHodgePairScaleTwist (t : k) :
    toHodgePair p R ψ ⋙ f.hodgePairRestrictScalars ⟶
      twistFunctor g ⋙ toHodgePair p R ψ ⋙ f.hodgePairRestrictScalars :=
  Functor.whiskerRight ((toHodgePair p R ψ).whiskerLeft (TauCeti.CommAlgCat.HodgePair.scaleEnd t))
      f.hodgePairRestrictScalars ≫
    toHodgePairTwist ψ f g hg

/-- On `⋀_T M`, `toHodgePairScaleTwist` induces the scaling of `M` by `t`, followed by the inverse
of `twistExteriorAlgIso g`. -/
theorem whiskerRight_toHodgePairScaleTwist_comp_toHodgePairExteriorHom (t : k) :
    Functor.whiskerRight (toHodgePairScaleTwist ψ f g hg t)
          TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp ≫
        (twistFunctor g).whiskerLeft
          ((toHodgePair p R ψ).whiskerLeft f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom ≫
            toHodgePairExteriorHom p R ψ) =
      ((toHodgePair p R ψ).whiskerLeft f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom ≫
          toHodgePairExteriorHom p R ψ) ≫
        scaleModule (genericScalar ψ t) (genericRingMap_genericScalar ψ t) ≫
          (twistExteriorAlgIso g).inv := by
  have hnat : Functor.whiskerRight
        (Functor.whiskerRight
          ((toHodgePair p R ψ).whiskerLeft (TauCeti.CommAlgCat.HodgePair.scaleEnd t))
          f.hodgePairRestrictScalars) TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp ≫
        (toHodgePair p R ψ).whiskerLeft f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom =
      (toHodgePair p R ψ).whiskerLeft f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom ≫
        (toHodgePair p R ψ).whiskerLeft
          (Functor.whiskerRight (TauCeti.CommAlgCat.HodgePair.scaleEnd t)
            TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp) := by
    refine NatTrans.ext <| funext fun P ↦ ?_
    exact f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom.naturality
      ((TauCeti.CommAlgCat.HodgePair.scaleEnd t).app ((toHodgePair p R ψ).obj P))
  simp only [toHodgePairScaleTwist, Functor.whiskerRight_comp, Category.assoc,
    whiskerRight_toHodgePairTwist_comp_toHodgePairExteriorHom, reassoc_of% hnat,
    whiskerLeft_whiskerRight_scaleEnd_comp_toHodgePairExteriorHom_assoc]

/-- `toHodgePairScaleTwist` is the identity on `T`. -/
@[simp]
theorem toHodgePairScaleTwist_app_alg_apply (t : k) (P : HodgeTatePair p R) (x : P.GenericRing) :
    DFunLike.coe
      (F := CommAlgCat.restrictScalarsObj f ((toHodgePair p R ψ).obj P).baseAlg →ₐ[E]
        CommAlgCat.restrictScalarsObj f ((toHodgePair p R ψ).obj (P.twist g)).baseAlg)
      ((toHodgePairScaleTwist ψ f g hg t).app P).alg.hom x = x := by
  have h (X : TauCeti.CommAlgCat.HodgePair k) (y : X.baseAlg) :
      (CommAlgCat.restrictScalarsMap f
        ((TauCeti.CommAlgCat.HodgePair.scaleEnd t).app X).alg).hom y = y := by
    rw [CommAlgCat.restrictScalarsMap_hom_apply, TauCeti.CommAlgCat.HodgePair.scaleEnd_app_alg]
    exact CommAlgCat.id_apply _ y
  simp only [toHodgePairScaleTwist, NatTrans.comp_app, TauCeti.CommAlgCat.HodgePair.comp_alg,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, RingHom.hodgePairRestrictScalars_map_alg]
  -- `x` is given in `P.GenericRing`, which is the source of these maps only up to unfolding, so
  -- `CommAlgCat.comp_apply` does not apply; the composite is evaluated at `x` by definition
  exact (congrArg _ (h ((toHodgePair p R ψ).obj P) x)).trans
    (toHodgePairTwist_app_alg_apply ψ f g hg P x)

/-- `toHodgePairScaleTwist` is the multiplication by the image of `t` on `M`. -/
-- not `simp`: `twistFunctor_obj` rewrites the types in the left-hand side
theorem toHodgePairScaleTwist_app_mod_apply (t : k) (P : HodgeTatePair p R)
    (m : ULift.{u} (Fin P.rank) → P.GenericRing) :
    ((toHodgePairScaleTwist ψ f g hg t).app P).mod m = genericScalar ψ t P • m := by
  rw [genericScalar_def, toHodgePairScaleTwist, NatTrans.comp_app]
  refine (TauCeti.CommAlgCat.HodgePair.comp_mod_apply _ _ _).trans <|
    (toHodgePairTwist_app_mod_apply ψ f g hg P _).trans ?_
  refine (LinearMap.congr_fun (f.hodgePairRestrictScalars_map_mod
    ((TauCeti.CommAlgCat.HodgePair.scaleEnd t).app ((toHodgePair p R ψ).obj P))) m).trans ?_
  -- the image of `t` in the `k`-algebra `T` is by definition that of `ψ t` in `T`
  exact TauCeti.CommAlgCat.HodgePair.scaleEnd_app_mod_apply t ((toHodgePair p R ψ).obj P) m

/-- On `T ⊕ M`, `toHodgePairScaleTwist` is `(s, m) ↦ (s, t • m)`. -/
@[simp]
theorem sqZeroExt_map_toHodgePairScaleTwist_app_apply (t : k) (P : HodgeTatePair p R)
    (z : P.SqZeroRing) :
    DFunLike.coe
      (F := (TauCeti.CommAlgCat.HodgePair.sqZeroExt.obj
          (f.hodgePairRestrictScalars.obj ((toHodgePair p R ψ).obj P))) →ₐ[E]
        (TauCeti.CommAlgCat.HodgePair.sqZeroExt.obj
          (f.hodgePairRestrictScalars.obj ((toHodgePair p R ψ).obj (P.twist g)))))
      (TauCeti.CommAlgCat.HodgePair.sqZeroExt.map
        ((toHodgePairScaleTwist ψ f g hg t).app P)).hom z =
      (inl z.fst + inr (genericScalar ψ t P • z.snd) : P.SqZeroRing) := by
  let F (s : P.GenericRing) (m : ULift.{u} (Fin P.rank) → P.GenericRing) : P.SqZeroRing :=
    inl s + inr m
  exact (TauCeti.CommAlgCat.HodgePair.sqZeroExt_map_hom_apply
    ((toHodgePairScaleTwist ψ f g hg t).app P) z).trans <|
      congrArg₂ F (toHodgePairScaleTwist_app_alg_apply ψ f g hg t P z.fst)
        (toHodgePairScaleTwist_app_mod_apply ψ f g hg t P z.snd)

end ToHodgePair

/-! ### Twisting and the rings `B_{S,M}` -/

/-- The ring map `(b, (s, m)) ↦ (b, (s, a • m))` from `B_{S,M}` to the ring of the pair with
twisted test, for `a ∈ T`. -/
def pairRingScaleTwist (g : R →+* R) (P : HodgeTatePair p R) (a : P.GenericRing) :
    P.pairRing →+* (P.twist g).pairRing :=
  -- the pairs `P` and `P.twist g` have by definition the same rings `B_S` and `T ⊕ M`
  RingHom.codRestrict
    ((RingHom.pullbackFst _ _).prod
      ((TrivSqZeroExt.map (a • (LinearMap.id : (ULift.{u} (Fin P.rank) → P.GenericRing)
        →ₗ[P.GenericRing] _))).toRingHom.comp (RingHom.pullbackSnd _ _)) :
      P.pairRing →+* P.test.Thickening × P.SqZeroRing)
    (P.twist g).pairRing fun x ↦ ((P.twist g).mem_pairRing _).mpr <|
      (RingHom.congr_fun (P.test.thickeningProj_twist g) x.val.1).trans <|
        (thickeningProj_pairRing x).trans
          (TrivSqZeroExt.fst_map (N := ULift.{u} (Fin P.rank) → P.GenericRing) _ x.val.2).symm

/-- `pairRingScaleTwist g P a` is the identity on `B_S`. -/
-- not `simp`, like the two lemmas below: `twist_test` rewrites the types in the left-hand side
theorem pairRingScaleTwist_apply_val_fst (g : R →+* R) (P : HodgeTatePair p R) (a : P.GenericRing)
    (x : P.pairRing) : (pairRingScaleTwist g P a x).val.1 = x.val.1 :=
  (rfl)

/-- `pairRingScaleTwist g P a` is the identity on `T`. -/
theorem fst_pairRingScaleTwist_apply_val_snd (g : R →+* R) (P : HodgeTatePair p R)
    (a : P.GenericRing) (x : P.pairRing) :
    (pairRingScaleTwist g P a x).val.2.fst = x.val.2.fst :=
  TrivSqZeroExt.fst_map (N := ULift.{u} (Fin P.rank) → P.GenericRing) (a • LinearMap.id) x.val.2

/-- `pairRingScaleTwist g P a` is the multiplication by `a` on `M`. -/
theorem snd_pairRingScaleTwist_apply_val_snd (g : R →+* R) (P : HodgeTatePair p R)
    (a : P.GenericRing) (x : P.pairRing) :
    (pairRingScaleTwist g P a x).val.2.snd = a • x.val.2.snd :=
  TrivSqZeroExt.snd_map (N := ULift.{u} (Fin P.rank) → P.GenericRing) (a • LinearMap.id) x.val.2

variable [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

section Algebra

variable {k : Type u} [CommRing k] (ρ : k →+* fontaineThickening R p 2) (g : R →+* R)

/-- `pairRingScaleTwist g P a` is linear over the elements of `k` whose image in `B_R` is fixed by
`g`. -/
theorem pairRingScaleTwist_pairRingAlgebraMap (P : HodgeTatePair p R) (a : P.GenericRing) {t : k}
    (ht : fontaineThickeningMap p 2 g (ρ t) = ρ t) :
    pairRingScaleTwist g P a (pairRingAlgebraMap ρ P t) = pairRingAlgebraMap ρ (P.twist g) t := by
  have h : (P.twist g).test.thickeningStructureMap (ρ t) = P.test.thickeningStructureMap (ρ t) :=
    (RingHom.congr_fun (P.test.thickeningStructureMap_twist g) (ρ t)).trans
      (congrArg P.test.thickeningStructureMap ht)
  have hT : (P.twist g).test.genericStructureMap
      (fontaineThickeningProj R p 2 two_ne_zero (ρ t)) =
        P.test.genericStructureMap (fontaineThickeningProj R p 2 two_ne_zero (ρ t)) := by
    rw [← thickeningProj_thickeningStructureMap, ← thickeningProj_thickeningStructureMap, h]
    exact RingHom.congr_fun (P.test.thickeningProj_twist g) _
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [pairRingScaleTwist_apply_val_fst, pairRingAlgebraMap_apply_val,
      pairRingAlgebraMap_apply_val]
    exact h.symm
  · refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_pairRingScaleTwist_apply_val_snd, pairRingAlgebraMap_apply_val,
        pairRingAlgebraMap_apply_val]
      exact hT.symm
    · rw [snd_pairRingScaleTwist_apply_val_snd, pairRingAlgebraMap_apply_val,
        pairRingAlgebraMap_apply_val]
      exact smul_zero (A := ULift.{u} (Fin P.rank) → P.GenericRing) a

end Algebra

section Map

variable [Perfectoid.IsIntegralPerfectoid p R] {ξ τ : WittVector p (PreTilt R p)}
  (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
  (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))
  (g : R →+* R) {a : WittVector p (PreTilt R p)}
  (hg : WittVector.map (PreTilt.map p g) (ξ * τ) - a * (ξ * τ) ∈
    RingHom.ker (fontaineTheta R p) ^ 2)

include hg in
/-- **Naturality of `(b, (s, m)) ↦ (b, (s, t • m))`.** If `g(ξτ) ≡ a·ξτ` modulo `(ker θ_R)²`, the
maps `pairRingScaleTwist g P t` for a scalar `t` of `R[1/p]` with `θ_R(a)·t = 1` are natural in the
pair. -/
theorem pairRingScaleTwist_pairRingMap {t : Localization.Away (p : R)}
    (ht : algebraMap R _ (fontaineTheta R p a) * t = 1) {P Q : HodgeTatePair p R} (φ : P ⟶ Q)
    (x : P.pairRing) :
    pairRingScaleTwist g Q (Q.test.genericStructureMap t) (pairRingMap hker hτ φ x) =
      pairRingMap hker hτ (twistHom g φ)
        (pairRingScaleTwist g P (P.test.genericStructureMap t) x) := by
  have hf (s : P.GenericRing) : genericRingMap (c := (P.twist g).test) (twistHom g φ).testHom s =
      genericRingMap (c := P.test) φ.testHom s := by
    rw [twistHom_testHom]
    exact RingHom.congr_fun (PadicTest.genericRingMap_twistHom g φ.testHom) s
  let m := P.freeModuleULiftEquiv x.val.2.snd
  -- the image of `t • m` under the map of pairs, which does not change under twisting
  have hm : (twistHom g φ).modHom ((P.twist g).freeModuleULiftEquiv
      (pairRingScaleTwist g P (P.test.genericStructureMap t) x).val.2.snd) =
        Q.test.genericStructureMap t • φ.modHom m := by
    rw [snd_pairRingScaleTwist_apply_val_snd]
    refine (twistHom_modHom_apply g φ _).trans ?_
    refine (congrArg φ.modHom ((freeModuleULiftEquiv_twist_apply g P _).trans
      (map_smul P.freeModuleULiftEquiv _ _))).trans ?_
    refine (φ.modHom.map_smulₛₗ _ _).trans ?_
    exact congrArg (· • φ.modHom m) (P.test.genericRingMap_genericStructureMap φ.testHom t)
  -- `ι_{gS'}(t·s) = ι_{S'}(θ_R(a)·t·s) = ι_{S'}(s)`
  have hι (s : Q.GenericRing) : (Q.test.twist g).thickeningι hker hτ
      (Q.test.genericStructureMap t * s) = Q.test.thickeningι hker hτ s := by
    rw [thickeningι_twist Q.test hker hτ g a hg, ← mul_assoc, ← map_mul, ht, map_one, one_mul]
  refine Subtype.ext (Prod.ext ?_ (TrivSqZeroExt.ext ?_ ?_))
  · rw [pairRingScaleTwist_apply_val_fst, pairRingMap_apply_val_fst, pairRingMap_apply_val_fst, hm,
      twistHom_testHom]
    exact congrArg₂ (· + ·)
      (RingHom.congr_fun (PadicTest.thickeningMap_twistHom g φ.testHom) x.val.1).symm
      (hι _).symm
  · rw [fst_pairRingScaleTwist_apply_val_snd, pairRingMap_apply_val_snd, pairRingMap_apply_val_snd,
      fst_sqZeroMap, fst_sqZeroMap, fst_pairRingScaleTwist_apply_val_snd]
    exact (hf _).symm
  · rw [snd_pairRingScaleTwist_apply_val_snd, pairRingMap_apply_val_snd, pairRingMap_apply_val_snd,
      snd_sqZeroMap, snd_sqZeroMap, hm]
    refine Eq.trans ?_ (freeModuleULiftEquiv_symm_twist_apply g Q _).symm
    exact (map_smul Q.freeModuleULiftEquiv.symm _ _).symm

variable {k E : Type u} [CommRing k] [CommRing E] (ρ : k →+* fontaineThickening R p 2)
  (f : E →+* k) (hf : ((fontaineThickeningMap p 2 g).comp ρ).comp f = ρ.comp f)

include hf in
omit [Perfectoid.IsIntegralPerfectoid p R] in
/-- If `g` fixes the image of `E` in `B_R`, then `g[1/p]` fixes its image in `R[1/p]`. -/
theorem awayNatCastMap_comp_fontaineThickeningProj_comp :
    ((Localization.awayNatCastMap p g).comp
        ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)).comp f =
      ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ).comp f := by
  rw [← RingHom.comp_assoc, ← fontaineThickeningProj_comp_fontaineThickeningMap,
    RingHom.comp_assoc, RingHom.comp_assoc, ← RingHom.comp_assoc f, hf, RingHom.comp_assoc]

/-! The next declarations treat an arbitrary ring map `r : B_{S,M} → B_{S',M'}`. They are applied to
`r = pairRingScaleTwist g P t`; the general form keeps the terms that Lean compares small. -/

/-- A ring map `B_{S,M} → B_{S',M'}` that respects the images of `E`, as a map of `E`-algebras. -/
private def pairAlgHomMk {P Q : HodgeTatePair p R} (r : P.pairRing →+* Q.pairRing)
    (hr : ∀ e, r (pairRingAlgebraMap ρ P (f e)) = pairRingAlgebraMap ρ Q (f e)) :
    CommAlgCat.restrictScalarsObj f ((pairAlg hker hτ ρ).obj P) ⟶
      CommAlgCat.restrictScalarsObj f ((pairAlg hker hτ ρ).obj Q) :=
  CommAlgCat.ofHom
    (X := CommAlgCat.restrictScalarsObj f ((pairAlg hker hτ ρ).obj P))
    (Y := CommAlgCat.restrictScalarsObj f ((pairAlg hker hτ ρ).obj Q))
    { r with commutes' := hr }

/-- Squares of `pairAlgHomMk` and maps of pairs commute when they do on elements. -/
private theorem restrictScalarsMap_comp_pairAlgHomMk {P Q P' Q' : HodgeTatePair p R}
    (r : P.pairRing →+* P'.pairRing)
    (hr : ∀ e, r (pairRingAlgebraMap ρ P (f e)) = pairRingAlgebraMap ρ P' (f e))
    (s : Q.pairRing →+* Q'.pairRing)
    (hs : ∀ e, s (pairRingAlgebraMap ρ Q (f e)) = pairRingAlgebraMap ρ Q' (f e))
    (φ : P ⟶ Q) (φ' : P' ⟶ Q')
    (h : ∀ x, s (pairRingMap hker hτ φ x) = pairRingMap hker hτ φ' (r x)) :
    CommAlgCat.restrictScalarsMap f ((pairAlg hker hτ ρ).map φ) ≫ pairAlgHomMk hker hτ ρ f s hs =
      pairAlgHomMk hker hτ ρ f r hr ≫
        CommAlgCat.restrictScalarsMap f ((pairAlg hker hτ ρ).map φ') :=
  CommAlgCat.hom_ext <| AlgHom.ext h

/-- `pairAlgHomMk` lies over a map `T → T'` when it does on elements. -/
private theorem pairAlgHomMk_comp_pairAlgToGeneric_app {P Q : HodgeTatePair p R}
    (r : P.pairRing →+* Q.pairRing)
    (hr : ∀ e, r (pairRingAlgebraMap ρ P (f e)) = pairRingAlgebraMap ρ Q (f e))
    (v : CommAlgCat.restrictScalarsObj f ((genericAlgFunctor
        ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)).obj P.test) ⟶
      CommAlgCat.restrictScalarsObj f ((genericAlgFunctor
        ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)).obj Q.test))
    (h : ∀ x, Q.pairRingToGeneric (r x) = v.hom (P.pairRingToGeneric x)) :
    pairAlgHomMk hker hτ ρ f r hr ≫
        CommAlgCat.restrictScalarsMap f ((pairAlgToGeneric hker hτ ρ).app Q) =
      CommAlgCat.restrictScalarsMap f ((pairAlgToGeneric hker hτ ρ).app P) ≫ v :=
  CommAlgCat.hom_ext <| AlgHom.ext fun (x : P.pairRing) ↦
    (pairAlgToGeneric_app_apply hker hτ ρ Q (r x)).trans <| (h x).trans <|
      congrArg v.hom (pairAlgToGeneric_app_apply hker hτ ρ P x).symm

/-- `pairAlgHomMk` lies over a map `T ⊕ M → T' ⊕ M'` when it does on elements. -/
private theorem pairAlgHomMk_comp_pairAlgToSqZero_app {P Q : HodgeTatePair p R}
    (r : P.pairRing →+* Q.pairRing)
    (hr : ∀ e, r (pairRingAlgebraMap ρ P (f e)) = pairRingAlgebraMap ρ Q (f e))
    (v : f.hodgePairRestrictScalars.obj ((toHodgePair p R
        ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)).obj P) ⟶
      f.hodgePairRestrictScalars.obj ((toHodgePair p R
        ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)).obj Q))
    (h : ∀ x : P.pairRing, (r x).val.2 =
      (TauCeti.CommAlgCat.HodgePair.sqZeroExt.map v).hom x.val.2) :
    pairAlgHomMk hker hτ ρ f r hr ≫
        CommAlgCat.restrictScalarsMap f ((pairAlgToSqZero hker hτ ρ).app Q) ≫
          f.hodgePairRestrictScalarsSqZeroExtIso.inv.app ((toHodgePair p R _).obj Q) =
      (CommAlgCat.restrictScalarsMap f ((pairAlgToSqZero hker hτ ρ).app P) ≫
          f.hodgePairRestrictScalarsSqZeroExtIso.inv.app ((toHodgePair p R _).obj P)) ≫
        TauCeti.CommAlgCat.HodgePair.sqZeroExt.map v := by
  refine CommAlgCat.hom_ext <| AlgHom.ext fun (x : P.pairRing) ↦ ?_
  refine (f.hodgePairRestrictScalarsSqZeroExtIso_inv_app_hom_apply _ _).trans <|
    (pairAlgToSqZero_app_apply hker hτ ρ Q (r x)).trans <| (h x).trans ?_
  exact congrArg (TauCeti.CommAlgCat.HodgePair.sqZeroExt.map v).hom <|
    (pairAlgToSqZero_app_apply hker hτ ρ P x).symm.trans
      (f.hodgePairRestrictScalarsSqZeroExtIso_inv_app_hom_apply ((toHodgePair p R _).obj P)
        (((pairAlgToSqZero hker hτ ρ).app P).hom x)).symm

variable {t : k}
  (ht : algebraMap R _ (fontaineTheta R p a) * fontaineThickeningProj R p 2 two_ne_zero (ρ t) = 1)

include hg hf ht in
/-- The maps `(b, (s, m)) ↦ (b, (s, t • m))`, as a natural map of `E`-algebras from `B_{S,M}` to
the ring of the pair with twisted test. -/
def pairAlgScaleTwist :
    pairAlg hker hτ ρ ⋙ CommAlgCat.restrictScalars f ⟶
      twistFunctor g ⋙ pairAlg hker hτ ρ ⋙ CommAlgCat.restrictScalars f where
  app P := pairAlgHomMk hker hτ ρ f (pairRingScaleTwist g P
      (P.test.genericStructureMap (fontaineThickeningProj R p 2 two_ne_zero (ρ t))))
    fun e ↦ pairRingScaleTwist_pairRingAlgebraMap ρ g P _ (RingHom.congr_fun hf e)
  naturality _ _ φ := restrictScalarsMap_comp_pairAlgHomMk hker hτ ρ f _ _ _ _ φ (twistHom g φ)
    (pairRingScaleTwist_pairRingMap hker hτ g hg ht φ)

/-- On elements, `pairAlgScaleTwist` is `pairRingScaleTwist`. -/
@[simp]
theorem pairAlgScaleTwist_app_apply (P : HodgeTatePair p R) (x : P.pairRing) :
    DFunLike.coe
      (F := CommAlgCat.restrictScalarsObj f ((pairAlg hker hτ ρ).obj P) →ₐ[E]
        CommAlgCat.restrictScalarsObj f ((pairAlg hker hτ ρ).obj (P.twist g)))
      ((pairAlgScaleTwist hker hτ g hg ρ f hf ht).app P).hom x =
      pairRingScaleTwist g P
        (P.test.genericStructureMap (fontaineThickeningProj R p 2 two_ne_zero (ρ t))) x :=
  (rfl)

/-- The projection `B_{S,M} → T` carries `pairAlgScaleTwist` to the identity of `T`. -/
theorem pairAlgScaleTwist_app_comp_pairAlgToGeneric_app (P : HodgeTatePair p R) :
    (pairAlgScaleTwist hker hτ g hg ρ f hf ht).app P ≫
        CommAlgCat.restrictScalarsMap f ((pairAlgToGeneric hker hτ ρ).app (P.twist g)) =
      CommAlgCat.restrictScalarsMap f ((pairAlgToGeneric hker hτ ρ).app P) ≫
        (twistGenericAlgFunctorIso ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) f g
          (awayNatCastMap_comp_fontaineThickeningProj_comp g ρ f hf)).inv.app P.test := by
  refine pairAlgHomMk_comp_pairAlgToGeneric_app hker hτ ρ f _ _ _ fun x ↦ ?_
  refine Eq.trans ?_ (twistGenericAlgFunctorIso_inv_app_apply _ f g _ P.test _).symm
  refine ((P.twist g).pairRingToGeneric_apply _).trans <|
    (congrArg (P.twist g).test.thickeningProj (pairRingScaleTwist_apply_val_fst g P _ x)).trans ?_
  exact (RingHom.congr_fun (P.test.thickeningProj_twist g) x.val.1).trans
    (P.pairRingToGeneric_apply x).symm

/-- The projection `B_{S,M} → T ⊕ M` carries `pairAlgScaleTwist` to `(s, m) ↦ (s, t • m)`. -/
theorem pairAlgScaleTwist_app_comp_pairAlgToSqZero_app (P : HodgeTatePair p R) :
    (pairAlgScaleTwist hker hτ g hg ρ f hf ht).app P ≫
        CommAlgCat.restrictScalarsMap f ((pairAlgToSqZero hker hτ ρ).app (P.twist g)) ≫
          f.hodgePairRestrictScalarsSqZeroExtIso.inv.app ((toHodgePair p R _).obj (P.twist g)) =
      (CommAlgCat.restrictScalarsMap f ((pairAlgToSqZero hker hτ ρ).app P) ≫
          f.hodgePairRestrictScalarsSqZeroExtIso.inv.app ((toHodgePair p R _).obj P)) ≫
        TauCeti.CommAlgCat.HodgePair.sqZeroExt.map
          ((toHodgePairScaleTwist ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) f g
            (awayNatCastMap_comp_fontaineThickeningProj_comp g ρ f hf) t).app P) := by
  refine pairAlgHomMk_comp_pairAlgToSqZero_app hker hτ ρ f _ _ _ fun x ↦ ?_
  refine Eq.trans ?_ (sqZeroExt_map_toHodgePairScaleTwist_app_apply _ f g
    (awayNatCastMap_comp_fontaineThickeningProj_comp g ρ f hf) t P x.val.2).symm
  rw [genericScalar_def]
  -- the components of `(s, m)`, stated over `P`, whose rings are by definition those of `P.twist g`
  have hfst (s : P.GenericRing) (m : ULift.{u} (Fin P.rank) → P.GenericRing) :
      (inl s + inr m : P.SqZeroRing).fst = s := by
    rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  have hsnd (s : P.GenericRing) (m : ULift.{u} (Fin P.rank) → P.GenericRing) :
      (inl s + inr m : P.SqZeroRing).snd = m := by
    rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  refine TrivSqZeroExt.ext ((fst_pairRingScaleTwist_apply_val_snd g P _ x).trans ?_)
    ((snd_pairRingScaleTwist_apply_val_snd g P _ x).trans ?_)
  · exact (hfst _ _).symm
  · exact (hsnd _ _).symm

end Map

end TauCeti.PadicTest.HodgeTatePair
