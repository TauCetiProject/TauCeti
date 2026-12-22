/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.FunctorTensor.MulPairing
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Tensor.Cocycle
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Binomial
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.ContractionPow
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Binomial rule for the contraction powers on Hodge–Tate pairs

On Hodge–Tate pairs `P = (S, M)` (with `T = S[1/p]` and `M = Tⁿ`), the contraction class
`κ ∈ Ext¹(⋀ M, ⋀ M)` is a graded derivation of the wedge product. This file records the
resulting graded Leibniz rule on external products and deduces the binomial rule for the
contraction powers `κ_l = κ ^ l ≫ (⋀ M → T)`:
`κ_l(x ∧ y) = ∑ h ≤ l, C(l, h) (-1) ^ ((a + h) (l - h)) κ_h(x) · κ_{l-h}(y)`
for `x` of degree `a` and any total class `y`.

## Main definitions and results

* `TauCeti.PadicTest.HodgeTatePair.wedgePairing`: the wedge product `⋀ M ⊗ ⋀ M ⟶ ⋀ M`.
* `TauCeti.PadicTest.HodgeTatePair.genericPairing`: the multiplication `T ⊗ T ⟶ T`.
* `TauCeti.PadicTest.HodgeTatePair.gradeInvolution`: the grade involution of `⋀ M`, induced by
  `m ↦ -m`.
* `TauCeti.PadicTest.HodgeTatePair.contractionCocycle_tensor_naturality`: the Leibniz rule for
  the contraction cocycle, as a naturality square from its tensor square to itself.
* `TauCeti.PadicTest.HodgeTatePair.externalProduct_comp_wedgePairing_comp_totalExtClass`: the
  graded Leibniz rule for the contraction class on external products.
* `TauCeti.PadicTest.HodgeTatePair.externalProduct_comp_wedgePairing_comp_contractionPow`: the
  binomial rule for the contraction powers.
* `TauCeti.IsCell.charZero`, `TauCeti.PadicTest.flat_int_genericRing` and
  `ExteriorAlgebra.flat`: cells have characteristic zero, generic rings are flat over `ℤ`, and
  exterior algebras of free modules are flat; hence `exteriorAlg p R` and
  `genericAddCommGrp p R` have flat values.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`bc0e48a9c669ade0e5ddea93cbacb03a83c353d5`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicComparison/HodgeTate/Map.lean` (`New.Variety.HodgeTatePair.wedgePairing`,
`New.Variety.HodgeTatePair.tensorContractionCocycle_comp_wedgePairing`,
`New.Variety.HodgeTatePair.contractionPow_cup`).
-/

public section

universe w u

open CategoryTheory Limits Abelian ExteriorAlgebra

namespace TauCeti.PadicTest.HodgeTatePair

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

local notation "T" => objectwiseTensor (HodgeTatePair p R)

/-- A cell at `p` has characteristic zero: in characteristic `p` the image of `p` would be zero,
and in a prime characteristic `q ≠ p` it would be a unit. -/
theorem _root_.TauCeti.IsCell.charZero {V : Type*} [CommRing V] [IsCell p V] : CharZero V := by
  have : IsDomain V := IsCell.toIsDomain (p := p)
  obtain ⟨q, hq⟩ := CharP.exists V
  rcases CharP.char_is_prime_or_zero V q with hprime | rfl
  · exfalso
    by_cases hpq : p = q
    · subst hpq
      exact IsCell.p_ne_zero (p := p) (CharP.cast_eq_zero V p)
    · have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr
        ((Nat.coprime_primes Fact.out hprime).mpr hpq)
      have h := hu.map (ZMod.castHom (dvd_refl q) V)
      rw [map_natCast] at h
      exact IsCell.not_isUnit_p (p := p) h
  · exact CharP.charP_to_charZero V

/-- The generic ring `S[1/p]` of a `p`-adic test is flat over `ℤ`: its cells are domains of
characteristic zero, so `S` is torsion-free, and `S[1/p]` is a localization of `S`. -/
instance _root_.TauCeti.PadicTest.flat_int_genericRing (c : PadicTest p R) :
    Module.Flat ℤ c.GenericRing := by
  have (i : c.Index) : IsDomain (c.Cell i) := IsCell.toIsDomain (p := p)
  have (i : c.Index) : CharZero (c.Cell i) := IsCell.charZero (p := p)
  exact Module.Flat.trans ℤ c.ProdRing c.GenericRing

/-- The exterior algebra of a free module is flat, as the direct sum of the exterior powers. -/
instance _root_.ExteriorAlgebra.flat {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]
    [Module.Free S N] : Module.Flat S (ExteriorAlgebra S N) :=
  Module.Flat.of_linearEquiv (DirectSum.decomposeLinearEquiv (fun i : ℕ ↦ ⋀[S]^i N))

/-- `genericAddCommGrp p R` has flat values. -/
instance : (genericAddCommGrp p R).HasFlatValues :=
  ⟨fun P ↦ PadicTest.flat_int_genericRing P.test⟩

/-- `exteriorAlg p R` has flat values. -/
instance : (exteriorAlg p R).HasFlatValues :=
  ⟨fun P ↦ by
    -- `Module.Flat.trans` is applied to a general ring `S`: for `S = T`, a localization, the
    -- scalar tower `ℤ → T → ⋀ M` is not found by instance search.
    have key (S N : Type u) [CommRing S] [AddCommGroup N] [Module S N] [Module.Flat ℤ S]
        [Module.Flat S N] : Module.Flat ℤ N :=
      Module.Flat.trans ℤ S N
    have : Module.Flat ℤ P.GenericRing := PadicTest.flat_int_genericRing P.test
    exact key P.GenericRing (ExteriorAlgebra P.GenericRing P.FreeModule)⟩

/-- On an exterior algebra, the map induced by `m ↦ -m` is the grade involution. -/
theorem _root_.ExteriorAlgebra.map_neg_one_smul_id {S N : Type*} [CommRing S] [AddCommGroup N]
    [Module S N] :
    ExteriorAlgebra.map ((-1 : S) • (LinearMap.id : N →ₗ[S] N)) = CliffordAlgebra.involute :=
  CliffordAlgebra.hom_ext (LinearMap.ext fun m ↦ by simp [CliffordAlgebra.involute_ι])

variable (p R) in
/-- The wedge product pairing `⋀ M ⊗ ⋀ M ⟶ ⋀ M` on Hodge–Tate pairs, sending `x ⊗ₜ y` to
`x * y`. -/
noncomputable def wedgePairing :
    ((T).obj (exteriorAlg p R)).obj (exteriorAlg p R) ⟶ exteriorAlg p R where
  app P := AddCommGrpCat.ofHom
    (LinearMap.mul' ℤ (ExteriorAlgebra P.GenericRing P.FreeModule)).toAddMonoidHom
  naturality P Q f := AddCommGrpCat.tensor_hom_ext
    fun (a b : ExteriorAlgebra P.GenericRing P.FreeModule) ↦ (map_mul (semilinearMap
      (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom)) a b).symm

variable (p R) in
/-- The multiplication pairing `T ⊗ T ⟶ T` on the generic rings of Hodge–Tate pairs, sending
`x ⊗ₜ y` to `x * y`. -/
noncomputable def genericPairing :
    ((T).obj (genericAddCommGrp p R)).obj (genericAddCommGrp p R) ⟶ genericAddCommGrp p R where
  app P := AddCommGrpCat.ofHom (LinearMap.mul' ℤ P.GenericRing).toAddMonoidHom
  naturality P _ f := AddCommGrpCat.tensor_hom_ext fun (a b : P.GenericRing) ↦
    (map_mul (genericRingMap (c := P.test) f.testHom) a b).symm

/-- The degree-zero projection `⋀ M ⟶ T` is multiplicative. -/
theorem wedgePairing_comp_exteriorProj :
    wedgePairing p R ≫ exteriorProj p R =
      ((T).map (exteriorProj p R)).app (exteriorAlg p R) ≫
        ((T).obj (genericAddCommGrp p R)).map (exteriorProj p R) ≫ genericPairing p R :=
  objectwiseTensor.hom_ext fun P x y ↦ by
    have hπ : (exteriorProj p R).app P = AddCommGrpCat.ofHom
        (algebraMapInv (R := P.GenericRing) (M := P.FreeModule)).toRingHom.toAddMonoidHom :=
      AddCommGrpCat.ext fun x ↦ exteriorProj_app_apply p R P x
    repeat first
      | rw [NatTrans.comp_app]
      | rw [ConcreteCategory.comp_apply]
      | rw [objectwiseTensor.map_app_app_tmul]
      | rw [objectwiseTensor.obj_map_app_tmul]
    rw [hπ]
    -- `wedgePairing` and `genericPairing` send `x ⊗ₜ y` to `x * y` by definition.
    exact map_mul (M := ExteriorAlgebra P.GenericRing P.FreeModule)
      (algebraMapInv (R := P.GenericRing) (M := P.FreeModule)) x y

/-- The constant family of scalars `-1` is natural. -/
theorem genericRingMap_neg_one {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    genericRingMap (c := P.test) f.testHom (-1) = -1 := by
  rw [map_neg, map_one]

variable (p R) in
/-- The grade involution of `⋀ M`, induced by `m ↦ -m` on `M`. -/
noncomputable def gradeInvolution : exteriorAlg p R ⟶ exteriorAlg p R :=
  scaleModule (fun P ↦ (-1 : P.GenericRing)) genericRingMap_neg_one

/-- The grade involution fixes the degree-zero projection. -/
@[reassoc (attr := simp)]
theorem gradeInvolution_comp_exteriorProj :
    gradeInvolution p R ≫ exteriorProj p R = exteriorProj p R :=
  scaleModule_comp_exteriorProj _ genericRingMap_neg_one

/-- **Leibniz rule for the contraction cocycle.** The wedge product intertwines the tensor square
of `contractionCocycle p R` with `contractionCocycle p R`, via the map
`(Λ ⊗ Λ) ⊞ (Λ ⊗ Λ) ⟶ Λ` which is the wedge product on the first summand and the wedge product
after the grade involution of the first factor on the second summand. Objectwise this is
`c(x ∧ y) = c(x) ∧ f(y) + involute (f x) ∧ c(y)`. -/
theorem contractionCocycle_tensor_naturality {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    (wedgePairing p R).app P ≫ (contractionCocycle p R).component f =
      ((contractionCocycle p R).tensor (contractionCocycle p R)).component f ≫
        (biprod.fst ≫ wedgePairing p R + biprod.snd ≫
          ((T).map (gradeInvolution p R)).app (exteriorAlg p R) ≫ wedgePairing p R).app Q := by
  have hc : (contractionCocycle p R).component f =
      AddCommGrpCat.ofHom (semilinearContraction f.modHom).toAddMonoidHom :=
    AddCommGrpCat.ext fun x ↦ contractionCocycle_component_apply p R f x
  have hs : (gradeInvolution p R).app Q =
      AddCommGrpCat.ofHom (CliffordAlgebra.involute :
        ExteriorAlgebra Q.GenericRing Q.FreeModule →ₐ[_] _).toAddMonoidHom :=
    AddCommGrpCat.ext fun x ↦ (scaleModule_app_apply _ _ Q x).trans
      (AlgHom.congr_fun ExteriorAlgebra.map_neg_one_smul_id x)
  simp only [NatTrans.app_add, NatTrans.comp_app, Preadditive.comp_add,
    FunctorCocycle.tensor_component_comp_fst_assoc, FunctorCocycle.tensor_component_comp_snd_assoc]
  refine objectwiseTensor.obj_hom_ext fun x y ↦ ?_
  repeat first
    | rw [AddCommGrpCat.hom_add_apply]
    | rw [ConcreteCategory.comp_apply]
    | rw [objectwiseTensor.mapHom_tmul]
    | rw [objectwiseTensor.map_app_app_tmul]
  rw [hc, hs]
  -- After `hc` and `hs`, both sides are computed in the exterior algebras: `wedgePairing` sends
  -- `x ⊗ₜ y` to `x * y` and `exteriorAlg.map f` is `semilinearMap`, by definition.
  exact (semilinearContraction_mul f.modHom x y).trans (add_comm _ _)

variable [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]

/-- The grade involution anticommutes with the contraction class. -/
theorem mk₀_gradeInvolution_comp_totalExtClass :
    TotalExt.comp (TotalExt.mk₀ (gradeInvolution p R))
        ((contractionCocycle p R).totalExtClass : TotalExt.{w} _ _) =
      -TotalExt.comp ((contractionCocycle p R).totalExtClass : TotalExt.{w} _ _)
        (TotalExt.mk₀ (gradeInvolution p R)) := by
  have hneg : exteriorScalarEnd (fun P : HodgeTatePair p R ↦ (-1 : P.GenericRing))
      genericRingMap_neg_one = -𝟙 _ := NatTrans.ext <| funext fun P ↦ AddCommGrpCat.ext fun x ↦ by
    rw [exteriorScalarEnd_app_apply _ _ P x]
    simp only [NatTrans.app_neg, NatTrans.id_app]
    -- The `AddCommGrpCat` negation of the identity is negation in `⋀ M`.
    exact neg_one_smul P.GenericRing (show ExteriorAlgebra P.GenericRing P.FreeModule from x)
  have hm : TotalExt.mk₀.{w} (-𝟙 (exteriorAlg p R)) = -TotalExt.mk₀ (𝟙 (exteriorAlg p R)) :=
    (congrArg (DirectSum.of _ 0) (Ext.mk₀_neg _)).trans (map_neg _ _)
  rw [gradeInvolution, scaleModule_comp_totalExtClass, hneg, hm, map_neg, TotalExt.comp_mk₀_id]

variable [EnoughInjectives (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]

/-- **Graded Leibniz rule for the contraction class.** For `x` of degree `a` on a flat-valued
functor and any total class `y`, applying the contraction class `κ` after the wedge product
`x ∧ y` gives `(-1) ^ a • (involute x) ∧ κ(y) + κ(x) ∧ y`. -/
theorem externalProduct_comp_wedgePairing_comp_totalExtClass
    {M L : HodgeTatePair p R ⥤ AddCommGrpCat.{u}} [M.HasFlatValues] {a : ℕ}
    (x : Ext.{w} M (exteriorAlg p R) a) (y : TotalExt.{w} L (exteriorAlg p R)) :
    TotalExt.comp (TotalExt.comp (TotalExt.externalProduct (DirectSum.of _ a x) y)
        (TotalExt.mk₀ (wedgePairing p R))) (contractionCocycle p R).totalExtClass =
      (-1 : ℤ) ^ a •
        TotalExt.comp (TotalExt.externalProduct
          (TotalExt.comp (DirectSum.of _ a x) (TotalExt.mk₀ (gradeInvolution p R)))
          (TotalExt.comp y (contractionCocycle p R).totalExtClass))
          (TotalExt.mk₀ (wedgePairing p R)) +
      TotalExt.comp (TotalExt.externalProduct
          (TotalExt.comp (DirectSum.of _ a x) (contractionCocycle p R).totalExtClass) y)
        (TotalExt.mk₀ (wedgePairing p R)) := by
  set D := contractionCocycle p R
  have hβ : TotalExt.mk₀.{w} (biprod.fst ≫ wedgePairing p R + biprod.snd ≫
      ((T).map (gradeInvolution p R)).app (exteriorAlg p R) ≫ wedgePairing p R) =
      TotalExt.comp (TotalExt.mk₀ biprod.fst) (TotalExt.mk₀ (wedgePairing p R)) +
        TotalExt.comp (TotalExt.mk₀ biprod.snd)
          (TotalExt.comp (TotalExt.mk₀ (((T).map (gradeInvolution p R)).app (exteriorAlg p R)))
            (TotalExt.mk₀ (wedgePairing p R))) := by
    rw [TotalExt.mk₀_comp_mk₀, TotalExt.mk₀_comp_mk₀, TotalExt.mk₀_comp_mk₀, TotalExt.mk₀,
      Ext.mk₀_add, map_add]
  rw [TotalExt.comp_assoc, ← (D.tensor D).totalExtClass_naturality D _ _
    contractionCocycle_tensor_naturality, hβ, map_add, map_add, ← TotalExt.comp_assoc,
    ← TotalExt.comp_assoc, ← TotalExt.comp_assoc, FunctorCocycle.externalProduct_comp_tensor_fst,
    ← TotalExt.comp_assoc, FunctorCocycle.externalProduct_comp_tensor_snd, map_zsmul,
    AddMonoidHom.smul_apply, ← TotalExt.comp_assoc, ← TotalExt.externalProduct_comp_mk₀_left,
    add_comm]

/-- **Binomial rule for the contraction powers.** For `x` of degree `a` on a flat-valued functor
and any total class `y`, the `l`-th contraction power of the wedge product `x ∧ y` is
`∑ h ≤ l, C(l, h) (-1) ^ ((a + h) (l - h)) κ_h(x) · κ_{l-h}(y)`, where `·` is the external
product followed by the multiplication of `T`. -/
theorem externalProduct_comp_wedgePairing_comp_contractionPow
    {M L : HodgeTatePair p R ⥤ AddCommGrpCat.{u}} [M.HasFlatValues] {a : ℕ} (l : ℕ)
    (x : Ext.{w} M (exteriorAlg p R) a) (y : TotalExt.{w} L (exteriorAlg p R)) :
    TotalExt.comp (TotalExt.comp (TotalExt.externalProduct (DirectSum.of _ a x) y)
        (TotalExt.mk₀ (wedgePairing p R))) (contractionPow.{w} p R l) =
      ∑ h ∈ Finset.range (l + 1),
        l.choose h • (-1 : ℤ) ^ ((a + h) * (l - h)) •
          TotalExt.comp (TotalExt.externalProduct
            (TotalExt.comp (DirectSum.of _ a x) (contractionPow.{w} p R h))
            (TotalExt.comp y (contractionPow.{w} p R (l - h))))
            (TotalExt.mk₀ (genericPairing p R)) := by
  simp only [contractionPow_def, FunctorCocycle.totalExtClass_def]
  refine TotalExt.externalProduct_comp_mk₀_comp_pow_comp_mk₀ wedgePairing_comp_exteriorProj
    ?_ gradeInvolution_comp_exteriorProj (fun x y ↦ ?_) l x y
  · simpa only [FunctorCocycle.totalExtClass_def] using
      mk₀_gradeInvolution_comp_totalExtClass (p := p) (R := R)
  · simpa only [FunctorCocycle.totalExtClass_def] using
      externalProduct_comp_wedgePairing_comp_totalExtClass x y

end TauCeti.PadicTest.HodgeTatePair
