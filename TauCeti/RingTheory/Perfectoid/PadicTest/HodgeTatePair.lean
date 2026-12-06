/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import TauCeti.CategoryTheory.Preadditive.FunctorCocycle
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Cocycle
public import TauCeti.RingTheory.Perfectoid.PadicTest.Basic

import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv

/-!
# The category of Hodge–Tate pairs and the contraction 1-cocycle

A *Hodge–Tate pair* over a commutative ring `R` at a prime `p` is a `p`-adic test `S` together with
a finite free module `M = T ^ r` over its generic ring `T = S[1/p]`. A morphism `(S, M) ⟶ (S', M')`
consists of a map of `p`-adic tests `f : S ⟶ S'` and a semilinear pair map
`φ : M →ₛₗ[T → T'] T' × M'` composed via the twisted law `LinearMap.pairComp`.

This file builds the category `TauCeti.PadicTest.HodgeTatePair p R`, the exterior algebra functor
`exteriorAlg : (S, M) ↦ ⋀_T M`, the contraction 1-cocycle `contractionCocycle` in
`TauCeti.FunctorCocycle`, and the basis universal property `existsUnique_hom` showing that a
morphism out of `(S, T ^ r)` is uniquely determined by its test map and the images of the standard
basis vectors.

## Main definitions and results

* `TauCeti.PadicTest.HodgeTatePair`, `HodgeTatePair.GenericRing`, `HodgeTatePair.FreeModule`,
  `HodgeTatePair.Hom`: Hodge–Tate pairs and their category instance (`hom_ext`, `id_testHom`,
  `id_modHom_apply`, `comp_testHom`, `comp_modHom_apply`).
* `TauCeti.PadicTest.HodgeTatePair.forgetTest` (`forgetTest_obj`, `forgetTest_map`): the forgetful
  functor to `PadicTest p R`.
* `TauCeti.PadicTest.HodgeTatePair.exteriorAlg` (`exteriorAlg_obj`, `exteriorAlg_map_apply`): the
  exterior algebra functor `HodgeTatePair p R ⥤ AddCommGrpCat`.
* `TauCeti.PadicTest.HodgeTatePair.genericAddGrp` (`genericAddGrp_obj`, `genericAddGrp_map_apply`):
  the generic-ring functor `(S, M) ↦ T = S[1/p]` into `AddCommGrpCat`, built by composing
  `forgetTest` with `PadicTest.genericFunctor` and the forgetful functors.
* `TauCeti.PadicTest.HodgeTatePair.exteriorProj` (`exteriorProj_app_apply`,
  `exteriorProj_app_algebraMap`, `exteriorProj_app_ι`): the degree-zero projection
  `exteriorAlg p R ⟶ genericAddGrp p R` via `ExteriorAlgebra.algebraMapInv`.
* `TauCeti.PadicTest.HodgeTatePair.genericScalarEnd` (`genericScalarEnd_app_apply`,
  `genericScalarEnd_pow`), `TauCeti.PadicTest.HodgeTatePair.exteriorScalarEnd`
  (`exteriorScalarEnd_app_apply`, `exteriorScalarEnd_comp_exteriorProj`),
  `TauCeti.PadicTest.HodgeTatePair.scaleModule` (`scaleModule_app_apply`,
  `scaleModule_comp_exteriorProj`): natural endomorphisms induced by a natural family of scalars
  `a P : P.GenericRing`.
* `TauCeti.PadicTest.HodgeTatePair.contractionCocycle` (`contractionCocycle_component_apply`,
  `contractionCocycle_component_exteriorScalarEnd`, `contractionCocycle_component_scaleModule`):
  the contraction 1-cocycle on `exteriorAlg`, packaged as a `TauCeti.FunctorCocycle`, together with
  its compatibility with `exteriorScalarEnd` and `scaleModule`.
* `TauCeti.PadicTest.HodgeTatePair.existsUnique_hom`: morphisms out of `(S, T ^ r)` are uniquely
  determined by the map of tests and the images of the standard basis vectors `Pi.single i 1`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/HodgeTate/Map.lean` (`New.Variety.HodgeTatePair`,
`New.Variety.HodgeTatePair.contractionCocycle`, `New.Variety.HodgeTatePair.existsUnique_hom`,
`New.Variety.HodgeTatePair.scaleModule`, `New.Variety.HodgeTatePair.act` generalized to arbitrary
natural scalar families, and the degree-zero projection used in `contractionPow`).
-/

public section

universe u

open CategoryTheory ExteriorAlgebra

namespace TauCeti.PadicTest

/-- A *Hodge–Tate pair* `(S, T ^ r)` over `R` at a prime `p`: a `p`-adic test `S` together with the
rank `r` of a finite free module over its generic ring `T = S[1/p]`. -/
structure HodgeTatePair (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] where
  /-- The underlying `p`-adic test. -/
  test : PadicTest p R
  /-- The rank of the free module over the generic ring. -/
  rank : ℕ

namespace HodgeTatePair

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-- The generic ring `T = S[1/p]` of a Hodge–Tate pair. -/
abbrev GenericRing (P : HodgeTatePair p R) : Type u := P.test.GenericRing

/-- The free module `T ^ r` of a Hodge–Tate pair. -/
abbrev FreeModule (P : HodgeTatePair p R) : Type u := Fin P.rank → P.GenericRing

/-- A morphism of Hodge–Tate pairs `(S, M) ⟶ (S', M')`: a map of `p`-adic tests `testHom : S ⟶ S'`
together with a semilinear pair map `modHom : M →ₛₗ[T → T'] T' × M'`. -/
structure Hom (P Q : HodgeTatePair p R) where
  /-- The underlying morphism of `p`-adic tests. -/
  testHom : P.test ⟶ Q.test
  /-- The semilinear pair map `M → T' × M'`. -/
  modHom : P.FreeModule →ₛₗ[(genericRingMap (c := P.test) testHom).toRingHom]
    Q.GenericRing × Q.FreeModule

noncomputable instance : CategoryStruct.{u} (HodgeTatePair p R) where
  Hom := Hom
  id P :=
    { testHom := 𝟙 P.test
      modHom :=
        { toFun := LinearMap.inr P.GenericRing P.GenericRing P.FreeModule
          map_add' := (LinearMap.inr P.GenericRing P.GenericRing P.FreeModule).map_add
          map_smul' r m := by
            simp [(LinearMap.inr P.GenericRing P.GenericRing P.FreeModule).map_smul] } }
  comp {P Q W} f g :=
    { testHom := f.testHom ≫ g.testHom
      modHom :=
        g.modHom.pairComp (c := (genericRingMap (c := P.test) (f.testHom ≫ g.testHom)).toRingHom)
          f.modHom }

/-- Two morphisms of Hodge–Tate pairs are equal when their test maps and module pair maps agree. -/
@[ext]
theorem hom_ext {P Q : HodgeTatePair p R} {f g : P ⟶ Q} (ht : f.testHom = g.testHom)
    (hm : ∀ m : P.FreeModule, f.modHom m = g.modHom m) : f = g := by
  cases f; cases g
  simp only at ht
  subst ht
  congr 1
  exact LinearMap.ext hm

@[simp]
theorem id_testHom (P : HodgeTatePair p R) : (𝟙 P : P ⟶ P).testHom = 𝟙 P.test :=
  rfl

@[simp]
theorem id_modHom_apply (P : HodgeTatePair p R) (m : P.FreeModule) :
    (𝟙 P : P ⟶ P).modHom m = (0, m) :=
  rfl

@[simp]
theorem comp_testHom {P Q W : HodgeTatePair p R} (f : P ⟶ Q) (g : Q ⟶ W) :
    (f ≫ g).testHom = f.testHom ≫ g.testHom :=
  rfl

@[simp]
theorem comp_modHom_apply {P Q W : HodgeTatePair p R} (f : P ⟶ Q) (g : Q ⟶ W) (m : P.FreeModule) :
    (f ≫ g).modHom m =
      (genericRingMap (c := Q.test) g.testHom (f.modHom m).fst + (g.modHom (f.modHom m).snd).fst,
        (g.modHom (f.modHom m).snd).snd) :=
  Prod.ext (LinearMap.pairComp_apply_fst g.modHom f.modHom m)
    (LinearMap.pairComp_apply_snd g.modHom f.modHom m)

noncomputable instance : Category.{u} (HodgeTatePair p R) where
  id_comp f := hom_ext (Category.id_comp _) fun m ↦ by
    rw [comp_modHom_apply, id_modHom_apply]; simp
  comp_id f := hom_ext (Category.comp_id _) fun m ↦ by
    rw [comp_modHom_apply, id_modHom_apply]; simp
  assoc f g h :=
    hom_ext (Category.assoc _ _ _) fun m ↦
      congrArg (· m) (LinearMap.pairComp_assoc h.modHom g.modHom f.modHom).symm

/-- The forgetful functor from Hodge–Tate pairs to `p`-adic tests.
Marked `@[expose]` so Lean's module system exposes `obj` in the signature of `forgetTest_map`. -/
@[expose]
def forgetTest (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    HodgeTatePair p R ⥤ PadicTest p R where
  obj P := P.test
  map f := f.testHom

@[simp]
theorem forgetTest_obj (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] (P : HodgeTatePair p R) :
    (forgetTest p R).obj P = P.test :=
  (rfl)

@[simp]
theorem forgetTest_map (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    (forgetTest p R).map f = f.testHom :=
  (rfl)

/-- The exterior algebra functor `(S, M) ↦ ⋀_T M` from Hodge–Tate pairs to `AddCommGrpCat`.
Marked `@[expose]` so Lean's module system exposes `obj` in the signatures of
`exteriorAlg_map_apply` and `contractionCocycle_component_apply`. -/
@[expose]
noncomputable def exteriorAlg (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    HodgeTatePair p R ⥤ AddCommGrpCat.{u} where
  obj P := AddCommGrpCat.of (ExteriorAlgebra P.GenericRing P.FreeModule)
  map {P Q} f := AddCommGrpCat.ofHom
    (semilinearMap
      (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom)).toAddMonoidHom
  map_id P := by
    have h_id : ∀ x : ExteriorAlgebra P.GenericRing P.FreeModule,
        semilinearMap
          (LinearMap.snd P.GenericRing P.GenericRing P.FreeModule ∘ₛₗ (𝟙 P : P ⟶ P).modHom)
          x = x := fun x ↦ by
      induction x using ExteriorAlgebra.induction with
      | algebraMap r => simp [semilinearMap_algebraMap]
      | ι m => rw [semilinearMap_ι, LinearMap.comp_apply, id_modHom_apply, LinearMap.snd_apply]
      | add x y hx hy => rw [map_add, hx, hy]
      | mul x y hx hy => rw [map_mul, hx, hy]
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext h_id)
  map_comp {P Q W} f g := by
    exact AddCommGrpCat.hom_ext
      (AddMonoidHom.ext fun x ↦ semilinearMap_snd_pairComp g.modHom f.modHom x)

@[simp]
theorem exteriorAlg_obj (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] (P : HodgeTatePair p R) :
    (exteriorAlg p R).obj P = AddCommGrpCat.of (ExteriorAlgebra P.GenericRing P.FreeModule) :=
  (rfl)

@[simp]
theorem exteriorAlg_map_apply (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : ExteriorAlgebra P.GenericRing P.FreeModule) :
    (exteriorAlg p R).map f x =
      semilinearMap (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) x :=
  (rfl)

/-- The generic-ring functor `(S, M) ↦ T = S[1/p]` from Hodge–Tate pairs to `AddCommGrpCat`,
obtained by composing `forgetTest`, `PadicTest.genericFunctor`, and the forgetful functors to
`AddCommGrpCat`. Marked `@[expose]` so Lean's module system exposes `obj` in the signatures of
`genericAddGrp_map_apply` and `exteriorProj_app_apply`. -/
@[expose]
noncomputable def genericAddGrp (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    HodgeTatePair p R ⥤ AddCommGrpCat.{u} :=
  forgetTest p R ⋙ genericFunctor ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u} ⋙
    forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}

@[simp]
theorem genericAddGrp_obj (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    (P : HodgeTatePair p R) :
    (genericAddGrp p R).obj P = AddCommGrpCat.of P.GenericRing :=
  (rfl)

@[simp]
theorem genericAddGrp_map_apply (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : P.GenericRing) :
    (genericAddGrp p R).map f x = genericRingMap (c := P.test) f.testHom x :=
  (rfl)

/-- The degree-zero projection `⋀_T M ⟶ T` on Hodge–Tate pairs, given by
`ExteriorAlgebra.algebraMapInv`. -/
noncomputable def exteriorProj (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    exteriorAlg p R ⟶ genericAddGrp p R where
  app P := AddCommGrpCat.ofHom
    (RingHom.toAddMonoidHom
      (ExteriorAlgebra.algebraMapInv (R := P.GenericRing) (M := P.FreeModule)).toRingHom)
  naturality {P Q} f := AddCommGrpCat.hom_ext
    (AddMonoidHom.ext fun x : ExteriorAlgebra P.GenericRing P.FreeModule ↦
      algebraMapInv_semilinearMap
        (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) x)

@[simp]
theorem exteriorProj_app_apply (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    (P : HodgeTatePair p R) (x : ExteriorAlgebra P.GenericRing P.FreeModule) :
    (exteriorProj p R).app P x = ExteriorAlgebra.algebraMapInv x :=
  (rfl)

/-- `exteriorProj p R` is the identity on degree-zero elements `algebraMap r`. -/
theorem exteriorProj_app_algebraMap (P : HodgeTatePair p R) (r : P.GenericRing) :
    (exteriorProj p R).app P
      (algebraMap P.GenericRing (ExteriorAlgebra P.GenericRing P.FreeModule) r) = r := by
  rw [exteriorProj_app_apply]
  exact ExteriorAlgebra.algebraMap_leftInverse P.FreeModule r

/-- `exteriorProj p R` annihilates degree-one generators `ι m`. -/
theorem exteriorProj_app_ι (P : HodgeTatePair p R) (m : P.FreeModule) :
    (exteriorProj p R).app P (ι P.GenericRing m) = (0 : P.GenericRing) := by
  rw [exteriorProj_app_apply]
  exact ExteriorAlgebra.algebraMapInv_ι (R := P.GenericRing) m

/-- Multiplication by a natural family of scalars `a P : P.GenericRing` on `genericAddGrp p R`. -/
noncomputable def genericScalarEnd
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    genericAddGrp p R ⟶ genericAddGrp p R where
  app P := AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (a P))
  naturality {P Q} f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x : P.GenericRing ↦ by
    -- `(genericAddGrp p R).obj P` is definitionally `AddCommGrpCat.of P.GenericRing`.
    have h : a Q * genericRingMap (c := P.test) f.testHom x =
        genericRingMap (c := P.test) f.testHom (a P * x) := by rw [map_mul, ha f]
    exact h

@[simp]
theorem genericScalarEnd_app_apply
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q)
    (P : HodgeTatePair p R) (x : P.GenericRing) :
    (genericScalarEnd a ha).app P x = a P * x :=
  (rfl)

/-- The `n`-th endomorphism power of `genericScalarEnd a ha` is multiplication by `a P ^ n`. -/
theorem genericScalarEnd_pow
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) (n : ℕ) :
    ((End.of (genericScalarEnd a ha)) ^ n).asHom =
      genericScalarEnd (fun P ↦ a P ^ n) (fun f ↦ by rw [map_pow, ha f]) := by
  induction n with
  | zero =>
    rw [pow_zero, End.one_asHom]
    refine NatTrans.ext <| funext fun P ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ ?_
    -- `(genericAddGrp p R).obj P` is definitionally `AddCommGrpCat.of P.GenericRing`.
    have h : ∀ y : P.GenericRing, y = a P ^ 0 * y := fun y ↦ by rw [pow_zero, one_mul]
    exact h x
  | succ n ih =>
    rw [pow_succ, End.mul_asHom, ih]
    refine NatTrans.ext <| funext fun P ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ ?_
    -- `(genericAddGrp p R).obj P` is definitionally `AddCommGrpCat.of P.GenericRing`.
    have h : ∀ y : P.GenericRing, a P ^ n * (a P * y) = a P ^ (n + 1) * y := fun y ↦ by
      rw [pow_succ, mul_assoc]
    exact h x

/-- Scalar multiplication by a natural family of scalars `a P : P.GenericRing` on
`exteriorAlg p R`. -/
noncomputable def exteriorScalarEnd
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    exteriorAlg p R ⟶ exteriorAlg p R where
  app P := AddCommGrpCat.ofHom
    (DistribSMul.toAddMonoidHom (ExteriorAlgebra P.GenericRing P.FreeModule) (a P))
  naturality {P Q} f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ by
    -- `(exteriorAlg p R).obj P` is definitionally `AddCommGrpCat.of (ExteriorAlgebra ...)`.
    have h : ∀ y : ExteriorAlgebra P.GenericRing P.FreeModule,
        a Q • semilinearMap
          (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) y =
        semilinearMap
          (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) (a P • y) :=
      fun y ↦ by rw [semilinearMap_smul]; exact congrArg (· • _) (ha f).symm
    exact h x

@[simp]
theorem exteriorScalarEnd_app_apply
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q)
    (P : HodgeTatePair p R) (x : ExteriorAlgebra P.GenericRing P.FreeModule) :
    (exteriorScalarEnd a ha).app P x = a P • x :=
  (rfl)

/-- The endomorphism of `exteriorAlg p R` induced by scaling each free module by `a P`
(`m ↦ a P • m`). -/
noncomputable def scaleModule
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    exteriorAlg p R ⟶ exteriorAlg p R where
  app P := AddCommGrpCat.ofHom
    (RingHom.toAddMonoidHom
      (ExteriorAlgebra.map
        (a P • (LinearMap.id : P.FreeModule →ₗ[P.GenericRing] P.FreeModule))).toRingHom)
  naturality {P Q} f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ by
    -- `(exteriorAlg p R).obj P` is definitionally `AddCommGrpCat.of (ExteriorAlgebra ...)`.
    have h : ∀ y : ExteriorAlgebra P.GenericRing P.FreeModule,
        ExteriorAlgebra.map (a Q • (LinearMap.id : Q.FreeModule →ₗ[Q.GenericRing] Q.FreeModule))
          (semilinearMap
            (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) y) =
        semilinearMap
          (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom)
          (ExteriorAlgebra.map
            (a P • (LinearMap.id : P.FreeModule →ₗ[P.GenericRing] P.FreeModule)) y) := fun y ↦ by
      rw [semilinearMap_map_smul]
      exact congrArg (fun r ↦ ExteriorAlgebra.map (r • LinearMap.id) _) (ha f).symm
    exact h x

@[simp]
theorem scaleModule_app_apply
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q)
    (P : HodgeTatePair p R) (x : ExteriorAlgebra P.GenericRing P.FreeModule) :
    (scaleModule a ha).app P x =
      ExteriorAlgebra.map (a P • (LinearMap.id : P.FreeModule →ₗ[P.GenericRing] P.FreeModule)) x :=
  (rfl)

/-- `exteriorScalarEnd a ha` commutes with the degree-zero projection `exteriorProj`. -/
@[reassoc]
theorem exteriorScalarEnd_comp_exteriorProj
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    exteriorScalarEnd a ha ≫ exteriorProj p R = exteriorProj p R ≫ genericScalarEnd a ha :=
  NatTrans.ext <| funext fun P ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ by
    -- `(exteriorAlg p R).obj P` and `(genericAddGrp p R).obj P` are definitionally
    -- `AddCommGrpCat.of (ExteriorAlgebra P.GenericRing P.FreeModule)` and `P.GenericRing`.
    have h : ∀ y : ExteriorAlgebra P.GenericRing P.FreeModule,
        ExteriorAlgebra.algebraMapInv (a P • y) = a P * ExteriorAlgebra.algebraMapInv y :=
      fun y ↦ by rw [map_smul, smul_eq_mul]
    exact h x

/-- `scaleModule a ha` fixes the degree-zero projection `exteriorProj`. -/
@[reassoc (attr := simp)]
theorem scaleModule_comp_exteriorProj
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    scaleModule a ha ≫ exteriorProj p R = exteriorProj p R :=
  NatTrans.ext <| funext fun P ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ by
    -- `(exteriorAlg p R).obj P` and `(genericAddGrp p R).obj P` are definitionally
    -- `AddCommGrpCat.of (ExteriorAlgebra P.GenericRing P.FreeModule)` and `P.GenericRing`.
    exact algebraMapInv_map
      (a P • (LinearMap.id : P.FreeModule →ₗ[P.GenericRing] P.FreeModule)) x

/-- The contraction 1-cocycle on `exteriorAlg p R`, sending `f : P ⟶ Q` to
`ExteriorAlgebra.semilinearContraction f.modHom`. -/
noncomputable def contractionCocycle (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    FunctorCocycle (exteriorAlg p R) (exteriorAlg p R) where
  component f := AddCommGrpCat.ofHom (semilinearContraction f.modHom).toAddMonoidHom
  cocycle_comp f g :=
    AddCommGrpCat.hom_ext
      (AddMonoidHom.ext fun x ↦ semilinearContraction_pairComp g.modHom f.modHom x)

@[simp]
theorem contractionCocycle_component_apply (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : ExteriorAlgebra P.GenericRing P.FreeModule) :
    (contractionCocycle p R).component f x = semilinearContraction f.modHom x :=
  (rfl)

/-- Scalar multiplication `exteriorScalarEnd a ha` commutes with each component of
`contractionCocycle p R`. -/
@[reassoc]
theorem contractionCocycle_component_exteriorScalarEnd
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q)
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    (exteriorScalarEnd a ha).app P ≫ (contractionCocycle p R).component f =
      (contractionCocycle p R).component f ≫ (exteriorScalarEnd a ha).app Q :=
  AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ by
    -- `(exteriorAlg p R).obj P` is definitionally `AddCommGrpCat.of (ExteriorAlgebra ...)`.
    have h : ∀ y : ExteriorAlgebra P.GenericRing P.FreeModule,
        semilinearContraction f.modHom (a P • y) = a Q • semilinearContraction f.modHom y :=
      fun y ↦ by rw [map_smulₛₗ]; exact congrArg (· • _) (ha f)
    exact h x

/-- Precomposing a component of `contractionCocycle p R` with `scaleModule a ha` equals
postcomposing with `scaleModule a ha ≫ exteriorScalarEnd a ha`. -/
@[reassoc]
theorem contractionCocycle_component_scaleModule
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q)
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    (scaleModule a ha).app P ≫ (contractionCocycle p R).component f =
      (contractionCocycle p R).component f ≫ (scaleModule a ha ≫ exteriorScalarEnd a ha).app Q :=
  AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ by
    -- `(exteriorAlg p R).obj P` is definitionally `AddCommGrpCat.of (ExteriorAlgebra ...)`.
    have h : ∀ y : ExteriorAlgebra P.GenericRing P.FreeModule,
        semilinearContraction f.modHom
            (ExteriorAlgebra.map
              (a P • (LinearMap.id : P.FreeModule →ₗ[P.GenericRing] P.FreeModule)) y) =
          a Q • ExteriorAlgebra.map
            (a Q • (LinearMap.id : Q.FreeModule →ₗ[Q.GenericRing] Q.FreeModule))
            (semilinearContraction f.modHom y) := fun y ↦ by
      rw [semilinearContraction_map_smul]
      exact congrArg (fun r ↦ r • ExteriorAlgebra.map (r • LinearMap.id) _) (ha f)
    exact h x

/-- **Universal property of morphisms out of a Hodge–Tate pair.** A morphism `P ⟶ Q` is uniquely
determined by its test map `f : P.test ⟶ Q.test` and the images `v i : Q.GenericRing × Q.FreeModule`
of the standard basis vectors `Pi.single i 1`. -/
theorem existsUnique_hom {P Q : HodgeTatePair p R} (f : P.test ⟶ Q.test)
    (v : Fin P.rank → Q.GenericRing × Q.FreeModule) :
    ∃! g : P ⟶ Q, g.testHom = f ∧ ∀ i : Fin P.rank, g.modHom (Pi.single i 1) = v i := by
  let b := Pi.basisFun P.GenericRing (Fin P.rank)
  let σ := (genericRingMap (c := P.test) f).toRingHom
  let φ : P.FreeModule →ₛₗ[σ] Q.GenericRing × Q.FreeModule :=
    (b.semilinearMapEquivFun Q.GenericRing σ).symm v
  have hφ : ∀ i : Fin P.rank, φ (Pi.single i 1) = v i := fun i ↦ by
    simpa [b, φ, Pi.basisFun_apply] using
      b.semilinearMapEquivFun_symm_apply_basis Q.GenericRing σ v i
  refine ⟨⟨f, φ⟩, ⟨rfl, hφ⟩, fun g ⟨ht, hv⟩ ↦ hom_ext ht fun m ↦ ?_⟩
  cases g with
  | mk gt gm =>
    simp only at ht hv
    subst ht
    have hEq : gm = φ := b.ext fun i ↦ by rw [Pi.basisFun_apply, hv, hφ]
    exact congrArg (fun h ↦ h m) hEq

end HodgeTatePair

end TauCeti.PadicTest
