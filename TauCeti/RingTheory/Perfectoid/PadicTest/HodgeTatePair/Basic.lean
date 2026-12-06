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
* `TauCeti.PadicTest.HodgeTatePair.contractionCocycle` (`contractionCocycle_component_apply`): the
  contraction 1-cocycle on `exteriorAlg`, packaged as a `TauCeti.FunctorCocycle`.
* `TauCeti.PadicTest.HodgeTatePair.existsUnique_hom`: morphisms out of `(S, T ^ r)` are uniquely
  determined by the map of tests and the images of the standard basis vectors `Pi.single i 1`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/HodgeTate/Map.lean` (`New.Variety.HodgeTatePair`,
`New.Variety.HodgeTatePair.contractionCocycle`, `New.Variety.HodgeTatePair.existsUnique_hom`).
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
