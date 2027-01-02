/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CosimplicialObject.SemilinearCup
public import TauCeti.RingTheory.DeltaRing.FreeAlgebra.Cech

/-!
# Semilinear Čech cohomology maps of free delta algebras

A change of coefficients and variables acts on the alternating Čech complex
over the source ring by restriction of scalars on the target. The action on
cohomology is semilinear. At the level of cochains both the coefficient map
and the Frobenius substitution preserve the Alexander–Whitney formula.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology CosimplicialObject HomologicalComplex
open scoped Simplicial

namespace TauCeti.FreeDeltaAlgebra

universe u

variable (p : ℕ) (A S : Type u) [CommRing A]

local notation "V" i:max => Fin (SimplexCategory.len i + 1)
local notation "P" R:max U:max i:max => FreeDeltaAlgebra p R (V i × U)

/-- The cosimplicial modules underlying the free Čech algebra. -/
abbrev cechModules :=
  cech p A S ⋙ forget₂ (CommAlgCat A) (AlgCat A) ⋙ forget₂ (AlgCat A) (ModuleCat A)

/-- The unnormalized cochain complex of the free Čech algebra. -/
abbrev cechComplex := (alternatingCofaceMapComplex _).obj (cechModules p A S)

variable {A S} {B T : Type u} [CommRing B] (f : A →+* B) (u : S → T)

/-- The cosimplicial map with the target action restricted along the coefficient map. -/
@[expose] def cechModuleMap :
    cechModules p A S ⟶ cechModules p B T ⋙ ModuleCat.restrictScalars f where
  app i := ModuleCat.ofHom (X := (cechModules p A S).obj i)
    (Y := (ModuleCat.restrictScalars f).obj ((cechModules p B T).obj i))
    { toFun := map p f (Prod.map (@id (V i)) u)
      map_add' := map_add (map p f (Prod.map (@id (V i)) u))
      map_smul' := fun a x ↦ by
        change P A S i at x
        let v := Prod.map (@id (V i)) u
        change map p f v (a • x) = f a • map p f v x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_algebraMap] }
  naturality i j α := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      ((cechMap p f u).naturality α)) x

/-- The semilinear map of ordinary cohomology groups. -/
@[expose] def cechCohomologyMap (n : ℕ) :
    (cechComplex p A S).homology n →ₛₗ[f] (cechComplex p B T).homology n :=
  semilinearCohomologyMap f (cechModuleMap p f u) n

theorem cechCohomologyMap_homologyπ (n : ℕ) (x : (cechComplex p A S).cycles n) :
    cechCohomologyMap p f u n (((cechComplex p A S).homologyπ n).hom x) =
      ((cechComplex p B T).homologyπ n).hom (semilinearCyclesMap f
        (mapCochainsAlong (ModuleCat.restrictScalars f) (cechModuleMap p f u)) n x) :=
  semilinearHomologyMap_homologyπ f
    (mapCochainsAlong (ModuleCat.restrictScalars f) (cechModuleMap p f u)) n x

local notation "D" n:max => FreeDeltaAlgebra p A (Fin (n + 1) × S)

/-- The front and back vertex restrictions occurring in the cup product. -/
def cechCup (i j n : ℕ) (h : i + j = n) (x : D i) (y : D j) : D n :=
  ((cech p A S).map (SimplexCategory.subinterval 0 i (by omega : 0 + i ≤ n))).hom x *
    ((cech p A S).map (SimplexCategory.subinterval i j h.le)).hom y

theorem map_cechCup {i j n : ℕ} (h : i + j = n) (x : D i) (y : D j) :
    ((cechMap p f u).app ⦋n⦌).hom (cechCup p i j n h x y) =
      cechCup p i j n h (((cechMap p f u).app ⦋i⦌).hom x)
        (((cechMap p f u).app ⦋j⦌).hom y) := by
  have he {m : SimplexCategory} (α : m ⟶ ⦋n⦌) (z : P A S m) :
      ((cechMap p f u).app ⦋n⦌).hom (((cech p A S).map α).hom z) =
        ((cech p B T).map α).hom (((cechMap p f u).app m).hom z) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ((cechMap p f u).naturality α)) z
  unfold cechCup
  erw [map_mul, he, he]

theorem cechSubst_cup {i j n : ℕ} (h : i + j = n) (x : D i) (y : D j) :
    ((cechSubst p A S).app ⦋n⦌).hom (cechCup p i j n h x y) =
      cechCup p i j n h (((cechSubst p A S).app ⦋i⦌).hom x)
        (((cechSubst p A S).app ⦋j⦌).hom y) := by
  have he {m : SimplexCategory} (α : m ⟶ ⦋n⦌) (z : P A S m) :
      ((cechSubst p A S).app ⦋n⦌).hom (((cech p A S).map α).hom z) =
        ((cech p A S).map α).hom (((cechSubst p A S).app m).hom z) :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ((cechSubst p A S).naturality α)) z
  unfold cechCup
  erw [map_mul, he, he]

end TauCeti.FreeDeltaAlgebra
