/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Localization
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Localization and contraction naturality on algebraic de Rham forms

This file establishes naturality of left contraction (`CliffordAlgebra.contractLeft`) on the
algebraic de Rham complex along an arbitrary `R`-algebra homomorphism `f : A →ₐ[R] B`
intertwining two relative derivations, and extends compatible derivation pairs
`P : Derivation.couple k R S` to localizations `T` of `S`.

For a localization `T` of `S` at a submonoid `M`, the extended compatible pair
`Derivation.Compatible.extendOfIsLocalization M T P` preserves the base derivation on `R`,
intertwines `Derivation.deRhamLieDeriv` with `TauCeti.KaehlerDeRham.map`, and is transitive
across iterated localizations `S → T₁ → T₂`.

## Main definitions

* `Derivation.Compatible.extendOfIsLocalization`: extension of a compatible derivation pair
  `P : Derivation.couple k R S` to a localization `T` of `S` at a submonoid `M`.

## Main results

* `TauCeti.KaehlerDeRham.map_involute`: `TauCeti.KaehlerDeRham.map f` commutes with the grade
  involution `CliffordAlgebra.involute`.
* `Derivation.map_contractLeft`: naturality of left contraction along an `R`-algebra homomorphism
  intertwining two relative derivations.
* `Derivation.Compatible.extendOfIsLocalization_fst_algebraMap`,
  `Derivation.Compatible.extendOfIsLocalization_snd`: characterization of the localized pair.
* `Derivation.Compatible.extendOfIsLocalization_trans`: transitivity of localization extension
  for compatible pairs.
* `Derivation.map_deRhamLieDeriv_extendOfIsLocalization`: `TauCeti.KaehlerDeRham.map` intertwines
  the de Rham Lie derivatives of `P` and its localization extension.
-/

public section

open CliffordAlgebra TauCeti.KaehlerDeRham

namespace TauCeti.KaehlerDeRham

/-- `TauCeti.KaehlerDeRham.map f` commutes with the grade involution `CliffordAlgebra.involute`. -/
theorem map_involute {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : ExteriorAlgebra A Ω[A⁄R]) :
    TauCeti.KaehlerDeRham.map f (involute (Q := (0 : QuadraticForm A Ω[A⁄R])) x) =
      involute (Q := (0 : QuadraticForm B Ω[B⁄R])) (TauCeti.KaehlerDeRham.map f x) := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap a => simp
  | ι_D a => simp
  | mul x y ihx ihy => simp [ihx, ihy]
  | add x y ihx ihy => simp [ihx, ihy]

end TauCeti.KaehlerDeRham

namespace Derivation

/-- **Naturality of left contraction on relative de Rham forms**: if `f : A →ₐ[R] B` intertwines
relative derivations `δA : Derivation R A A` and `δB : Derivation R B B`, then
`TauCeti.KaehlerDeRham.map f` intertwines contraction with `δA.liftKaehlerDifferential` and
`δB.liftKaehlerDifferential`. -/
theorem map_contractLeft {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B)
    {δA : Derivation R A A} {δB : Derivation R B B} (hf : ∀ a : A, f (δA a) = δB (f a))
    (x : ExteriorAlgebra A Ω[A⁄R]) :
    TauCeti.KaehlerDeRham.map f
        (contractLeft (Q := (0 : QuadraticForm A Ω[A⁄R])) δA.liftKaehlerDifferential x) =
      contractLeft (Q := (0 : QuadraticForm B Ω[B⁄R])) δB.liftKaehlerDifferential
        (TauCeti.KaehlerDeRham.map f x) := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap a => simp
  | ι_D a =>
    rw [contractLeft_ι, liftKaehlerDifferential_comp_D, map_ι, KaehlerDifferential.mapSemilinear_D,
      contractLeft_ι, liftKaehlerDifferential_comp_D, ← hf]
    exact TauCeti.KaehlerDeRham.map_algebraMap f (δA a)
  | mul x y ihx ihy =>
    simp only [contractLeft_mul, map_add, map_mul, ihx, ihy, TauCeti.KaehlerDeRham.map_involute]
  | add x y ihx ihy => simp only [map_add, ihx, ihy]

section Localization

variable {k R S T : Type*} [CommRing k] [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [Algebra k T] [Algebra R T] [Algebra S T]
  [IsScalarTower k S T] [IsScalarTower R S T] [IsScalarTower k R T]

/-- Extend a compatible derivation pair `P : Derivation.couple k R S` to a localization `T` of `S`
at a submonoid `M`, keeping the same base derivation on `R`. -/
noncomputable def Compatible.extendOfIsLocalization (M : Submonoid S) (T : Type*) [CommRing T]
    [Algebra k T] [Algebra R T] [Algebra S T]
    [IsScalarTower k S T] [IsScalarTower R S T] [IsScalarTower k R T]
    [IsLocalization M T] (P : Derivation.couple k R S) : Derivation.couple k R T :=
  Compatible.mk
    (Derivation.extendOfIsLocalization M ((Algebra.linearMap S T).compDer P.val.1))
    P.val.2 <| funext fun r ↦ by
      simp only [Function.comp_apply, Algebra.ofId_apply]
      rw [IsScalarTower.algebraMap_apply R S T, extendOfIsLocalization_algebraMap,
        LinearMap.compDer_apply, Algebra.linearMap_apply]
      have hP : P.val.1 (algebraMap R S r) = algebraMap R S (P.val.2 r) := Compatible.apply P r
      rw [hP, ← IsScalarTower.algebraMap_apply R S T]

/-- The upper derivation of `Compatible.extendOfIsLocalization M T P` agrees with `P.val.1` on the
image of `S`. -/
@[simp]
theorem Compatible.extendOfIsLocalization_fst_algebraMap (M : Submonoid S) [IsLocalization M T]
    (P : Derivation.couple k R S) (s : S) :
    (Compatible.extendOfIsLocalization M T P).val.1 (algebraMap S T s) =
      algebraMap S T (P.val.1 s) :=
  extendOfIsLocalization_algebraMap M ((Algebra.linearMap S T).compDer P.val.1) s

/-- `Compatible.extendOfIsLocalization M T P` has the same base derivation on `R` as `P`. -/
@[simp]
theorem Compatible.extendOfIsLocalization_snd (M : Submonoid S) [IsLocalization M T]
    (P : Derivation.couple k R S) :
    (Compatible.extendOfIsLocalization M T P).val.2 = P.val.2 :=
  (rfl)

/-- Repeated localization of a compatible derivation pair agrees with a single localization. -/
theorem Compatible.extendOfIsLocalization_trans {T₁ T₂ : Type*} [CommRing T₁] [CommRing T₂]
    [Algebra k T₁] [Algebra R T₁] [Algebra S T₁]
    [IsScalarTower k S T₁] [IsScalarTower R S T₁] [IsScalarTower k R T₁]
    [Algebra k T₂] [Algebra R T₂] [Algebra S T₂] [Algebra T₁ T₂]
    [IsScalarTower k S T₂] [IsScalarTower R S T₂] [IsScalarTower k R T₂]
    [IsScalarTower k T₁ T₂] [IsScalarTower R T₁ T₂] [IsScalarTower S T₁ T₂]
    (M₁ : Submonoid S) (M₂ : Submonoid T₁) (M₁₂ : Submonoid S)
    [IsLocalization M₁ T₁] [IsLocalization M₂ T₂] [IsLocalization M₁₂ T₂]
    (P : Derivation.couple k R S) :
    Compatible.extendOfIsLocalization M₂ T₂ (Compatible.extendOfIsLocalization M₁ T₁ P) =
      Compatible.extendOfIsLocalization M₁₂ T₂ P := by
  apply Subtype.ext
  apply Prod.ext
  · ext t
    have h := IsLocalization.eq_of_leibniz (A := S) (T := T₂) M₁₂
      (Compatible.extendOfIsLocalization M₂ T₂
        (Compatible.extendOfIsLocalization M₁ T₁ P)).val.1.leibniz
      (Compatible.extendOfIsLocalization M₁₂ T₂ P).val.1.leibniz fun s ↦ by
        rw [extendOfIsLocalization_fst_algebraMap, IsScalarTower.algebraMap_apply S T₁ T₂,
          extendOfIsLocalization_fst_algebraMap, extendOfIsLocalization_fst_algebraMap,
          ← IsScalarTower.algebraMap_apply S T₁ T₂]
    exact congrFun h t
  · rfl

/-- `TauCeti.KaehlerDeRham.map` along `S → T` intertwines the de Rham Lie derivatives of a
compatible derivation pair `P` and its localization extension. -/
theorem map_deRhamLieDeriv_extendOfIsLocalization (M : Submonoid S) [IsLocalization M T]
    (P : Derivation.couple k R S) (x : ExteriorAlgebra S Ω[S⁄R]) :
    TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T)
        (P.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero P) x) =
      (Compatible.extendOfIsLocalization M T P).val.1.deRhamLieDeriv
        (Compatible.D_apply_algebraMap_eq_zero (Compatible.extendOfIsLocalization M T P))
        (TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) x) :=
  map_deRhamLieDeriv (IsScalarTower.toAlgHom R S T)
    (Compatible.D_apply_algebraMap_eq_zero P)
    (Compatible.D_apply_algebraMap_eq_zero (Compatible.extendOfIsLocalization M T P))
    (fun s ↦ by simp) x

end Localization

end Derivation
