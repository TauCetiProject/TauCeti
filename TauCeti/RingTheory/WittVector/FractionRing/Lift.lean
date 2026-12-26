/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.WittVector.FractionRing.Padic
import TauCeti.NumberTheory.Padics.FractionField

/-!
# Extending Witt-vector maps by inverting p

For a field of characteristic p, `liftConstants` extends a map out of its Witt vectors
to the fraction field. The extension respects composition, p-adic scalars and Frobenius.
-/

public noncomputable section

open scoped Isocrystal

namespace TauCeti.WittVector.FractionRing

variable (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
  {A B : Type*} [CommRing A] [CommRing B]

local notation "Wk" => _root_.WittVector p k
local notation "L" X => Localization.Away (p : X)

/-- Extend a Witt-vector homomorphism to the coefficient field by inverting p. -/
def liftConstants (f : Wk →+* A) : K(p, k) →+* L A :=
  IsLocalization.map (M := Submonoid.powers (p : Wk)) (T := Submonoid.powers (p : A))
    (L A) f (Submonoid.powers_le.mpr (by simp))

/-- The extension agrees with the original homomorphism on integral elements. -/
@[simp]
theorem liftConstants_algebraMap (f : Wk →+* A) (x : Wk) :
    liftConstants p f (algebraMap Wk K(p, k) x) = algebraMap A (L A) (f x) :=
  IsLocalization.map_eq _ x

/-- A lift preserving integral p-adic constants preserves rational p-adic scalars. -/
theorem liftConstants_padicMap [Algebra ℤ_[p] A] [Algebra ℚ_[p] (L A)]
    [IsScalarTower ℤ_[p] ℚ_[p] (L A)] (f : Wk →+* A)
    (hf : ∀ z, f (padicConstants p k z) = algebraMap ℤ_[p] A z)
    (q : ℚ_[p]) :
    liftConstants p f (padicMap p k q) =
      algebraMap ℚ_[p] (L A) q := by
  refine RingHom.congr_fun
    (f := (liftConstants p f).comp (padicMap p k))
    (g := algebraMap ℚ_[p] (L A)) ?_ q
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ_[p]))
  apply RingHom.ext
  intro z
  simp only [RingHom.comp_apply, PadicInt.algebraMap_apply,
    padicMap_coe, liftConstants_algebraMap, hf]
  rw [← PadicInt.algebraMap_apply, ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p],
    ← IsScalarTower.algebraMap_apply ℤ_[p] A]

/-- Inverting p preserves a commuting triangle of coefficient maps. -/
theorem map_liftConstants (h : A →+* B) (f : Wk →+* A) (g : Wk →+* B)
    (hf : ∀ w, h (f w) = g w) (x : K(p, k)) :
    Localization.awayNatCastMap p h (liftConstants p f x) = liftConstants p g x := by
  refine (RingHom.congr_fun (g := (Localization.awayNatCastMap p h).comp
    (liftConstants p f)) ?_ x).symm
  apply IsLocalization.map_unique
  intro w
  simp only [RingHom.comp_apply, liftConstants_algebraMap,
    Localization.awayNatCastMap_algebraMap, hf]

/-- Frobenius compatibility on Witt vectors extends to the coefficient field. -/
theorem frobenius_liftConstants [PerfectRing k p] (h : A →+* A) (f : Wk →+* A)
    (hf : ∀ w, h (f w) = f (_root_.WittVector.frobenius w)) (x : K(p, k)) :
    Localization.awayNatCastMap p h (liftConstants p f x) = liftConstants p f (φ(p, k) x) := by
  rw [map_liftConstants p h f (f.comp _root_.WittVector.frobenius) hf]
  refine RingHom.congr_fun (g := (liftConstants p f).comp φ(p, k)) ?_ x
  apply IsLocalization.map_unique
  intro w
  simp only [RingHom.comp_apply, _root_.WittVector.FractionRing.frobenius_algebraMap,
    liftConstants_algebraMap]

/-- A map to a nontrivial ring where p is regular ensures the lift is injective. -/
theorem liftConstants_injective {R : Type*} [CommRing R] [Nontrivial R]
    (f : Wk →+* A) (θ : A →+* R) (hp : IsRegular (p : R)) :
    Function.Injective (liftConstants p f) := by
  have : Nontrivial (L R) :=
    (IsLocalization.injective _ (Submonoid.powers_le.mpr hp.mem_nonZeroDivisors)).nontrivial
  have : Nontrivial (L A) := (Localization.awayNatCastMap p θ).domain_nontrivial
  exact (liftConstants p f).injective

end TauCeti.WittVector.FractionRing
