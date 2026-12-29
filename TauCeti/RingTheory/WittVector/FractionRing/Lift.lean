/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.WittVector.FractionRing.Padic
import TauCeti.NumberTheory.Padics.FractionField

/-!
# Extending maps out of the Witt vectors by inverting `p`

Let `k` be a field of characteristic `p` and `f : W(k) →+* A` a ring homomorphism. Since
`K(p, k) = W(k)[1/p]`, inverting `p` gives a ring homomorphism `K(p, k) →+* A[1/p]`. The unramified
coefficients of a `p`-adic period ring such as `B⁺_cris = A_cris[1/p]` arise in this way. This file
constructs the extension and records that it is compatible with ring homomorphisms `A →+* B`, with
`p`-adic scalars and with Frobenius.

## Main definitions

* `TauCeti.WittVector.FractionRing.liftAway`: the ring homomorphism `K(p, k) →+* A[1/p]` extending
  `f : W(k) →+* A`.

## Main results

* `TauCeti.WittVector.FractionRing.liftAway_padicMap`: compatibility with the scalars from `ℚ_[p]`.
* `TauCeti.WittVector.FractionRing.awayNatCastMap_liftAway`: compatibility with a map `A →+* B`.
* `TauCeti.WittVector.FractionRing.awayNatCastMap_liftAway_frobenius`: if `h : A →+* A` extends the
  Frobenius of `W(k)`, then its localization extends the Frobenius of `K(p, k)`.
* `TauCeti.WittVector.FractionRing.liftAway_injective`: the extension is injective when `p` is not
  nilpotent in `A`.

## Provenance

The construction of the map out of `W(k)[1/p]` and its compatibilities follow David Loeffler's
TauCeti pull request #69632, which treats the target `B⁺_cris`.
-/

public section

open scoped Isocrystal

namespace TauCeti.WittVector.FractionRing

variable (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

local notation "W" => _root_.WittVector p

section CommSemiring

variable {A B : Type*} [CommSemiring A] [CommSemiring B]

/-- The ring homomorphism `K(p, k) →+* A[1/p]` obtained from `f : W(k) →+* A` by inverting `p`. -/
noncomputable def liftAway (f : W k →+* A) : K(p, k) →+* Localization.Away (p : A) :=
  IsLocalization.map (M := Submonoid.powers (p : W k)) (T := Submonoid.powers (p : A))
    (Localization.Away (p : A)) f (Submonoid.powers_le.mpr (by simp))

/-- `liftAway p f` extends `f`. -/
@[simp]
theorem liftAway_algebraMap (f : W k →+* A) (x : W k) :
    liftAway p f (algebraMap (W k) K(p, k) x) = algebraMap A (Localization.Away (p : A)) (f x) :=
  IsLocalization.map_eq _ x

/-- `liftAway p f` is the only ring homomorphism extending `f`. -/
theorem eq_liftAway {f : W k →+* A} {g : K(p, k) →+* Localization.Away (p : A)}
    (hg : ∀ x, g (algebraMap (W k) K(p, k) x) = algebraMap A _ (f x)) : g = liftAway p f :=
  IsLocalization.ringHom_ext (Submonoid.powers (p : W k)) (RingHom.ext fun x ↦ by simp [hg])

/-- If `f : W(k) →+* A` sends the constants from `ℤ_[p]` to the scalars from `ℤ_[p]`, then
`liftAway p f` sends the constants from `ℚ_[p]` to the scalars from `ℚ_[p]`. -/
theorem liftAway_padicMap [Algebra ℤ_[p] A] [Algebra ℚ_[p] (Localization.Away (p : A))]
    [IsScalarTower ℤ_[p] ℚ_[p] (Localization.Away (p : A))] (f : W k →+* A)
    (hf : ∀ z, f (padicConstants p k z) = algebraMap ℤ_[p] A z) (q : ℚ_[p]) :
    liftAway p f (padicMap p k q) = algebraMap ℚ_[p] (Localization.Away (p : A)) q := by
  refine RingHom.congr_fun (f := (liftAway p f).comp (padicMap p k))
    (IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ_[p])) (RingHom.ext fun z ↦ ?_)) q
  simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p]]
  rw [PadicInt.algebraMap_apply, padicMap_coe, liftAway_algebraMap, hf,
    ← IsScalarTower.algebraMap_apply]

/-- Extending `f` and then applying the localization of `h` is extending `h ∘ f`. -/
@[simp]
theorem awayNatCastMap_liftAway (h : A →+* B) (f : W k →+* A) (x : K(p, k)) :
    Localization.awayNatCastMap p h (liftAway p f x) = liftAway p (h.comp f) x :=
  RingHom.congr_fun (f := (Localization.awayNatCastMap p h).comp (liftAway p f))
    (eq_liftAway p fun x ↦ by simp) x

/-- If `h : A →+* A` restricts to the Frobenius of `W(k)` along `f`, then its localization restricts
to the Frobenius of `K(p, k)` along `liftAway p f`. -/
theorem awayNatCastMap_liftAway_frobenius [PerfectRing k p] {h : A →+* A} {f : W k →+* A}
    (hf : ∀ w, h (f w) = f (_root_.WittVector.frobenius w)) (x : K(p, k)) :
    Localization.awayNatCastMap p h (liftAway p f x) = liftAway p f (φ(p, k) x) := by
  rw [awayNatCastMap_liftAway]
  refine (RingHom.congr_fun (f := (liftAway p f).comp (φ(p, k) : K(p, k) →+* K(p, k)))
    (eq_liftAway p fun w ↦ ?_) x).symm
  simp [_root_.WittVector.FractionRing.frobenius_algebraMap, hf]

/-- `liftAway p f` is injective when `p` is not nilpotent in `A`. -/
theorem liftAway_injective (f : W k →+* A) (hp : ¬IsNilpotent (p : A)) :
    Function.Injective (liftAway p f) := by
  have : Nontrivial (Localization.Away (p : A)) := by
    rwa [← not_subsingleton_iff_nontrivial,
      IsLocalization.subsingleton_iff (M := Submonoid.powers (p : A)),
      ← isNilpotent_iff_zero_mem_powers]
  exact (liftAway p f).injective

end CommSemiring

end TauCeti.WittVector.FractionRing
