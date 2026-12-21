/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.QuasiFinite.Basic
import TauCeti.RingTheory.LocalRing.RingHom.Basic
import TauCeti.RingTheory.QuasiFinite.Basic

/-!
# Lifting units after localization of an integral quasi-finite algebra

A unit in a surjective quotient lifts over a neighbourhood of a given prime by clearing
denominators in the semilocal algebra over the local ring.
-/

public section

open scoped TensorProduct

namespace AlgHom

/-- After localizing an integral quasi-finite algebra `A` over `R` at a prime `p`, a unit in a
surjective quotient `φ : A →ₐ[R] C` lifts to `A` up to denominators in `p.primeCompl`. -/
theorem exists_unit_lift_data_of_isIntegral_of_quasiFinite
    {R A C : Type*} [CommRing R] [CommRing A] [CommRing C]
    [Algebra R A] [Algebra R C] [Algebra.IsIntegral R A] [Algebra.QuasiFinite R A]
    (φ : A →ₐ[R] C) (hφ : Function.Surjective φ)
    (p : Ideal R) [p.IsPrime] (u : Cˣ) :
    ∃ (s₁ s₂ s₃ : p.primeCompl) (a : A), a ∣ algebraMap R A s₂.val ∧
      algebraMap R C s₃.val * φ a = algebraMap R C s₃.val * (u.val * algebraMap R C s₁.val) := by
  let S := p.primeCompl
  let Rp := Localization.AtPrime p
  let Ap := Rp ⊗[R] A
  let Cp := Rp ⊗[R] C
  let _ : Algebra A Ap := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra C Cp := Algebra.TensorProduct.rightAlgebra
  let hlocA : IsLocalization (Algebra.algebraMapSubmonoid A S) Ap :=
    IsLocalization.tensorRight Rp S
  let hlocC : IsLocalization (Algebra.algebraMapSubmonoid C S) Cp :=
    IsLocalization.tensorRight Rp S
  have : _root_.Finite (MaximalSpectrum Ap) :=
    TauCeti.finite_maximalSpectrum_of_isIntegral_of_quasiFinite Rp
  let φp : Ap →ₐ[Rp] Cp := Algebra.TensorProduct.map (AlgHom.id Rp Rp) φ
  have hφp : Function.Surjective φp := LinearMap.lTensor_surjective Rp (g := φ.toLinearMap) hφ
  obtain ⟨vp, hvp⟩ := RingHom.surjective_units_map_of_surjective φp.toRingHom hφp
    (Units.map (algebraMap C Cp).toMonoidHom u)
  have hvp_val : φp vp.val = algebraMap C Cp u.val := congrArg Units.val hvp
  obtain ⟨⟨a, t₁⟩, h₁⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid A S) vp.val
  have ha : IsUnit (algebraMap A Ap a) := h₁ ▸ vp.isUnit.mul (IsLocalization.map_units Ap t₁)
  obtain ⟨_, ⟨s₂, hs₂, rfl⟩, hdvd⟩ :=
    (IsLocalization.algebraMap_isUnit_iff (M := Algebra.algebraMapSubmonoid A S)).mp ha
  obtain ⟨s₁, hs₁, hs₁_eq⟩ := t₁.property
  dsimp only at h₁
  rw [← hs₁_eq] at h₁
  have hliftC : algebraMap C Cp (φ a) = algebraMap C Cp (u.val * algebraMap R C s₁) := by
    have hmap (x : A) : φp (algebraMap A Ap x) = algebraMap C Cp (φ x) :=
      Algebra.TensorProduct.map_tmul (AlgHom.id Rp Rp) φ 1 x
    rw [← hmap a, ← h₁, map_mul, hvp_val, hmap, AlgHom.commutes, map_mul]
  obtain ⟨⟨_, ⟨s₃, hs₃, rfl⟩⟩, h₃⟩ :=
    IsLocalization.exists_of_eq (M := Algebra.algebraMapSubmonoid C S) hliftC
  exact ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, ⟨s₃, hs₃⟩, a, hdvd, by simpa only [map_mul] using h₃⟩

end AlgHom
