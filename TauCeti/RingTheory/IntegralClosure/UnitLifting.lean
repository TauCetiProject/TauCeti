/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Artinian.Module
import TauCeti.RingTheory.LocalRing.RingHom.Basic
import TauCeti.RingTheory.QuasiFinite.Basic

/-!
# Lifting units after localization of an integral algebra

A surjective map out of an integral algebra over a semilocal ring is surjective on units
(`RingHom.surjective_units_map_of_isIntegral`). Over an Artinian ring, the image of an integral
element under a homomorphism of algebras, which need not be commutative, is the image of a unit if
it is a unit (`AlgHom.exists_units_apply_eq_of_isUnit`). The localized lifting result
`AlgHom.exists_dvd_algebraMap_and_mul_apply_eq_mul_unit` supplies local unit lifting along
integral morphisms.
-/

public section

open scoped TensorProduct

namespace RingHom

/-- Units lift through a surjective map out of an integral algebra over a semilocal ring. -/
theorem surjective_units_map_of_isIntegral
    {R A C : Type*} [CommRing R] [CommRing A] [CommRing C]
    [Algebra R A] [Algebra.IsIntegral R A] [_root_.Finite (MaximalSpectrum R)]
    (φ : A →+* C) (hφ : Function.Surjective φ) :
    Function.Surjective (Units.map φ.toMonoidHom) := by
  intro u
  obtain ⟨x, hx⟩ := hφ u.val
  obtain ⟨y, hy⟩ := hφ (↑u⁻¹)
  let B := Algebra.adjoin R ({x, y} : Set A)
  have : Module.Finite R B := Algebra.finite_adjoin_of_finite_of_isIntegral
    ((Set.finite_singleton y).insert x) (fun z _ ↦ Algebra.IsIntegral.isIntegral z)
  have : _root_.Finite (MaximalSpectrum B) :=
    TauCeti.finite_maximalSpectrum_of_isIntegral_of_quasiFinite R
  let ψ := φ.comp B.val.toRingHom
  let a : B := ⟨x, Algebra.subset_adjoin (by simp)⟩
  let b : B := ⟨y, Algebra.subset_adjoin (by simp)⟩
  have hψ (z : B) : (ψ.rangeRestrict z : C) = φ z.val := by
    rw [RingHom.coe_rangeRestrict, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, Subalgebra.val_apply]
  have hab : ψ.rangeRestrict a * ψ.rangeRestrict b = 1 := by
    apply ψ.range.subtype_injective
    simp only [map_mul, map_one, Subring.subtype_apply, hψ, a, b, hx, hy, Units.mul_inv]
  obtain ⟨w, hw⟩ := RingHom.surjective_units_map_of_surjective ψ.rangeRestrict
    ψ.rangeRestrict_surjective (Units.mkOfMulEqOne _ _ hab)
  refine ⟨Units.map B.val.toRingHom.toMonoidHom w, Units.ext ?_⟩
  have hw' := congrArg (fun z : ψ.rangeˣ ↦ (z.val : C)) hw
  simp only [Units.coe_map, RingHom.coe_toMonoidHom, Units.val_mkOfMulEqOne, hψ] at hw'
  exact hw'.trans hx

end RingHom

namespace AlgHom

open scoped IsMulCommutative in
/-- **Units lift along homomorphisms of algebras over an Artinian ring.** If `b : B` is integral and
its image under a homomorphism `f` is a unit, then a unit of `B` has the same image. The algebras
need not be commutative. -/
theorem exists_units_apply_eq_of_isUnit {K A B : Type*} [CommRing K] [IsArtinianRing K] [Ring A]
    [Algebra K A] [Ring B] [Algebra K B] (f : B →ₐ[K] A) {b : B} (hbi : IsIntegral K b)
    (hb : IsUnit (f b)) : ∃ u : Bˣ, f u = f b := by
  -- Replace `B` by the finite commutative algebra `K[b]`, and `A` by its image.
  let R := Algebra.adjoin K {b}
  have : Module.Finite K R := Algebra.finite_adjoin_simple_of_isIntegral hbi
  let g : R →ₐ[K] A := f.comp R.val
  have : IsMulCommutative g.range := ⟨⟨by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    exact Subtype.ext (by simpa using congrArg g (mul_comm x y))⟩⟩
  have : Module.Finite K g.range :=
    .of_surjective g.rangeRestrict.toLinearMap g.rangeRestrict_surjective
  have : IsArtinianRing R := .of_finite K R
  have : IsArtinianRing g.range := .of_finite K g.range
  let x : R := ⟨b, Algebra.self_mem_adjoin_singleton K b⟩
  have hx : IsUnit (g.rangeRestrict x) :=
    IsArtinianRing.isUnit_of_mem_nonZeroDivisors <| mem_nonZeroDivisors_iff_right.mpr fun y hy ↦
      Subtype.ext (hb.mul_left_eq_zero.mp (by simpa [g, x] using congrArg Subtype.val hy))
  obtain ⟨u, hu⟩ := RingHom.surjective_units_map_of_surjective (g.rangeRestrict : R →+* g.range)
    g.rangeRestrict_surjective hx.unit
  exact ⟨Units.map (R.val : R →* B) u, by
    simpa [g, x] using congrArg (fun z : g.rangeˣ ↦ ((z : g.range) : A)) hu⟩

/-- For a surjection `φ : A →ₐ[R] C` with `A` integral over `R`, a prime `p` of `R`,
and a unit `u : Cˣ`, there are `s₁ s₂ s₃ ∈ p.primeCompl` and `a : A` such that
`a ∣ algebraMap R A s₂` and the images of `φ a` and `u * s₁` agree after multiplication
by the image of `s₃` in `C`. -/
theorem exists_dvd_algebraMap_and_mul_apply_eq_mul_unit
    {R A C : Type*} [CommRing R] [CommRing A] [CommRing C]
    [Algebra R A] [Algebra R C] [Algebra.IsIntegral R A]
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
  let φp : Ap →ₐ[Rp] Cp := Algebra.TensorProduct.map (AlgHom.id Rp Rp) φ
  have hφp : Function.Surjective φp :=
    Algebra.TensorProduct.map_surjective (AlgHom.id Rp Rp) φ Function.surjective_id hφ
  obtain ⟨vp, hvp⟩ := RingHom.surjective_units_map_of_isIntegral (R := Rp) φp.toRingHom hφp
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
