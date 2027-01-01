/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.Localization.Away.Quotient
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Ideal

/-!
# Changing between a standard chart and a linear chart

For a homogeneous ideal over a commutative ring, `Ideal.IsHomogeneous.exists_chartEquiv`
identifies the coordinate rings on the overlap of the charts `ℓ = 1` and `x_i = 1` and gives
the images of the coordinates. Over a field, `Ideal.exists_standardChart_eval` evaluates
the standard chart ring at a common zero where `ℓ` is nonzero.

The change of chart `x ↦ x / ℓ(x)` follows B. Braams, `lean-POLY`
(<https://github.com/bjbraams/lean-POLY>), `POLY/Nullstellensatz/Chart.lean`, which compares the
charts of two linear forms.
-/

public section

open MvPolynomial
open TauCeti

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Ideal

section Chart

variable {k : Type*} [CommRing k] {n : ℕ}
variable {I : Ideal (MvPolynomial (Fin (n + 1)) k)}
  (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) k))
  {A : Type*} [CommSemiring A] [Algebra k A] (ψ : MvPolynomial (Fin (n + 1)) k →ₐ[k] A)
  (hψ : ∀ f ∈ I, ψ f = 0)

variable (I) in
/-- The ring of the open set `x_i ≠ 0` of the zero set of `I` in the chart `ℓ = 1`. -/
abbrev LinearChart (ℓ : MvPolynomial (Fin (n + 1)) k) (i : Fin (n + 1)) : Type _ :=
  Localization.Away (Ideal.Quotient.mk (I ⊔ Ideal.span {ℓ - 1}) (X i))

variable (I) in
/-- The ring of the open set `ℓ ≠ 0` of the zero set of `I` in the standard chart `x_i = 1`. -/
abbrev StandardChart (ℓ : MvPolynomial (Fin (n + 1)) k) (i : Fin (n + 1)) : Type _ :=
  Localization.Away (Ideal.Quotient.mk
    (I.map (RingHomClass.toRingHom (dehomogenize (R := k) i))) (dehomogenize i ℓ))

variable (I) in
/-- The class of a polynomial in the chart `ℓ = 1`. -/
noncomputable def toLinearChart (ℓ : MvPolynomial (Fin (n + 1)) k) (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) k →ₐ[k] LinearChart I ℓ i :=
  (Algebra.algHom k _ _).comp (Ideal.Quotient.mkₐ k (I ⊔ Ideal.span {ℓ - 1}))

variable (I) in
/-- The class of the dehomogenization of a polynomial in the standard chart `x_i = 1`. -/
noncomputable def toStandardChart (ℓ : MvPolynomial (Fin (n + 1)) k) (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) k →ₐ[k] StandardChart I ℓ i :=
  ((Algebra.algHom k _ _).comp (Ideal.Quotient.mkₐ k
    (I.map (RingHomClass.toRingHom (dehomogenize (R := k) i))))).comp (dehomogenize i)

variable {ℓ : MvPolynomial (Fin (n + 1)) k} {i : Fin (n + 1)}

/-- Compute the class of a polynomial in the localized quotient. -/
theorem toLinearChart_apply (f : MvPolynomial (Fin (n + 1)) k) :
    toLinearChart I ℓ i f = algebraMap _ _ (Ideal.Quotient.mk (I ⊔ Ideal.span {ℓ - 1}) f) := by
  rw [toLinearChart, AlgHom.comp_apply,
    Algebra.algHom, IsScalarTower.toAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk]

/-- Compute the class of a polynomial in the localized quotient. -/
theorem toStandardChart_apply (f : MvPolynomial (Fin (n + 1)) k) :
    toStandardChart I ℓ i f = algebraMap _ _ (Ideal.Quotient.mk
      (I.map (RingHomClass.toRingHom (dehomogenize (R := k) i))) (dehomogenize i f)) := by
  rw [toStandardChart, AlgHom.comp_apply, AlgHom.comp_apply,
    Algebra.algHom, IsScalarTower.toAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk]

private theorem toLinearChart_eq_zero {f : MvPolynomial (Fin (n + 1)) k} (hf : f ∈ I) :
    toLinearChart I ℓ i f = 0 := by
  rw [toLinearChart_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hf), map_zero]

private theorem toLinearChart_self : toLinearChart I ℓ i ℓ = 1 := by
  rw [toLinearChart_apply, Ideal.Quotient.mk_eq_one_iff_sub_mem _ |>.mpr
    (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)), map_one]

private theorem toStandardChart_eq_zero {f : MvPolynomial (Fin (n + 1)) k} (hf : f ∈ I) :
    toStandardChart I ℓ i f = 0 := by
  have h : Ideal.Quotient.mk (I.map (RingHomClass.toRingHom (dehomogenize (R := k) i)))
      (dehomogenize i f) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    simpa only [RingHom.coe_coe] using
      Ideal.mem_map_of_mem (RingHomClass.toRingHom (dehomogenize (R := k) i)) hf
  rw [toStandardChart_apply, h, map_zero]

private theorem toStandardChart_X_self : toStandardChart I ℓ i (X i) = 1 := by
  rw [toStandardChart_apply, dehomogenize_X, Fin.insertNth_apply_same, map_one, map_one]

/-- The map `x ↦ ψ(x) / ψ(ℓ)` on the chart `ℓ = 1`. -/
private noncomputable def linearChartLift (hℓ : ℓ.IsHomogeneous 1) {w : A} (hw : ψ ℓ * w = 1)
    (hi : ψ (X i) = 1) : LinearChart I ℓ i →ₐ[k] A :=
  (IsLocalization.Away.quotientAlgHomEquiv (I ⊔ Ideal.span {ℓ - 1}) (X i)).symm
    ⟨aeval (w • fun j ↦ ψ (X j)), hI.sup_span_le_ker_aeval ψ hψ hℓ hw,
      by simpa [hi] using IsUnit.of_mul_eq_one_right _ hw⟩

private theorem linearChartLift_toLinearChart (hℓ : ℓ.IsHomogeneous 1) {w : A}
    (hw : ψ ℓ * w = 1) (hi : ψ (X i) = 1) (f : MvPolynomial (Fin (n + 1)) k) :
    linearChartLift hI ψ hψ hℓ hw hi (toLinearChart I ℓ i f) = aeval (w • fun j ↦ ψ (X j)) f := by
  simp [linearChartLift, toLinearChart_apply]

/-- The map `x ↦ ψ(x) / ψ(x_i)` on the standard chart `x_i = 1`. -/
private noncomputable def standardChartLift (hℓ : ℓ.IsHomogeneous 1) {z : A}
    (hz : ψ (X i) * z = 1) (hψℓ : ψ ℓ = 1) : StandardChart I ℓ i →ₐ[k] A :=
  (IsLocalization.Away.quotientAlgHomEquiv
    (I.map (RingHomClass.toRingHom (dehomogenize (R := k) i))) (dehomogenize i ℓ)).symm
    ⟨aeval fun j ↦ z * ψ (X (i.succAbove j)), hI.map_dehomogenize_le_ker_aeval ψ hψ hz, by
      simpa [-aeval_dehomogenize,
        ℓ.aeval_mul_dehomogenize i (x := fun j ↦ ψ (X j)) ((mul_comm _ _).trans hz),
        hℓ.aeval_smul_comp_X, hψℓ] using IsUnit.of_mul_eq_one_right _ hz⟩

private theorem standardChartLift_toStandardChart (hℓ : ℓ.IsHomogeneous 1) {z : A}
    (hz : ψ (X i) * z = 1) (hψℓ : ψ ℓ = 1) (f : MvPolynomial (Fin (n + 1)) k) :
    standardChartLift hI ψ hψ hℓ hz hψℓ (toStandardChart I ℓ i f) =
      aeval (z • fun j ↦ ψ (X j)) f := by
  simp [-aeval_dehomogenize, standardChartLift, toStandardChart_apply,
    f.aeval_mul_dehomogenize i (x := fun j ↦ ψ (X j)) ((mul_comm _ _).trans hz)]

/-- Algebra maps out of the ring of the chart `ℓ = 1` are determined by the images of the
variables. -/
private theorem linearChart_algHom_ext {A : Type*} [Semiring A] [Algebra k A]
    {φ₁ φ₂ : LinearChart I ℓ i →ₐ[k] A}
    (h : ∀ j, φ₁ (toLinearChart I ℓ i (X j)) = φ₂ (toLinearChart I ℓ i (X j))) : φ₁ = φ₂ := by
  refine IsLocalization.algHom_ext
    (Submonoid.powers (Ideal.Quotient.mk (I ⊔ Ideal.span {ℓ - 1}) (X i)))
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun j ↦ ?_))
  simpa only [toLinearChart, AlgHom.comp_apply] using h j

/-- Algebra maps out of the ring of the standard chart `x_i = 1` are determined by the images of
the variables. -/
private theorem standardChart_algHom_ext {A : Type*} [Semiring A] [Algebra k A]
    {φ₁ φ₂ : StandardChart I ℓ i →ₐ[k] A}
    (h : ∀ j, φ₁ (toStandardChart I ℓ i (X j)) = φ₂ (toStandardChart I ℓ i (X j))) : φ₁ = φ₂ := by
  refine IsLocalization.algHom_ext (Submonoid.powers (Ideal.Quotient.mk
      (I.map (RingHomClass.toRingHom (dehomogenize (R := k) i))) (dehomogenize i ℓ)))
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun j ↦ ?_))
  simpa only [toStandardChart, AlgHom.comp_apply, dehomogenize_X, Fin.insertNth_apply_succAbove]
    using h (i.succAbove j)

include hI in
/-- The change of chart: the open set `x_i ≠ 0` of the chart `ℓ = 1` is isomorphic to the open set
`ℓ ≠ 0` of the chart `x_i = 1`, by `x ↦ x / ℓ(x)` and `x ↦ x / x_i`. -/
theorem IsHomogeneous.exists_chartEquiv (hℓ : ℓ.IsHomogeneous 1) :
    ∃ (e : LinearChart I ℓ i ≃ₐ[k] StandardChart I ℓ i) (w : StandardChart I ℓ i),
      toStandardChart I ℓ i ℓ * w = 1 ∧
        ∀ j, e (toLinearChart I ℓ i (X j)) = w * toStandardChart I ℓ i (X j) := by
  obtain ⟨w, hw⟩ : ∃ w, toStandardChart I ℓ i ℓ * w = 1 :=
    ⟨_, (congrArg (· * _) (toStandardChart_apply ℓ)).trans (IsLocalization.Away.mul_invSelf _)⟩
  obtain ⟨z, hz⟩ : ∃ z, toLinearChart I ℓ i (X i) * z = 1 :=
    ⟨_, (congrArg (· * _) (toLinearChart_apply (X i))).trans (IsLocalization.Away.mul_invSelf _)⟩
  let F := linearChartLift hI (toStandardChart I ℓ i) (fun _ ↦ toStandardChart_eq_zero) hℓ hw
    toStandardChart_X_self
  let G := standardChartLift hI (toLinearChart I ℓ i) (fun _ ↦ toLinearChart_eq_zero) hℓ hz
    toLinearChart_self
  have hF (j) : F (toLinearChart I ℓ i (X j)) = w * toStandardChart I ℓ i (X j) := by
    simp [F, linearChartLift_toLinearChart]
  have hG (j) : G (toStandardChart I ℓ i (X j)) = z * toLinearChart I ℓ i (X j) := by
    simp [G, standardChartLift_toStandardChart]
  -- The scaling factors are inverse to each other: apply `F` to `x_i z = 1` and `G` to `ℓ w = 1`.
  have hFz : F z * w = 1 := by
    rw [mul_comm]
    simpa only [map_mul, map_one, hF, toStandardChart_X_self, mul_one] using congrArg F hz
  have hGw : G w * z = 1 := by
    rw [mul_comm]
    simpa only [map_mul, map_one, G, standardChartLift_toStandardChart, hℓ.aeval_smul_comp_X,
      pow_one, smul_eq_mul, toLinearChart_self, mul_one] using congrArg G hw
  refine ⟨AlgEquiv.ofAlgHom F G (standardChart_algHom_ext fun j ↦ ?_)
    (linearChart_algHom_ext fun j ↦ ?_), w, hw, hF⟩
  · simp [hG, hF, ← mul_assoc, hFz]
  · simp [hF, hG, ← mul_assoc, hGw]

end Chart

variable {k : Type*} [Field k] {n : ℕ}

/-- Evaluation at a point of the standard chart `x_i = 1` that is a zero of `I` and not of `ℓ`. -/
theorem exists_standardChart_eval {I : Ideal (MvPolynomial (Fin (n + 1)) k)}
    {ℓ : MvPolynomial (Fin (n + 1)) k} {i : Fin (n + 1)}
    {a : Fin n → k} (ha : i.insertNth 1 a ∈ zeroLocus k I)
    (hℓa : eval (i.insertNth 1 a) ℓ ≠ 0) :
    ∃ ε : StandardChart I ℓ i →ₐ[k] k,
      ∀ f, ε (toStandardChart I ℓ i f) = eval (i.insertNth 1 a) f := by
  refine ⟨(IsLocalization.Away.quotientAlgHomEquiv
    (I.map (RingHomClass.toRingHom (dehomogenize (R := k) i))) (dehomogenize i ℓ)).symm
    ⟨aeval a, mem_zeroLocus_iff_le_ker_aeval.mp (mem_zeroLocus_map_dehomogenize_iff.mpr ha),
      by simpa [aeval_eq_eval] using hℓa.isUnit⟩, fun f ↦ ?_⟩
  simp [toStandardChart_apply, aeval_eq_eval]

end Ideal
