/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Finsupp
public import TauCeti.RingTheory.PowerSeries.Expansion
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Power series coordinates of a completed free polynomial module

The `X`-adic completion of a free polynomial module consists of families
of power series with finite support modulo each power of `X`.
-/

public section

noncomputable section

open Polynomial

namespace AdicCompletion

variable {R ι : Type*} [CommRing R]

private def augmentation (R : Type*) [CommRing R] : R[X] →ₐ[R] R :=
  { constantCoeff with commutes' := fun r ↦ by simp }

private theorem ker_augmentation (R : Type*) [CommRing R] :
    RingHom.ker ((augmentation R) : R[X] →+* R) = Ideal.span {X} := ker_constantCoeff

variable (R) in
/-- Expansion in the polynomial variable. -/
def polynomialEquiv :
    AdicCompletion (Ideal.span {(X : R[X])}) R[X] ≃ₐ[R] PowerSeries R :=
  (augmentation R).completionEquivOfKer (ker_augmentation R) isRegular_X.left

lemma polynomialEquiv_of (p : R[X]) :
    polynomialEquiv R (of (Ideal.span {X}) R[X] p) = (p : PowerSeries R) := by
  rw [polynomialEquiv, AlgHom.completionEquivOfKer_of,
    ← AlgHom.expansionOfKer_unique _ _ _ (coeToPowerSeries.algHom R) (by simp)]
  simp

lemma polynomialEquiv_dvd_iff (a : AdicCompletion (Ideal.span {(X : R[X])}) R[X]) (n : ℕ) :
    PowerSeries.X ^ n ∣ polynomialEquiv R a ↔ a.val n = 0 := by
  change _ ↔ a ∈ LinearMap.ker (eval (Ideal.span {X}) R[X] n)
  rw [← pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _), Ideal.smul_top_eq_map,
    Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton,
    Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
  rw [← map_dvd_iff (polynomialEquiv R), map_pow, map_pow, algebraMap_apply,
    polynomialEquiv_of, show algebraMap R[X] R[X] X = X from rfl, coe_X]

variable (R ι) in
/-- Read a completed family as a family of power series. -/
def polynomialCoordinates :
    AdicCompletion (Ideal.span {(X : R[X])}) (ι →₀ R[X]) →ₗ[R] ι → PowerSeries R :=
  LinearMap.pi fun i ↦ (polynomialEquiv R).toLinearMap.comp
    (((LinearMap.proj i ∘ₗ coordinates (Ideal.span {X})).restrictScalars R[X]).restrictScalars R)

lemma polynomialCoordinates_apply
    (a : AdicCompletion (Ideal.span {(X : R[X])}) (ι →₀ R[X])) (i : ι) :
    polynomialCoordinates R ι a i = polynomialEquiv R (coordinates _ a i) :=
  (rfl)

lemma polynomialCoordinates_of (a : ι →₀ R[X]) (i : ι) :
    polynomialCoordinates R ι (of (Ideal.span {X}) _ a) i = (a i : PowerSeries R) := by
  rw [polynomialCoordinates_apply, coordinates_of, polynomialEquiv_of]

theorem polynomialCoordinates_injective :
    Function.Injective (polynomialCoordinates R ι) := by
  intro a b h
  exact coordinates_injective _ (funext fun i ↦ (polynomialEquiv R).injective (congrFun h i))

theorem mem_range_polynomialCoordinates_iff (a : ι → PowerSeries R) :
    a ∈ LinearMap.range (polynomialCoordinates R ι) ↔
      ∀ n : ℕ, {i | ¬ PowerSeries.X ^ n ∣ a i}.Finite := by
  constructor
  · rintro ⟨b, rfl⟩ n
    simp only [polynomialCoordinates_apply, polynomialEquiv_dvd_iff]
    exact coordinates_finite _ _ _
  · intro h
    let b := fun i ↦ (polynomialEquiv R).symm (a i)
    have hb : b ∈ LinearMap.range (coordinates (Ideal.span {X})) := by
      rw [mem_range_coordinates_iff]
      intro n
      simpa only [Ne, ← polynomialEquiv_dvd_iff, b, AlgEquiv.apply_symm_apply] using h n
    obtain ⟨c, hc⟩ := hb
    exact ⟨c, funext fun i ↦ by rw [polynomialCoordinates_apply, hc]; exact
      (polynomialEquiv R).apply_symm_apply _⟩

end AdicCompletion
