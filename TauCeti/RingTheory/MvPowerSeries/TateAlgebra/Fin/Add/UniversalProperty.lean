/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UniversalProperty

import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Fin.Add.Basic

/-!
# Universal property formulas for finite-add splitting

The two directions of `TauCeti.MvPowerSeries.restrictedFinAddEquiv` over a complete ultrametric
normed commutative ring are evaluations. At positive polyradii,
`TauCeti.MvPowerSeries.restrictedFinAddEquiv_eq_restrictedEval₂OfPowBound` and
`TauCeti.MvPowerSeries.restrictedFinAddEquiv_symm_eq_restrictedEval₂OfPowBound` use
`RingHom.eq_restrictedEval₂OfPowBound`. At unit radii,
`TauCeti.MvPowerSeries.restrictedFinAddEquiv_eq_restrictedLift` and
`TauCeti.MvPowerSeries.restrictedFinAddEquiv_symm_eq_restrictedLift` follow from
`TauCeti.MvPowerSeries.restrictedLift_unique`.

See [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §§1.4, 5.1.
-/

public section

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries TauCeti.Huber

private theorem norm_prod_pow_X_image_le
    {A S : Type*} [NormedCommRing A] [IsUltrametricDist A] [NormedCommRing S]
    {n : ℕ} {c : Fin n → ℝ} [∀ i, Fact (0 < c i)]
    (ψ : IsRestricted.subring (R := A) c →+* S) (hψ : Isometry ψ)
    {a : Fin n → S} (hX : ∀ i, ψ ⟨X i, isRestricted_X c i⟩ = a i) (t : Fin n →₀ ℕ) :
    ‖∏ i, a i ^ t i‖ ≤ ‖(1 : A)‖ * t.prod (c · ^ ·) := by
  rw [← Finsupp.prod_fintype t (a · ^ ·) fun _ ↦ pow_zero _]
  have hnorm := (AddMonoidHomClass.isometry_iff_norm ψ).mp hψ
  have hprod :
      (⟨monomial t (1 : A), isRestricted_monomial c t 1⟩ : IsRestricted.subring c) =
        t.prod (fun i e ↦ (⟨X i, isRestricted_X c i⟩ : IsRestricted.subring c) ^ e) := by
    rw [mk_monomial_eq_algebraMap_mul_prod, map_one, one_mul]
  rw [← norm_monomial t (1 : A), hprod, ← hnorm]
  simp only [map_finsuppProd, map_pow, hX, le_refl]

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] {k m : ℕ}

section PositiveRadii

variable {r : Fin (k + m) → ℝ} [∀ i, Fact (0 < r i)]

local notation "Inner" => IsRestricted.subring (R := R) (r ∘ Fin.castAdd m)
local notation "Iter" => IsRestricted.subring (R := Inner) (r ∘ Fin.natAdd k)
local notation "split" => restrictedFinAddEquiv (R := R) (r := r)
local notation "splitArgs" =>
  Fin.addCases (motive := fun _ ↦ Iter)
    (fun i ↦ algebraMap Inner Iter (Subtype.mk (X i) (isRestricted_X _ i)))
    (fun j ↦ (Subtype.mk (X j) (isRestricted_X _ j) : Iter))
local notation "flatArgs" => (fun j : Fin m ↦
  Subtype.mk (X (Fin.natAdd k j)) (isRestricted_X r (Fin.natAdd k j)))

private theorem split_apply_X (i : Fin (k + m)) :
    (split) ⟨X i, isRestricted_X r i⟩ = splitArgs i := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.addCases_left, restrictedFinAddEquiv_X_castAdd]
  · rw [Fin.addCases_right, restrictedFinAddEquiv_X_natAdd]

variable [CompleteSpace R]

/-- At positive polyradii, splitting is bounded-power evaluation at the inner variables
embedded as constants and at the outer variables. -/
theorem restrictedFinAddEquiv_eq_restrictedEval₂OfPowBound :
    (split).toRingHom =
      RingHom.restrictedEval₂OfPowBound (algebraMap R Iter) splitArgs (C := 1) (D := ‖(1 : R)‖)
        (fun a ↦ by
          rw [IsScalarTower.algebraMap_eq R Inner Iter, RingHom.comp_apply,
            norm_algebraMap_isRestrictedSubring, norm_algebraMap_isRestrictedSubring, one_mul])
        (by
          exact norm_prod_pow_X_image_le (split).toRingHom isometry_restrictedFinAddEquiv
            split_apply_X) :=
  RingHom.eq_restrictedEval₂OfPowBound _ _ _ _ _ isometry_restrictedFinAddEquiv.continuous
    restrictedFinAddEquiv_algebraMap split_apply_X

/-- At positive polyradii, flattening is bounded-power evaluation via the first-block
coefficient embedding and the second-block variables. -/
theorem restrictedFinAddEquiv_symm_eq_restrictedEval₂OfPowBound :
    (split).symm.toRingHom =
      RingHom.restrictedEval₂OfPowBound
        (restrictedFinAddFirstBlockAlgHom (R := R) (r := r)).toRingHom flatArgs
        (C := 1) (D := ‖(1 : Inner)‖)
        (fun f ↦ by
          rw [one_mul]
          exact (norm_restrictedFinAddFirstBlockAlgHom (R := R) (r := r) f).le)
        (by
          exact norm_prod_pow_X_image_le (split).symm.toRingHom
            isometry_restrictedFinAddEquiv_symm restrictedFinAddEquiv_symm_X) := by
  refine RingHom.eq_restrictedEval₂OfPowBound _ _ _ _ _
    isometry_restrictedFinAddEquiv_symm.continuous ?_ restrictedFinAddEquiv_symm_X
  intro f
  exact (split).symm_apply_eq.mpr (restrictedFinAddEquiv_restrictedFinAddFirstBlockAlgHom f).symm

end PositiveRadii

variable [CompleteSpace R]

local notation "Series[" T "," n "]" => IsRestricted.subring (R := T) (fun _ : Fin n ↦ 1)
local notation "splitSeries" => restrictedFinAddEquiv (R := R) (r := fun _ : Fin (k + m) ↦ 1)

/-- Splitting unit-radius restricted series evaluates the first block as coefficients and the
second block as outer variables, extending the constant-series inclusion of `R`. -/
theorem restrictedFinAddEquiv_eq_restrictedLift :
    (splitSeries).toRingHom =
      restrictedLift (φ := algebraMap R Series[Series[R, k], m])
        (by
          rw [IsScalarTower.algebraMap_eq R Series[R, k] Series[Series[R, k], m], RingHom.coe_comp]
          exact (isometry_algebraMap_isRestrictedSubring (R := Series[R, k])).continuous.comp
            (isometry_algebraMap_isRestrictedSubring (R := R)).continuous)
        (b := Fin.addCases
          (fun i ↦ algebraMap Series[R, k] Series[Series[R, k], m] ⟨X i, isRestricted_X _ i⟩)
          (fun j ↦ (⟨X j, isRestricted_X _ j⟩ : Series[Series[R, k], m])))
        (Fin.addCases
          (fun i ↦ by simpa only [Fin.addCases_left] using
            isPowerBounded_algebraMap (σ := Fin m) (isPowerBounded_X (R := R) i))
          (fun j ↦ by simpa only [Fin.addCases_right] using
            isPowerBounded_X (R := Series[R, k]) j)) := by
  rw [restrictedFinAddEquiv_eq_restrictedEval₂OfPowBound]
  exact restrictedLift_unique _ _ (RingHom.continuous_restrictedEval₂OfPowBound _ _ _ _)
    (RingHom.restrictedEval₂OfPowBound_algebraMap _ _ _ _)
    (RingHom.restrictedEval₂OfPowBound_X _ _ _ _)

/-- Flattening unit-radius restricted series evaluates coefficients by including the first block
and sends the outer variables to the second block. -/
theorem restrictedFinAddEquiv_symm_eq_restrictedLift :
    (splitSeries).symm.toRingHom =
      restrictedLift
        (φ := (restrictedFinAddFirstBlockAlgHom (R := R) (r := fun _ : Fin (k + m) ↦ 1)).toRingHom)
        isometry_restrictedFinAddFirstBlockAlgHom.continuous
        (b := fun j ↦ ⟨X (Fin.natAdd k j), isRestricted_X _ _⟩)
        (fun j ↦ isPowerBounded_X (Fin.natAdd k j)) := by
  rw [restrictedFinAddEquiv_symm_eq_restrictedEval₂OfPowBound]
  exact restrictedLift_unique _ _ (RingHom.continuous_restrictedEval₂OfPowBound _ _ _ _)
    (RingHom.restrictedEval₂OfPowBound_algebraMap _ _ _ _)
    (RingHom.restrictedEval₂OfPowBound_X _ _ _ _)

end TauCeti.MvPowerSeries
