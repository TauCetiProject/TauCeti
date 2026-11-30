/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Sum
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UniversalProperty

/-!
# Iteration of unit-radius restricted series

The two directions of `TauCeti.MvPowerSeries.restrictedFinAddEquiv` over a complete ultrametric
normed commutative ring are evaluations. The formulas
`TauCeti.MvPowerSeries.restrictedFinAddEquiv_eq_restrictedLift` and
`TauCeti.MvPowerSeries.restrictedFinAddEquiv_symm_eq_restrictedLift` follow from
`TauCeti.MvPowerSeries.restrictedLift_unique`.

See [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §§1.4, 5.1.
-/

public section

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries TauCeti.Huber

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] {k m : ℕ}

local notation "Series[" T "," n "]" => IsRestricted.subring (R := T) (fun _ : Fin n ↦ 1)
local notation "splitSeries" => restrictedFinAddEquiv (R := R) (r := fun _ : Fin (k + m) ↦ 1)

/-- Splitting unit-radius restricted series evaluates the first block as coefficients and the
second block as outer variables, extending the constant-series inclusion of `R`. -/
theorem restrictedFinAddEquiv_eq_restrictedLift :
    (splitSeries).toRingHom =
      restrictedLift (φ := algebraMap R Series[Series[R, k], m])
        ((isometry_algebraMap_isRestrictedSubring (R := Series[R, k])).continuous.comp
          (isometry_algebraMap_isRestrictedSubring (R := R)).continuous)
        (b := Fin.addCases
          (fun i ↦ algebraMap Series[R, k] Series[Series[R, k], m] ⟨X i, isRestricted_X _ i⟩)
          (fun j ↦ (⟨X j, isRestricted_X _ j⟩ : Series[Series[R, k], m])))
        (by
          intro l
          induction l using Fin.addCases with
          | left i =>
            have h : IsPowerBounded ((splitSeries) ⟨X (Fin.castAdd m i), isRestricted_X _ _⟩) :=
              (isPowerBounded_ringEquiv_iff (splitSeries)
                isometry_restrictedFinAddEquiv.continuous
                isometry_restrictedFinAddEquiv_symm.continuous).mpr (isPowerBounded_X _)
            rw [Fin.addCases_left]
            rw [restrictedFinAddEquiv_X_castAdd] at h
            -- The composed radii in the generator rule reduce to the constant unit radii.
            exact h
          | right j =>
            simpa only [Fin.addCases_right] using (isPowerBounded_X (R := Series[R, k]) j)) := by
  refine restrictedLift_unique _ _ isometry_restrictedFinAddEquiv.continuous ?_ ?_
  · intro a
    -- The two composed radii in the coefficient rule are definitionally the unit radii.
    exact restrictedFinAddEquiv_algebraMap a
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    -- Composing the unit radius with either block inclusion still gives the unit radius.
    · rw [Fin.addCases_left]
      exact restrictedFinAddEquiv_X_castAdd (R := R) (r := fun _ : Fin (k + m) ↦ 1) i
    · rw [Fin.addCases_right]
      exact restrictedFinAddEquiv_X_natAdd (R := R) (r := fun _ : Fin (k + m) ↦ 1) j

/-- Flattening unit-radius restricted series evaluates coefficients by including the first block
and sends the outer variables to the second block. -/
theorem restrictedFinAddEquiv_symm_eq_restrictedLift :
    (splitSeries).symm.toRingHom =
      restrictedLift
        (φ := (restrictedFinAddFirstBlockAlgHom (R := R) (r := fun _ : Fin (k + m) ↦ 1)).toRingHom)
        isometry_restrictedFinAddFirstBlockAlgHom.continuous
        (b := fun j ↦ ⟨X (Fin.natAdd k j), isRestricted_X _ _⟩)
        (fun j ↦ isPowerBounded_X (Fin.natAdd k j)) := by
  refine restrictedLift_unique _ _ isometry_restrictedFinAddEquiv_symm.continuous ?_ ?_
  · intro f
    exact (splitSeries).symm_apply_eq.mpr
      (restrictedFinAddEquiv_restrictedFinAddFirstBlockAlgHom
        (R := R) (r := fun _ : Fin (k + m) ↦ 1) f).symm
  · intro j
    -- The outer radius in the generator rule is the unit radius composed with `Fin.natAdd k`.
    exact (splitSeries).symm_apply_eq.mpr
      (restrictedFinAddEquiv_X_natAdd (R := R) (r := fun _ : Fin (k + m) ↦ 1) j).symm

end TauCeti.MvPowerSeries
