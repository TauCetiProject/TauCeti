/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Affinoid.Restricted

/-!
# Iteration of relative restricted series

For a completely normed ultrametric affinoid `K`-algebra `A`, the unit-radius case of
`TauCeti.MvPowerSeries.restrictedFinAddAlgEquiv` identifies `A⟨X,Y⟩` with `A⟨X⟩⟨Y⟩`.
The formulas `TauCeti.IsAffinoidAlgebra.restrictedFinAddAlgEquiv_eq_restrictedLift` and
`TauCeti.IsAffinoidAlgebra.restrictedFinAddAlgEquiv_symm_eq_restrictedLift` compute the two
directions via `TauCeti.IsAffinoidAlgebra.restrictedLift`, using
`TauCeti.IsAffinoidAlgebra.isRestricted_subring` for the relative affinoid algebras.

See [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §§1.4, 5.1.
-/

public section

namespace TauCeti.IsAffinoidAlgebra

open _root_.MvPowerSeries TauCeti.MvPowerSeries

variable {K A : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  {k m : ℕ}

local notation "Series[" T "," n "]" => IsRestricted.subring (R := T) (fun _ : Fin n ↦ 1)
local notation "splitSeries" =>
  restrictedFinAddAlgEquiv (S := K) (R := A) (r := fun _ : Fin (k + m) ↦ 1)

/-- Splitting `A⟨X,Y⟩` into `A⟨X⟩⟨Y⟩` evaluates the first block in the coefficient algebra
and the second block in the outer variables. Coefficients from `A` map to constants. -/
theorem restrictedFinAddAlgEquiv_eq_restrictedLift (hA : IsAffinoidAlgebra K A) :
    (splitSeries).toAlgHom =
      hA.restrictedLift ((hA.isRestricted_subring (τ := Fin k)).isRestricted_subring (τ := Fin m))
        ((IsScalarTower.toAlgHom K Series[A, k] Series[Series[A, k], m]).comp
          (IsScalarTower.toAlgHom K A Series[A, k]))
        (b := Fin.addCases
          (fun i ↦ algebraMap Series[A, k] Series[Series[A, k], m] ⟨X i, isRestricted_X _ i⟩)
          (fun j ↦ (⟨X j, isRestricted_X _ j⟩ : Series[Series[A, k], m])))
        (by
          intro l
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
          · rw [Fin.addCases_left]
            have := (hA.isRestricted_subring (τ := Fin k)).isNoetherianRing
            exact isPowerBounded_map (A := Series[Series[A, k], m]) (B := Series[A, k])
              ((hA.isRestricted_subring (τ := Fin k)).isRestricted_subring)
              (IsScalarTower.toAlgHom K Series[A, k] _) (isPowerBounded_X i)
          · simpa only [Fin.addCases_right] using (isPowerBounded_X (R := Series[A, k]) j)) := by
  have hIter : IsAffinoidAlgebra K Series[Series[A, k], m] :=
    (hA.isRestricted_subring (τ := Fin k)).isRestricted_subring
  apply hA.algHom_ext_isRestricted_subring (k := k + m) (B := Series[Series[A, k], m]) hIter
  · intro a
    simp only [AlgEquiv.toAlgHom_apply, coe_restrictedFinAddAlgEquiv,
      restrictedFinAddEquiv_algebraMap, restrictedLift_algebraMap, AlgHom.comp_apply,
      IsScalarTower.toAlgHom_apply,
      ← IsScalarTower.algebraMap_apply A Series[A, k] Series[Series[A, k], m]]
    rfl
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · simp only [AlgEquiv.toAlgHom_apply, coe_restrictedFinAddAlgEquiv,
        restrictedFinAddEquiv_X_castAdd, restrictedLift_X, Fin.addCases_left]
      rfl
    · simp only [AlgEquiv.toAlgHom_apply, coe_restrictedFinAddAlgEquiv,
        restrictedFinAddEquiv_X_natAdd, restrictedLift_X, Fin.addCases_right]

/-- Flattening `A⟨X⟩⟨Y⟩` into `A⟨X,Y⟩` evaluates coefficients by including the first block
and evaluates the outer variables in the second block. -/
theorem restrictedFinAddAlgEquiv_symm_eq_restrictedLift (hA : IsAffinoidAlgebra K A) :
    (splitSeries).symm.toAlgHom =
      (hA.isRestricted_subring (τ := Fin k)).restrictedLift
        (hA.isRestricted_subring (τ := Fin (k + m)))
        ((restrictedFinAddFirstBlockAlgHom (r := fun _ : Fin (k + m) ↦ 1)).restrictScalars K)
        (b := fun j ↦ ⟨X (Fin.natAdd k j), isRestricted_X _ _⟩)
        (fun j ↦ isPowerBounded_X (Fin.natAdd k j)) := by
  have hInner : IsAffinoidAlgebra K Series[A, k] := hA.isRestricted_subring
  have hFlat : IsAffinoidAlgebra K Series[A, k + m] := hA.isRestricted_subring
  apply hInner.algHom_ext_isRestricted_subring hFlat
  · intro f
    rw [AlgEquiv.toAlgHom_apply, restrictedLift_algebraMap, AlgHom.restrictScalars_apply,
      AlgEquiv.symm_apply_eq, coe_restrictedFinAddAlgEquiv]
    exact (restrictedFinAddEquiv_restrictedFinAddFirstBlockAlgHom
      (r := fun _ : Fin (k + m) ↦ 1) f).symm
  · intro j
    rw [AlgEquiv.toAlgHom_apply, restrictedLift_X, AlgEquiv.symm_apply_eq,
      coe_restrictedFinAddAlgEquiv]
    rw [restrictedFinAddEquiv_X_natAdd (r := fun _ : Fin (k + m) ↦ 1)]

end TauCeti.IsAffinoidAlgebra
