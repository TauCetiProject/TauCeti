/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Units.HaarFiltration
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.Haar
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded

/-!
# Finite ideles congruent to one at a place

Let `R` be a Dedekind domain with fraction field `K`, countably many places and finite residue
fields, and let `d^×x_f` be the Haar measure on the finite ideles giving the everywhere-integral
finite ideles `Ôˣ = ∏_w 𝒪_wˣ` mass one. Fix a place `v` and `n : ℕ`. The finite ideles whose
component at `v` lies in the `n`-th unit group `U(K_v,n)` and whose component at every other place
lies in `𝒪_wˣ` form a box of the restricted product, of `d^×x_f` mass
`[U(K_v,0) : U(K_v,n)]⁻¹`: by `haarMeasure_integralUnits_eq_map_restrictedHaar`,
`d^×x_f` is the restricted product of the local measures `d^×x_w` with `d^×x_w(𝒪_wˣ) = 1`, and
the box has mass `∏_w d^×x_w(C_w) = d^×x_v(U(K_v,n))`. When `v` has absolute norm `q` and
`n = m + 1`, the mass is `((q - 1) q ^ m)⁻¹`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.units_adicCompletionIntegers_eq_unitFiltration_zero`: the
  units of `𝒪_v` form the depth-zero step `U(K_v,0)` of the unit filtration.
* `IsDedekindDomain.FiniteAdeleRing.haarMeasure_unitFiltrationBox`: the box has mass
  `[U(K_v,0) : U(K_v,n)]⁻¹`.
* `IsDedekindDomain.FiniteAdeleRing.haarMeasure_unitFiltrationBox_succ`: in positive depth
  `m + 1` the mass is `((N v - 1) N v ^ m)⁻¹`, `N v = Ideal.absNorm v.asIdeal`.
-/

public section
noncomputable section

open MeasureTheory Measure RestrictedProduct TauCeti
open scoped RestrictedProduct ENNReal WithZero

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

namespace HeightOneSpectrum

/-- **The units of `𝒪_v` are the depth-zero unit group.** The units of the ring of integers
`𝒪_v`, as a subgroup of `K_vˣ`, are the depth-zero step `U(K_v,0)` of the unit filtration of the
nonarchimedean local field `K_v`. -/
theorem units_adicCompletionIntegers_eq_unitFiltration_zero (v : HeightOneSpectrum R)
    [Finite (R ⧸ v.asIdeal)] :
    (Submonoid.ofClass (v.adicCompletionIntegers K)).units =
      unitFiltration (v.adicCompletion K) 0 := by
  ext u
  rw [mem_unitFiltration_zero_adicCompletion_iff, Submonoid.mem_units_iff]
  change (u : v.adicCompletion K) ∈ v.adicCompletionIntegers K ∧
    ((u⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) ∈ v.adicCompletionIntegers K ↔ _
  have h0 : 0 < Valued.v (u : v.adicCompletion K) :=
    pos_iff_ne_zero.mpr (Valuation.ne_zero_iff _ |>.mpr u.ne_zero)
  rw [mem_adicCompletionIntegers, mem_adicCompletionIntegers, Units.val_inv_eq_inv_val,
    map_inv₀, inv_le_one₀ h0]
  exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩

end HeightOneSpectrum

namespace FiniteAdeleRing

open HeightOneSpectrum

variable (K) in
/-- The box of finite ideles congruent to one modulo `v ^ n` at the place `v`: its factor at `v`
is the `n`-th unit group `U(K_v,n)`, and its factor at every other place `w` is `𝒪_wˣ`. -/
def unitFiltrationBox [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
    [DecidableEq (HeightOneSpectrum R)] (v : HeightOneSpectrum R) (n : ℕ) :
    Set 𝔸ᶠ[R, K]ˣ :=
  unitsContinuousMulEquiv R K ⁻¹' box (Function.update
    (fun w : HeightOneSpectrum R ↦
      ((Submonoid.ofClass (w.adicCompletionIntegers K)).units : Set (w.adicCompletion K)ˣ))
    v (unitFiltration (v.adicCompletion K) n : Set (v.adicCompletion K)ˣ))

/-- `unitFiltrationBox K v n` unfolded: the preimage of the box with factor `U(K_v,n)` at `v`
and `𝒪_wˣ` elsewhere. -/
theorem unitFiltrationBox_def [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
    [DecidableEq (HeightOneSpectrum R)] (v : HeightOneSpectrum R) (n : ℕ) :
    unitFiltrationBox K v n = unitsContinuousMulEquiv R K ⁻¹' box (Function.update
      (fun w : HeightOneSpectrum R ↦
        ((Submonoid.ofClass (w.adicCompletionIntegers K)).units : Set (w.adicCompletion K)ˣ))
      v (unitFiltration (v.adicCompletion K) n : Set (v.adicCompletion K)ˣ)) :=
  (rfl)

variable [Countable (HeightOneSpectrum R)] [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
  [∀ v : HeightOneSpectrum R, MeasurableSpace (v.adicCompletion K)]
  [∀ v : HeightOneSpectrum R, BorelSpace (v.adicCompletion K)]
  [DecidableEq (HeightOneSpectrum R)]

variable (R K) in
/-- **The mass of the finite ideles congruent to one at `v`.** The Haar measure on the finite
ideles giving `Ôˣ` mass one gives the finite ideles in `U(K_v,n)` at `v` and in `𝒪_wˣ` at every
other place `w` the mass `[U(K_v,0) : U(K_v,n)]⁻¹`. -/
theorem haarMeasure_unitFiltrationBox (v : HeightOneSpectrum R) (n : ℕ) :
    haarMeasure (integralUnitsPositiveCompacts R K) (unitFiltrationBox K v n) =
      ((unitFiltration (v.adicCompletion K) n).relIndex
        (unitFiltration (v.adicCompletion K) 0) : ℝ≥0∞)⁻¹ := by
  have hμ (w : HeightOneSpectrum R) :
      unitsHaar (w.adicCompletion K) (Submonoid.ofClass (w.adicCompletionIntegers K)).units =
        1 := by
    rw [units_adicCompletionIntegers_eq_unitFiltration_zero, unitsHaar_unitFiltration_zero]
  rw [haarMeasure_integralUnits_eq_map_restrictedHaar R K _ hμ,
    show ⇑(unitsContinuousMulEquiv R K).symm =
      ⇑(unitsContinuousMulEquiv R K).symm.toHomeomorph.toMeasurableEquiv from rfl,
    MeasurableEquiv.map_apply, unitFiltrationBox_def]
  have hid (x) : unitsContinuousMulEquiv R K
      ((unitsContinuousMulEquiv R K).symm.toHomeomorph.toMeasurableEquiv x) = x :=
    (unitsContinuousMulEquiv R K).apply_symm_apply x
  rw [Set.preimage_preimage]
  simp only [hid, Set.preimage_id']
  rw [restrictedHaar_box_eq_finprod _ _ _ ((Filter.eventually_cofinite_ne v).mono fun w hw ↦
      Function.update_of_ne hw _ _), finprod_eq_single _ v fun w hw ↦ by
      rw [Function.update_of_ne hw, hμ], Function.update_self, unitsHaar_unitFiltration]

variable (R K) in
/-- **The mass of the finite ideles congruent to one modulo `v ^ (m + 1)`.** If `v` has absolute
norm `q = Ideal.absNorm v.asIdeal`, the Haar measure on the finite ideles giving `Ôˣ` mass one
gives the finite ideles in `U(K_v,m+1)` at `v` and in `𝒪_wˣ` at every other place the mass
`((q - 1) q ^ m)⁻¹`. -/
theorem haarMeasure_unitFiltrationBox_succ (v : HeightOneSpectrum R) (m : ℕ) :
    haarMeasure (integralUnitsPositiveCompacts R K) (unitFiltrationBox K v (m + 1)) =
      (((Ideal.absNorm v.asIdeal - 1) * Ideal.absNorm v.asIdeal ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [haarMeasure_unitFiltrationBox, relIndex_unitFiltration_succ_zero,
    natCard_residueField_adicCompletion_eq_absNorm]

end FiniteAdeleRing

end IsDedekindDomain
