/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Units.Haar.Filtration
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.Haar.Basic
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded

/-!
# Finite ideles congruent to one at a place

Let `R` be a Dedekind domain with fraction field `K`, countably many places and finite residue
fields, and let `d^×x_f` be the Haar measure on the finite ideles giving the everywhere-integral
finite ideles `Ôˣ = ∏_w 𝒪_wˣ` mass one. Fix a place `v` and `n : ℕ`. The finite ideles whose
component at `v` lies in the `n`-th unit group `U(K_v,n)` and whose component at every other place
lies in `𝒪_wˣ` form a box of the restricted product, of `d^×x_f` mass
`[U(K_v,0) : U(K_v,n)]⁻¹`: by `haarMeasure_integralUnits_eq_map_restrictedHaar`,
`d^×x_f` is the restricted product of the local measures `d^×x_w` with `d^×x_w(𝒪_wˣ) = 1`, so a
box with factor `S` at `v` and `𝒪_wˣ` elsewhere has mass `∏_w d^×x_w(C_w) = d^×x_v(S)`. When `v`
has absolute norm `q` and `n = m + 1`, the mass is `((q - 1) q ^ m)⁻¹`.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.unitFiltrationBox`: the subgroup of finite ideles in
  `U(K_v,n)` at `v` and in `𝒪_wˣ` at every other place `w`; `mem_unitFiltrationBox_iff` describes
  its members, `unitFiltrationBox_zero` identifies its depth-zero case with `Ôˣ`, and
  `isOpen_unitFiltrationBox` and `isCompact_unitFiltrationBox` show it is open and compact.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.haarMeasure_preimage_box_update`: a box with an arbitrary
  factor `S` at `v` and `𝒪_wˣ` elsewhere has mass `d^×x_v(S)`.
* `IsDedekindDomain.FiniteAdeleRing.haarMeasure_unitFiltrationBox`: the box has mass
  `[U(K_v,0) : U(K_v,n)]⁻¹`.
* `IsDedekindDomain.FiniteAdeleRing.haarMeasure_unitFiltrationBox_succ`: in positive depth
  `m + 1` the mass is `((N v - 1) N v ^ m)⁻¹`, `N v = Ideal.absNorm v.asIdeal`.
-/

public section
noncomputable section

open MeasureTheory Measure RestrictedProduct TauCeti
open scoped RestrictedProduct ENNReal WithZero

namespace IsDedekindDomain.FiniteAdeleRing

open HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

section Box

variable [DecidableEq (HeightOneSpectrum R)] (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)]

variable (K) in
/-- The box of finite ideles congruent to one modulo `v ^ n` at the place `v`: its factor at `v`
is the `n`-th unit group `U(K_v,n)`, and its factor at every other place `w` is `𝒪_wˣ`. All the
factors are subgroups, so the box is a subgroup of the finite ideles. -/
def unitFiltrationBox (n : ℕ) : Subgroup 𝔸ᶠ[R, K]ˣ where
  carrier := unitsContinuousMulEquiv R K ⁻¹' box (Function.update
    (fun w : HeightOneSpectrum R ↦
      ((Submonoid.ofClass (w.adicCompletionIntegers K)).units : Set (w.adicCompletion K)ˣ))
    v (unitFiltration (v.adicCompletion K) n : Set (v.adicCompletion K)ˣ))
  one_mem' := by
    rw [Set.mem_preimage, map_one, mem_box]
    intro w
    rcases eq_or_ne w v with rfl | hw
    · rw [Function.update_self]; exact one_mem _
    · rw [Function.update_of_ne hw]; exact one_mem _
  mul_mem' {x y} hx hy := by
    rw [Set.mem_preimage, mem_box] at hx hy ⊢
    intro w
    specialize hx w
    specialize hy w
    rw [map_mul, RestrictedProduct.mul_apply]
    rcases eq_or_ne w v with rfl | hw
    · rw [Function.update_self] at hx hy ⊢; exact mul_mem hx hy
    · rw [Function.update_of_ne hw] at hx hy ⊢; exact mul_mem hx hy
  inv_mem' {x} hx := by
    rw [Set.mem_preimage, mem_box] at hx ⊢
    intro w
    specialize hx w
    rw [map_inv, RestrictedProduct.inv_apply]
    rcases eq_or_ne w v with rfl | hw
    · rw [Function.update_self] at hx ⊢; exact inv_mem hx
    · rw [Function.update_of_ne hw] at hx ⊢; exact inv_mem hx

/-- `unitFiltrationBox K v n` unfolded: the preimage of the box with factor `U(K_v,n)` at `v`
and `𝒪_wˣ` elsewhere. -/
theorem unitFiltrationBox_def (n : ℕ) :
    (unitFiltrationBox K v n : Set 𝔸ᶠ[R, K]ˣ) = unitsContinuousMulEquiv R K ⁻¹' box
      (Function.update (fun w : HeightOneSpectrum R ↦
        ((Submonoid.ofClass (w.adicCompletionIntegers K)).units : Set (w.adicCompletion K)ˣ))
      v (unitFiltration (v.adicCompletion K) n : Set (v.adicCompletion K)ˣ)) :=
  (rfl)

variable {v} in
/-- A finite idele lies in `unitFiltrationBox K v n` exactly when its component at `v` lies in
`U(K_v,n)` and its component at every other place `w` lies in `𝒪_wˣ`. -/
@[simp]
theorem mem_unitFiltrationBox_iff {n : ℕ} {x : 𝔸ᶠ[R, K]ˣ} :
    x ∈ unitFiltrationBox K v n ↔
      unitsContinuousMulEquiv R K x v ∈ unitFiltration (v.adicCompletion K) n ∧
        ∀ w ≠ v, unitsContinuousMulEquiv R K x w ∈
          (Submonoid.ofClass (w.adicCompletionIntegers K)).units := by
  rw [← SetLike.mem_coe, unitFiltrationBox_def, Set.mem_preimage, mem_box,
    Function.forall_update_iff (p := fun w (C : Set (w.adicCompletion K)ˣ) ↦
      unitsContinuousMulEquiv R K x w ∈ C)]
  simp only [SetLike.mem_coe]

/-- In depth zero, `unitFiltrationBox K v 0` is the group `Ôˣ` of everywhere-integral finite
ideles. -/
@[simp]
theorem unitFiltrationBox_zero : unitFiltrationBox K v 0 = integralUnits R K := by
  rw [← SetLike.coe_set_eq, unitFiltrationBox_def,
    ← units_adicCompletionIntegers_eq_unitFiltration_zero, Function.update_eq_self,
    preimage_unitsContinuousMulEquiv_box]

/-- The boxes `unitFiltrationBox K v n` shrink as `n` grows. -/
theorem unitFiltrationBox_antitone : Antitone (unitFiltrationBox K v) := fun _ _ hmn _ hx ↦
  mem_unitFiltrationBox_iff.2
    ⟨unitFiltration_antitone hmn (mem_unitFiltrationBox_iff.1 hx).1,
      (mem_unitFiltrationBox_iff.1 hx).2⟩

/-- Every box `unitFiltrationBox K v n` lies in the group `Ôˣ` of everywhere-integral finite
ideles. -/
theorem unitFiltrationBox_le_integralUnits (n : ℕ) :
    unitFiltrationBox K v n ≤ integralUnits R K := by
  rw [← unitFiltrationBox_zero v]
  exact unitFiltrationBox_antitone v (Nat.zero_le n)

/-- The box `unitFiltrationBox K v n` is an open subgroup of the finite ideles. -/
theorem isOpen_unitFiltrationBox (n : ℕ) :
    IsOpen (unitFiltrationBox K v n : Set 𝔸ᶠ[R, K]ˣ) := by
  rw [unitFiltrationBox_def]
  refine (isOpen_box_of_eventually_eq (fun w ↦ ?_) ((Filter.eventually_cofinite_ne v).mono
    fun w hw ↦ Function.update_of_ne hw _ _)).preimage (unitsContinuousMulEquiv R K).continuous
  rcases eq_or_ne w v with rfl | hw
  · rw [Function.update_self]; exact isOpen_unitFiltration n
  · rw [Function.update_of_ne hw]; exact isOpen_units_adicCompletionIntegers R K w

/-- If the local integer rings are compact, the box `unitFiltrationBox K v n` is a compact
subgroup of the finite ideles. -/
theorem isCompact_unitFiltrationBox
    [∀ w : HeightOneSpectrum R, CompactSpace (w.adicCompletionIntegers K)] (n : ℕ) :
    IsCompact (unitFiltrationBox K v n : Set 𝔸ᶠ[R, K]ˣ) :=
  (isCompact_integralUnits R K).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_unitFiltrationBox v n))
    (unitFiltrationBox_le_integralUnits v n)

end Box

variable [Countable (HeightOneSpectrum R)] [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
  [∀ v : HeightOneSpectrum R, MeasurableSpace (v.adicCompletion K)]
  [∀ v : HeightOneSpectrum R, BorelSpace (v.adicCompletion K)]
  [DecidableEq (HeightOneSpectrum R)]

variable (R K) in
/-- **The mass of a box with one prescribed factor.** The Haar measure on the finite ideles giving
`Ôˣ` mass one gives the finite ideles in a set `S` at the place `v` and in `𝒪_wˣ` at every other
place `w` the mass `d^×x_v(S)`, for the Haar measure `d^×x_v = unitsHaar K_v` giving `𝒪_vˣ` mass
one. -/
theorem haarMeasure_preimage_box_update (v : HeightOneSpectrum R)
    (S : Set (v.adicCompletion K)ˣ) :
    haarMeasure (integralUnitsPositiveCompacts R K) (unitsContinuousMulEquiv R K ⁻¹'
      box (Function.update (fun w : HeightOneSpectrum R ↦
        ((Submonoid.ofClass (w.adicCompletionIntegers K)).units : Set (w.adicCompletion K)ˣ))
        v S)) =
      unitsHaar (v.adicCompletion K) S := by
  have hμ (w : HeightOneSpectrum R) :
      unitsHaar (w.adicCompletion K) (Submonoid.ofClass (w.adicCompletionIntegers K)).units =
        1 := by
    rw [units_adicCompletionIntegers_eq_unitFiltration_zero, unitsHaar_unitFiltration_zero]
  have he : MeasurableEmbedding (unitsContinuousMulEquiv R K).symm :=
    (unitsContinuousMulEquiv R K).symm.toHomeomorph.measurableEmbedding
  rw [haarMeasure_integralUnits_eq_map_restrictedHaar R K _ hμ, he.map_apply, ← Set.preimage_comp,
    ContinuousMulEquiv.self_comp_symm, Set.preimage_id,
    restrictedHaar_box_eq_finprod _ _ _ ((Filter.eventually_cofinite_ne v).mono fun w hw ↦
      Function.update_of_ne hw _ _), finprod_eq_single _ v fun w hw ↦ by
      rw [Function.update_of_ne hw, hμ], Function.update_self]

variable (R K) in
/-- **The mass of the finite ideles congruent to one at `v`.** The Haar measure on the finite
ideles giving `Ôˣ` mass one gives the finite ideles in `U(K_v,n)` at `v` and in `𝒪_wˣ` at every
other place `w` the mass `[U(K_v,0) : U(K_v,n)]⁻¹`. -/
theorem haarMeasure_unitFiltrationBox (v : HeightOneSpectrum R) (n : ℕ) :
    haarMeasure (integralUnitsPositiveCompacts R K) (unitFiltrationBox K v n) =
      ((unitFiltration (v.adicCompletion K) n).relIndex
        (unitFiltration (v.adicCompletion K) 0) : ℝ≥0∞)⁻¹ := by
  rw [unitFiltrationBox_def, haarMeasure_preimage_box_update, unitsHaar_unitFiltration]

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

end IsDedekindDomain.FiniteAdeleRing
