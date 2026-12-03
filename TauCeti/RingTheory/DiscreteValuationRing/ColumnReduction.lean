/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.LinearAlgebra.Matrix.Diagonal.ZPowFactorization
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Localization.IntegerMultiple

/-!
# Column reduction for matrices over a discrete valuation ring

Given a discrete valuation ring `R` with uniformizer `π` and fraction field `K`, every matrix `U`
over `K` factors as `W * diag(π ^ k i)` with `W` over `R` and `k : ι → ℤ`. Well-foundedness of
strict divisibility in `R`, combined with the elementary column-reduction step of
`TauCeti.LinearAlgebra.Matrix.Diagonal.ZPowFactorization`, then descends any invertible `U` to a
factorization `U * Y = W * diag(π ^ k)` with `W` invertible over `R` and `Y` in a prescribed
submonoid `H ≤ SL_ι(R)`, whenever every singular residual reduction `W.map (IsLocalRing.residue R)`
admits a kernel witness in `H`.

## Main results

* `Irreducible.exists_eq_mul_diagonal_zpow`: denominator clearing over a DVR into
  `W * diag(π ^ k)`.
* `Irreducible.exists_isUnit_mul_diagonal_zpow`: well-founded DVR column reduction to an
  invertible integral factor `W` with `Y ∈ H`.

## Provenance

Adapted from `New.Period.exists_eq_hodgeMatrix` and the minimal-determinant descent of
`New.Period.exists_isHodgeFrame` in `src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` from
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `B_dR⁺` and `SL_ι(ℚ̄_p)` to an arbitrary discrete valuation ring and `H ≤ SL_ι(R)`.
-/

public section

open Matrix

namespace Irreducible

variable {ι R K : Type*} [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- Over a discrete valuation ring `R` with uniformizer `π` and fraction field `K`, every matrix
over `K` factors as `W * diag(π ^ k)` for `W : Matrix ι ι R` and `k : ι → ℤ`. -/
theorem exists_eq_mul_diagonal_zpow {π : R} (hπ : Irreducible π) (U : Matrix ι ι K) :
    ∃ (W : Matrix ι ι R) (k : ι → ℤ),
      U = W.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k j) := by
  obtain ⟨b, N, hN⟩ := TauCeti.IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors R) U
  obtain ⟨d, u, hu⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (nonZeroDivisors.ne_zero b.property) hπ
  refine ⟨((u⁻¹ : Rˣ) : R) • N, fun _ ↦ -(d : ℤ), ?_⟩
  have hπK : algebraMap R K π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hπ.ne_zero
  have huinv : algebraMap R K (u⁻¹ : Rˣ) * algebraMap R K (u : R) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  ext i j
  have hij : algebraMap R K (N i j) = algebraMap R K (b : R) * U i j := by
    have h := congrFun₂ hN i j
    rw [Matrix.map_apply, Matrix.smul_apply, Algebra.smul_def] at h
    exact h
  simp only [Matrix.mul_diagonal, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    zpow_neg, zpow_natCast]
  rw [map_mul, hij, hu, map_mul, map_pow]
  calc U i j = (algebraMap R K (u⁻¹ : Rˣ) * algebraMap R K (u : R)) * U i j *
        (algebraMap R K π ^ d * (algebraMap R K π ^ d)⁻¹) := by
          rw [huinv, one_mul, mul_inv_cancel₀ (pow_ne_zero d hπK), mul_one]
    _ = algebraMap R K (u⁻¹ : Rˣ) * (algebraMap R K (u : R) * algebraMap R K π ^ d * U i j) *
          (algebraMap R K π ^ d)⁻¹ := by ring

/-- Well-founded DVR column reduction: if `U` is invertible over `K` and every non-invertible
integral factor `W` in `U * Y = W * diag(π ^ k)` (`Y ∈ H`) admits a residual kernel vector `a`
supported where `k x = k i` with `1.updateCol i a` in `H`, then `U` admits such a factorization
with `W` invertible over `R`. -/
theorem exists_isUnit_mul_diagonal_zpow {π : R} (hπ : Irreducible π)
    (H : Submonoid (Matrix.SpecialLinearGroup ι R)) {U : Matrix ι ι K} (hU : IsUnit U)
    (h_elim : ∀ (W : Matrix ι ι R) (Y : Matrix.SpecialLinearGroup ι R) (k : ι → ℤ), Y ∈ H →
      U * (Y : Matrix ι ι R).map (algebraMap R K) =
        W.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k j) →
      ¬IsUnit W →
      ∃ (i : ι) (a : ι → R), (∀ x, k x = k i ∨ a x = 0) ∧
        W.map (IsLocalRing.residue R) *ᵥ (IsLocalRing.residue R ∘ a) = 0 ∧
        ∃ E ∈ H, (E : Matrix ι ι R) = (1 : Matrix ι ι R).updateCol i a) :
    ∃ (Y : Matrix.SpecialLinearGroup ι R) (W : Matrix ι ι R) (k : ι → ℤ), Y ∈ H ∧ IsUnit W ∧
      U * (Y : Matrix ι ι R).map (algebraMap R K) =
        W.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k j) := by
  let S : Set (Matrix ι ι R) :=
    {W | ∃ (Y : Matrix.SpecialLinearGroup ι R) (k : ι → ℤ), Y ∈ H ∧
      U * (Y : Matrix ι ι R).map (algebraMap R K) =
        W.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k j)}
  have hS : S.Nonempty := by
    obtain ⟨W₀, k₀, hU₀⟩ := hπ.exists_eq_mul_diagonal_zpow U
    exact ⟨W₀, 1, k₀, H.one_mem, by simp [hU₀]⟩
  obtain ⟨W, ⟨Y, k, hY, hUY⟩, h_min⟩ :=
    (InvImage.wf Matrix.det wellFounded_dvdNotUnit).has_min S hS
  refine ⟨Y, W, k, hY, ?_, hUY⟩
  by_contra hW_nu
  have hW_det : W.det ≠ 0 := hU.det_ne_zero_of_mul_eq_mul_diagonal_zpow hUY
  have hπK : algebraMap R K π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hπ.ne_zero
  obtain ⟨i, a, h_supp, h_ker, hE⟩ := h_elim W Y k hY hUY hW_nu
  have h_dvd : ∀ m, π ∣ (W *ᵥ a) m := fun m ↦ (hπ.residue_eq_zero_iff_dvd _).mp (by
    simpa [RingHom.map_mulVec] using congrFun h_ker m)
  obtain ⟨W', Y', k', hY', hUY', h_lt⟩ :=
    TauCeti.exists_dvdNotUnit_det_mul_diagonal_zpow hπ.not_isUnit hπK hY hUY hW_det h_supp h_dvd hE
  exact h_min W' ⟨Y', k', hY', hUY'⟩ h_lt

end Irreducible
