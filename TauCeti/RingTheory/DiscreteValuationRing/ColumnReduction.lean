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
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Localization.IntegerMultiple

/-!
# Column reduction for matrices over a discrete valuation ring

Given a discrete valuation ring `R` with uniformizer `π` and fraction field `K`, every matrix `U`
over `K` factors as `W * diag(π ^ k i)` with `W` over `R` and `k : ι → ℤ`. If an elementary column
matrix `1.updateCol i a` (with `a i = 1` and `a` supported on columns of weight `k i`) satisfies
`W *ᵥ a = π • v`, right-multiplying `W * diag(π ^ k)` by `1.updateCol i a` replaces column `i` of
`W` by `v`, raises `k i` by `1`, and divides `W.det` strictly by `π`. Well-foundedness of strict
divisibility in `R` then descends any invertible `U` to a factorization `U * Y = W * diag(π ^ k)`
with `W` invertible over `R` and `Y` in a prescribed submonoid `H ≤ SL_ι(R)`, whenever every
singular residual reduction `W.map (IsLocalRing.residue R)` admits a kernel witness in `H`.

## Main results

* `TauCeti.mul_diagonal_zpow_mul_updateCol`: elementary column step on `W * diag(π ^ k)`.
* `TauCeti.det_ne_zero_of_mul_eq_mul_diagonal_zpow`: the integral factor `W` in
  `U * Y = W * diag(π ^ k)` has nonzero determinant when `U` is invertible and `Y ∈ SL_ι(R)`.
* `TauCeti.exists_dvdNotUnit_det_mul_diagonal_zpow`: one-step descent in `H ≤ SL_ι(R)` strictly
  lowering `W.det` under divisibility.
* `TauCeti.IsDiscreteValuationRing.exists_eq_mul_diagonal_zpow`: denominator clearing over a DVR
  into `W * diag(π ^ k)`.
* `TauCeti.IsDiscreteValuationRing.exists_isUnit_mul_diagonal_zpow`: well-founded DVR column
  reduction to an invertible integral factor `W` with `Y ∈ H`.

## Provenance

Adapted from `New.Period.exists_eq_hodgeMatrix`, `New.Period.hodgeMatrix_mul_map_updateCol`,
`New.Period.exists_dvdNotUnit_det_of_mem_ker_thetaBdR`, and the minimal-determinant descent of
`New.Period.exists_isHodgeFrame` in `src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` from
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `B_dR⁺` and `SL_ι(ℚ̄_p)` to an arbitrary discrete valuation ring and `H ≤ SL_ι(R)`.
-/

public section

open Matrix

namespace TauCeti

section ColumnStep

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Column step on a diagonal-power factorization: if `a` is supported where `k x = k i` and
`W *ᵥ a = π • v`, right-multiplying `W * diag(π ^ k)` by `1.updateCol i a` replaces column `i` of
`W` by `v` and raises `k i` by `1`. -/
theorem mul_diagonal_zpow_mul_updateCol {K : Type*} [Field K] [Algebra R K]
    {π : R} (hπ : algebraMap R K π ≠ 0) {W : Matrix ι ι R} {k : ι → ℤ} {i : ι}
    {a v : ι → R} (h_supp : ∀ x, k x = k i ∨ a x = 0) (hv : W *ᵥ a = π • v) :
    (W.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k j)) *
        ((1 : Matrix ι ι R).updateCol i a).map (algebraMap R K) =
      (W.updateCol i v).map (algebraMap R K) *
        Matrix.diagonal (fun j ↦ algebraMap R K π ^ Function.update k i (k i + 1) j) := by
  ext m l
  by_cases hl : l = i
  · calc ((W.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k j)) *
            ((1 : Matrix ι ι R).updateCol i a).map (algebraMap R K)) m l
        = ∑ x, algebraMap R K (W m x) * algebraMap R K π ^ k x * algebraMap R K (a x) := by
          simp [hl, Matrix.mul_apply, Matrix.diagonal]
      _ = ∑ x, algebraMap R K π ^ k i * algebraMap R K (W m x * a x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rcases h_supp x with hx | hx
          · rw [hx, map_mul, mul_comm (algebraMap R K (W m x)), mul_assoc]
          · simp [hx]
      _ = algebraMap R K π ^ k i * algebraMap R K (π * v m) := by
          have hm : ∑ x, W m x * a x = π * v m := congrFun hv m
          rw [← Finset.mul_sum, ← map_sum, hm]
      _ = ((W.updateCol i v).map (algebraMap R K) *
            Matrix.diagonal (fun j ↦ algebraMap R K π ^ Function.update k i (k i + 1) j)) m l := by
          simp [hl, Matrix.mul_apply, Matrix.diagonal, zpow_add_one₀ hπ]; ring
  · simp [hl, Matrix.mul_apply, Matrix.diagonal, Matrix.one_apply]

/-- If an invertible matrix `U` over `K` satisfies `U * Y = W * diag(π ^ k)` with `Y ∈ SL_ι(R)`,
then the integral factor `W` has nonzero determinant. -/
theorem det_ne_zero_of_mul_eq_mul_diagonal_zpow {K : Type*} [Field K] [Algebra R K]
    {π : R} {U : Matrix ι ι K} (hU : IsUnit U)
    {Y : Matrix.SpecialLinearGroup ι R} {W : Matrix ι ι R} {k : ι → ℤ}
    (hUY : U * (Y : Matrix ι ι R).map (algebraMap R K) =
      W.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k j)) :
    W.det ≠ 0 := by
  intro h0
  have hdet := congrArg Matrix.det hUY
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
  have hYdet : algebraMap R K (Y : Matrix ι ι R).det = 1 := by rw [Y.prop, map_one]
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hYdet
  have hWdet : algebraMap R K W.det = 0 := by rw [h0, map_zero]
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hWdet
  rw [hYdet, mul_one, hWdet, zero_mul] at hdet
  exact (hU.map Matrix.detMonoidHom).ne_zero hdet

/-- Single column-reduction step in `H ≤ SL_ι(R)`: given `U * Y = W * diag(π ^ k)` with `Y ∈ H`,
`W.det ≠ 0`, and `a : ι → R` supported where `k x = k i`, mapping into `π • R^ι` under `W`, and
with `1.updateCol i a ∈ H`, produces a factorization with `DvdNotUnit W'.det W.det`. -/
theorem exists_dvdNotUnit_det_mul_diagonal_zpow {K : Type*} [Field K] [Algebra R K]
    {π : R} (hπ : ¬IsUnit π) (hπK : algebraMap R K π ≠ 0)
    {H : Submonoid (Matrix.SpecialLinearGroup ι R)} {U : Matrix ι ι K}
    {Y : Matrix.SpecialLinearGroup ι R} (hY : Y ∈ H) {W : Matrix ι ι R} {k : ι → ℤ}
    (hUY : U * (Y : Matrix ι ι R).map (algebraMap R K) =
      W.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k j))
    (hW : W.det ≠ 0) {i : ι} {a : ι → R}
    (h_supp : ∀ x, k x = k i ∨ a x = 0) (h_dvd : ∀ m, π ∣ (W *ᵥ a) m)
    (hE : ∃ E ∈ H, (E : Matrix ι ι R) = (1 : Matrix ι ι R).updateCol i a) :
    ∃ (W' : Matrix ι ι R) (Y' : Matrix.SpecialLinearGroup ι R) (k' : ι → ℤ), Y' ∈ H ∧
      U * (Y' : Matrix ι ι R).map (algebraMap R K) =
        W'.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k' j) ∧
      DvdNotUnit W'.det W.det := by
  choose v hv using h_dvd
  obtain ⟨E, hE_mem, hE_eq⟩ := hE
  have ha : a i = 1 := by
    have h1 := Matrix.cramer_apply (1 : Matrix ι ι R) a i
    rw [Matrix.cramer_one, ← hE_eq, E.prop] at h1
    exact h1
  have h_det : W.det = π * (W.updateCol i v).det := by
    simpa [ha] using W.det_mul_apply_eq_mul_det_updateCol_of_mulVec_eq_smul (i := i) (funext hv)
  refine ⟨W.updateCol i v, Y * E, Function.update k i (k i + 1), H.mul_mem hY hE_mem, ?_,
    ⟨right_ne_zero_of_mul (h_det.symm.trans_ne hW), π, hπ, h_det.trans (mul_comm _ _)⟩⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul, ← Matrix.mul_assoc, hUY, hE_eq]
  exact mul_diagonal_zpow_mul_updateCol hπK h_supp (funext hv)

end ColumnStep

namespace IsDiscreteValuationRing

variable {ι R K : Type*} [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsDomain R] [_root_.IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- Over a discrete valuation ring `R` with uniformizer `π` and fraction field `K`, every matrix
over `K` factors as `W * diag(π ^ k)` for `W : Matrix ι ι R` and `k : ι → ℤ`. -/
theorem exists_eq_mul_diagonal_zpow {π : R} (hπ : Irreducible π) (U : Matrix ι ι K) :
    ∃ (W : Matrix ι ι R) (k : ι → ℤ),
      U = W.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k j) := by
  obtain ⟨b, N, hN⟩ := TauCeti.IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors R) U
  obtain ⟨d, u, hu⟩ :=
    _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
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
    obtain ⟨W₀, k₀, hU₀⟩ := exists_eq_mul_diagonal_zpow hπ U
    exact ⟨W₀, 1, k₀, H.one_mem, by simp [hU₀]⟩
  obtain ⟨W, ⟨Y, k, hY, hUY⟩, h_min⟩ :=
    (InvImage.wf Matrix.det wellFounded_dvdNotUnit).has_min S hS
  refine ⟨Y, W, k, hY, ?_, hUY⟩
  by_contra hW_nu
  have hW_det : W.det ≠ 0 := det_ne_zero_of_mul_eq_mul_diagonal_zpow hU hUY
  have hπK : algebraMap R K π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hπ.ne_zero
  obtain ⟨i, a, h_supp, h_ker, hE⟩ := h_elim W Y k hY hUY hW_nu
  have h_dvd : ∀ m, π ∣ (W *ᵥ a) m := fun m ↦ (hπ.residue_eq_zero_iff_dvd _).mp (by
    simpa [RingHom.map_mulVec] using congrFun h_ker m)
  obtain ⟨W', Y', k', hY', hUY', h_lt⟩ :=
    exists_dvdNotUnit_det_mul_diagonal_zpow hπ.not_isUnit hπK hY hUY hW_det h_supp h_dvd hE
  exact h_min W' ⟨Y', k', hY', hUY'⟩ h_lt

end IsDiscreteValuationRing

end TauCeti
