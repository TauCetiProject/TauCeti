/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.LubinTateEquation.Basic
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.SubringCoeff

/-!
# Scaling a parameter in a Lubin–Tate equation

Suppose `T(π z) = F(T(z))`, where `T = z + ⋯` and the integral series `F` starts with
`π X + b X^q`, followed by terms of degree at least `2q - 1`. Over a local coefficient ring,
if `b` is a unit and `π` is a nonunit acting regularly on the ambient ring, scaling by `c`
with `b c^(q - 1) = -π` yields an integral series `Y` with zero constant term such that
`T(c z) = c Y` and `Y - Y^q ≡ z` modulo `π`. When `q > 1` is a power of a prime divisible by
`π`, `PowerSeries.C_dvd_sub_sumXPowPow_of_C_dvd_sub_pow_sub_X` in `LubinTateEquation.Basic`
then identifies `Y` modulo `π` with `sumXPowPow`, the series `∑ⱼ z^(q^j)`. The specialization
in `TauCeti.NumberTheory.Padics.Complex.LubinTateParameter` uses this identification.

This is the scaling in `New.CMLattice.exists_scaled_formalParam` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FormalGroup/FormalParameter.lean),
proved here for series over a local coefficient ring embedded in a commutative ring.
-/

public section

namespace PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The factor left after scaling `π X + b X^(k+1) + O(X^(2k+1))` by a root of
`b c^k = -π` and removing `π c` has linear coefficient `1` and reduces to `X - X^(k+1)`
modulo `π`. -/
theorem exists_rescale_eq_C_mul_and_C_dvd_sub_sub_X_pow {π c : R} {b : Rˣ} {k : ℕ}
    (hk : k ≠ 0) (hc : (b : R) * c ^ k = -π) (H : R⟦X⟧) :
    ∃ G : R⟦X⟧, coeff 1 G = 1 ∧ C π ∣ G - (X - X ^ (k + 1)) ∧
      rescale c (C π * X + C (b : R) * X ^ (k + 1) + X ^ (2 * k + 1) * H) =
        C (π * c) * G := by
  let E : R⟦X⟧ := C ((↑b⁻¹ : R) ^ 2) * (X ^ (2 * k + 1) * rescale c H)
  refine ⟨X - X ^ (k + 1) + C π * E, ?_, ⟨E, by simp⟩, ?_⟩
  · simp only [E, map_add, map_sub, coeff_one_X, coeff_X_pow, coeff_C_mul,
      coeff_X_pow_mul', ite_eq_right (by omega : ¬2 * k + 1 ≤ 1), mul_zero,
      ite_eq_right (by omega : 1 ≠ k + 1), sub_zero, add_zero]
  have hck : c ^ k = -(↑b⁻¹ : R) * π := by
    calc
      c ^ k = (↑b⁻¹ : R) * ((b : R) * c ^ k) := by simp [← mul_assoc]
      _ = _ := by rw [hc]; ring
  have h₁ : (b : R) * c ^ (k + 1) = -(π * c) := by
    rw [pow_succ, ← mul_assoc, hc, neg_mul]
  have h₂ : c ^ (2 * k + 1) = (π * c) * (π * (↑b⁻¹ : R) ^ 2) := by
    rw [pow_succ, pow_mul', hck]
    ring
  have h₁C : C (b : R) * C c ^ (k + 1) = -(C π * C c) := by
    simpa only [map_mul, map_pow, map_neg] using congrArg C h₁
  have h₂C : C c ^ (2 * k + 1) = (C π * C c) * (C π * C (↑b⁻¹ : R) ^ 2) := by
    simpa only [map_mul, map_pow] using congrArg C h₂
  simp only [E, map_add, map_mul, map_pow, rescale_C, rescale_X, mul_pow]
  linear_combination X ^ (k + 1) * h₁C + X ^ (2 * k + 1) * rescale c H * h₂C

/-- Let `T = X + ⋯` satisfy `T(π X) = F(T)` with `F = π X + b X^(k+1) + O(X^(2k+1))`
over a local coefficient ring `R`. If `π` is a nonunit and acts regularly on the ambient ring,
and `b c^k = -π` with `b` a unit, the normalized rescaling `T(c X)/c` comes from a series `Y`
over `R` satisfying
`Y - Y^(k+1) ≡ X` modulo `π`. -/
theorem exists_map_eq_and_C_dvd_sub_pow_sub_X_of_rescale_eq [IsLocalRing R]
    [FaithfulSMul R S] {π c : R} (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (hπS : IsLeftRegular (algebraMap R S π))
    {b : Rˣ} {k : ℕ} (hc : (b : R) * c ^ k = -π)
    {T : S⟦X⟧} (hT₀ : constantCoeff T = 0) (hT₁ : coeff 1 T = 1) (H : R⟦X⟧)
    (hT : rescale (algebraMap R S π) T =
      (C π * X + C (b : R) * X ^ (k + 1) + X ^ (2 * k + 1) * H).subst T) :
    ∃ Y : R⟦X⟧, rescale (algebraMap R S c) T = C (algebraMap R S c) * Y.map (algebraMap R S) ∧
      constantCoeff Y = 0 ∧ coeff 1 Y = 1 ∧ C π ∣ Y - Y ^ (k + 1) - X := by
  let φ := algebraMap R S
  have hφ := FaithfulSMul.algebraMap_injective R S
  have hk : k ≠ 0 := by
    rintro rfl
    have hbπ : (b : R) = -π := by simpa using hc
    exact IsLocalRing.notMem_maximalIdeal.mpr ((IsUnit.neg_iff π).mp (hbπ ▸ b.isUnit)) hπ
  have hcS : IsLeftRegular (φ c) := by
    apply (IsLeftRegular.pow_iff (Nat.pos_of_ne_zero hk)).mp
    apply IsLeftRegular.of_mul (a := φ b)
    have he : φ b * φ c ^ k = -φ π := by simpa only [map_mul, map_pow, map_neg] using congrArg φ hc
    rw [he]
    exact fun x y h ↦ hπS (by simpa only [neg_mul, neg_inj] using h)
  obtain ⟨V, hV₀, hV₁, hV⟩ := exists_rescale_eq_C_mul (c := φ c) hT₀ (by simp [hT₁])
  have hVs : HasSubst V := .of_constantCoeff_zero' hV₀
  rw [hT₁, one_mul, ← smul_eq_C_mul, algebraMap_smul S] at hV
  let F : R⟦X⟧ := C π * X + C (b : R) * X ^ (k + 1) + X ^ (2 * k + 1) * H
  obtain ⟨G, hG₁, hGπ, hF⟩ := exists_rescale_eq_C_mul_and_C_dvd_sub_sub_X_pow hk hc H
  -- Conjugate the equation by the scaling `c` and cancel `c` on both sides.
  have hv : rescale (φ π) V = φ π • G.subst V := by
    have h : c • rescale (φ π) V = c • (π • G.subst V) := calc
      _ = rescale (φ π) (rescale (φ c) T) := by rw [hV, rescale_smul]
      _ = rescale (φ c) (rescale (φ π) T) := by simp only [rescale_rescale, mul_comm]
      _ = rescale (φ c) (F.subst T) := congrArg (rescale (φ c)) hT
      _ = (rescale c F).subst V := rescale_subst_eq_subst_rescale F hVs hV
      _ = _ := by rw [hF, ← smul_eq_C_mul, subst_smul hVs, mul_comm π c, mul_smul]
    have hcV : φ c • rescale (φ π) V = φ c • (φ π • G.subst V) := by
      simpa only [φ, algebraMap_smul S] using h
    ext n
    exact hcS (by simpa only [coeff_smul, smul_eq_mul] using congrArg (coeff n) hcV)
  obtain ⟨Y, hY⟩ := mem_map_range (p := V) φ |>.mpr
    (coeff_mem_range_of_rescale_eq_smul_subst hπ hπS hG₁ hV₀
      (by rw [hV₁]; exact ⟨1, map_one φ⟩) hv)
  have hY₀ : constantCoeff Y = 0 := hφ (by rw [← constantCoeff_map, hY, hV₀, map_zero])
  have hY₁ : coeff 1 Y = 1 := hφ (by rw [← coeff_map, hY, hV₁, map_one])
  have hYeq : rescale π Y = π • G.subst Y := by
    apply map_injective φ hφ
    have hm : map φ (G.subst Y) = (map φ G).subst (map φ Y) :=
      map_subst (.of_constantCoeff_zero' hY₀) G
    rw [← rescale_map, smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul, hm, hY]
    have he : map φ G = G.subst (X : S⟦X⟧) := map_algebraMap_eq_subst_X G
    rw [he, subst_comp_subst_apply HasSubst.X' hVs, subst_X hVs]
    exact hv
  refine ⟨Y, by rw [hV, hY, ← smul_eq_C_mul, algebraMap_smul S], hY₀, hY₁, ?_⟩
  refine C_dvd_sub_pow_sub_X_of_rescale_eq_smul_subst (fun x y h ↦ hφ ?_) hGπ hY₀ hY₁ hYeq
  exact hπS (by simpa only [map_mul] using congrArg φ h)

end PowerSeries
