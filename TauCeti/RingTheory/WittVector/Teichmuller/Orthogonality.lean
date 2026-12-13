/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.RingTheory.WittVector.Teichmuller

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.WittVector.Domain
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.RingTheory.WittVector.Teichmuller.Basic

/-!
# Orthogonality of Teichmüller characters on Witt vectors

For a finite field `k` of characteristic `p` with `q = #k` elements, `kˣ` is cyclic of order
`q - 1` and `𝕎 k` is an integral domain (`WittVector.instIsDomain`), so Teichmüller characters
obey row and column orthogonality inside `𝕎 k`.

## Main results

* `WittVector.sum_teichmuller_units_zpow`, `WittVector.sum_teichmuller_units_pow`,
  `WittVector.sum_teichmuller_units_inv_pow`: row orthogonality of Teichmüller character powers in
  `𝕎 k`.
* `WittVector.sum_range_teichmuller_mul_inv_pow`: column orthogonality in `𝕎 k`.

## References

* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicHodge/Kisin/Modules.lean`
  (`New.Lift.KummerChart.JumpLattice.sum_letterTeich_inv_pow`).
-/

public section

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

local notation "𝕎" => WittVector p

/-- **Teichmüller character power sum (integer exponents).** In `𝕎 k` for a finite field `k` of
characteristic `p`, `∑ u : kˣ, [(u ^ r : kˣ)]` equals `#kˣ` if `#kˣ ∣ r`, and `0` otherwise. -/
theorem sum_teichmuller_units_zpow [Fintype kˣ] (r : ℤ) :
    ∑ u : kˣ, teichmuller p ((u ^ r : kˣ) : k) =
      if (Fintype.card kˣ : ℤ) ∣ r then (Fintype.card kˣ : 𝕎 k) else 0 := by
  classical
  let f : kˣ →* 𝕎 k :=
    { toFun := fun u ↦ teichmuller p ((u ^ r : kˣ) : k)
      map_one' := by simp
      map_mul' := fun u v ↦ by simp [mul_zpow, map_mul] }
  have hf : f = 1 ↔ (Fintype.card kˣ : ℤ) ∣ r := by
    have hiff : f = 1 ↔ ∀ u : kˣ, u ^ r = 1 := by
      rw [MonoidHom.ext_iff]
      refine forall_congr' fun u ↦ ?_
      simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply]
      rw [← map_one (teichmuller p), (teichmuller_injective p).eq_iff, ← Units.val_one,
        Units.val_inj]
    rw [hiff, ← Group.exponent_dvd_iff_forall_zpow_eq_one, IsCyclic.exponent_eq_card,
      Nat.card_eq_fintype_card]
  have hsum := sum_hom_units f
  rw [if_congr hf rfl rfl] at hsum
  simpa [f] using hsum

/-- **Teichmüller character power sum (natural exponents).** For a finite field `k` of
characteristic `p` and `r : ℕ`, `∑ u : kˣ, [u] ^ r` equals `#kˣ` if `#kˣ ∣ r`, and `0` otherwise. -/
theorem sum_teichmuller_units_pow [Fintype kˣ] (r : ℕ) :
    ∑ u : kˣ, teichmuller p (u : k) ^ r =
      if Fintype.card kˣ ∣ r then (Fintype.card kˣ : 𝕎 k) else 0 := by
  simpa [← map_pow, Int.ofNat_dvd] using sum_teichmuller_units_zpow (p := p) (k := k) (r : ℤ)

/-- **Inverse Teichmüller character power sum.** For a finite field `k` of characteristic `p` and
`r : ℕ`, `∑ u : kˣ, [u⁻¹] ^ r` equals `#kˣ` if `#kˣ ∣ r`, and `0` otherwise. -/
theorem sum_teichmuller_units_inv_pow [Fintype kˣ] (r : ℕ) :
    ∑ u : kˣ, teichmuller p ((u⁻¹ : kˣ) : k) ^ r =
      if Fintype.card kˣ ∣ r then (Fintype.card kˣ : 𝕎 k) else 0 := by
  simpa [← map_pow, inv_pow, Int.ofNat_dvd] using
    sum_teichmuller_units_zpow (p := p) (k := k) (-(r : ℤ))

/-- **Dual orthogonality of Teichmüller characters.** For `a, b ∈ kˣ` over a finite field `k` of
characteristic `p`, `∑ n ∈ Finset.range #kˣ, [a] ^ n * [b⁻¹] ^ n` is `#kˣ` if `a = b`, else `0`. -/
theorem sum_range_teichmuller_mul_inv_pow [Fintype kˣ] [DecidableEq k] (a b : kˣ) :
    ∑ n ∈ Finset.range (Fintype.card kˣ),
        teichmuller p (a : k) ^ n * teichmuller p ((b⁻¹ : kˣ) : k) ^ n =
      if a = b then (Fintype.card kˣ : 𝕎 k) else 0 := by
  simp_rw [← mul_pow, ← map_mul, ← Units.val_mul]
  by_cases hab : a = b
  · simp [hab]
  · rw [ite_eq_right hab]
    have hne : teichmuller p ((a * b⁻¹ : kˣ) : k) ≠ 1 := fun h ↦
      hab <| mul_inv_eq_one.mp <| Units.ext <|
        teichmuller_injective p (h.trans (map_one (teichmuller p)).symm)
    refine (TauCeti.geom_sum_eq_zero_iff_pow_eq_one hne _).mpr ?_
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]

end WittVector
