/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.FractionRing
public import TauCeti.RingTheory.WittVector.PadicConstants

/-!
# The Frobenius-fixed subfield of `K(p, k)` is `ℚ_[p]`

Let `k` be a domain of characteristic `p` and let `K(p, k)` be the fraction field of the Witt
vectors `W(k)`. The `p`-adic constants `ℤ_[p] → W(k)` extend to a ring map
`ℚ_[p] → K(p, k)`, whose image is fixed by the Frobenius `φ(p, k)` when `k` is perfect. For a
perfect field `k` these are all the fixed elements: the Frobenius-fixed subfield of
`K(p, k) = W(k)[1/p]` is `ℚ_[p]`. This is the `σ`-fixed embedding `E → L` of the coefficient
field `E = ℚ_[p]` into `L = K(p, k)` for finite isocrystals.

## Main results

* `WittVector.FractionRing.padicMap`: the ring map `ℚ_[p] → K(p, k)` that extends the `p`-adic
  constants `TauCeti.WittVector.padicConstants`.
* `WittVector.FractionRing.frobenius_padicMap`: the Frobenius fixes the image of `padicMap`.
* `WittVector.FractionRing.frobenius_eq_self_iff_mem_range_padicMap`: for a perfect field `k`, an
  element of `K(p, k)` is fixed by the Frobenius if and only if it is in the image of `ℚ_[p]`.
-/

public section

open scoped Isocrystal

namespace WittVector.FractionRing

open TauCeti.WittVector

section Domain

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [IsDomain k] [CharP k p]

/-- The ring map `ℚ_[p] → K(p, k)` that extends the `p`-adic constants `ℤ_[p] → W(k)`. -/
noncomputable def padicMap : ℚ_[p] →+* K(p, k) :=
  IsFractionRing.lift (A := ℤ_[p])
    (g := (algebraMap (WittVector p k) K(p, k)).comp (padicConstants p k))
    ((IsFractionRing.injective (WittVector p k) K(p, k)).comp padicConstants_injective)

variable {p k}

/-- `padicMap` extends the `p`-adic constants `ℤ_[p] → W(k)`. -/
@[simp]
theorem padicMap_algebraMap (z : ℤ_[p]) :
    padicMap p k (z : ℚ_[p]) =
      algebraMap (WittVector p k) K(p, k) (padicConstants p k z) := by
  rw [← PadicInt.algebraMap_apply]
  exact IsFractionRing.lift_algebraMap _ z

variable [PerfectRing k p]

/-- The Frobenius of `K(p, k)` fixes the image of `ℚ_[p]`. -/
@[simp]
theorem frobenius_padicMap (q : ℚ_[p]) : φ(p, k) (padicMap p k q) = padicMap p k q := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) q
  simp only [map_div₀, PadicInt.algebraMap_apply, padicMap_algebraMap, frobenius_algebraMap,
    frobenius_padicConstants]

end Domain

section Field

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

/-- **The Frobenius-fixed subfield of `K(p, k)` is `ℚ_[p]`.** For a perfect field `k` of
characteristic `p`, an element of `K(p, k) = W(k)[1/p]` is fixed by the Frobenius if and only if
it is in the image of `ℚ_[p]`. -/
theorem frobenius_eq_self_iff_mem_range_padicMap {x : K(p, k)} :
    φ(p, k) x = x ↔ x ∈ (padicMap p k).range := by
  refine ⟨fun h => ?_, fun ⟨q, hq⟩ => hq ▸ frobenius_padicMap q⟩
  by_cases hx : x = 0
  · exact ⟨0, by rw [map_zero, hx]⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := WittVector p k) x
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hx
  obtain ⟨i, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' a ha
  obtain ⟨j, v, rfl⟩ := WittVector.exists_eq_pow_p_mul' b (nonZeroDivisors.ne_zero hb)
  have hι := IsFractionRing.injective (WittVector p k) K(p, k)
  have hp0 : (p : K(p, k)) ≠ 0 := by
    simpa using hι.ne (WittVector.p_ne_zero (p := p) (R := k))
  obtain ⟨w, rfl⟩ : ∃ w : (WittVector p k)ˣ, u = w * v := ⟨u * v⁻¹, by simp⟩
  have hx' : algebraMap (WittVector p k) K(p, k) ((p : WittVector p k) ^ i * ↑(w * v)) /
      algebraMap (WittVector p k) K(p, k) ((p : WittVector p k) ^ j * v) =
      (p : K(p, k)) ^ ((i : ℤ) - j) * algebraMap (WittVector p k) K(p, k) w := by
    rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
    simp only [Units.val_mul, map_mul, map_pow, map_natCast]
    field_simp
  rw [hx'] at h ⊢
  rw [map_mul, map_zpow₀, map_natCast, frobenius_algebraMap] at h
  obtain ⟨z, hz⟩ := TauCeti.WittVector.frobenius_eq_self_iff.mp
    (hι (mul_left_cancel₀ (zpow_ne_zero _ hp0) h))
  exact ⟨(p : ℚ_[p]) ^ ((i : ℤ) - j) * algebraMap ℤ_[p] ℚ_[p] z, by
    rw [map_mul, map_zpow₀, map_natCast, PadicInt.algebraMap_apply, padicMap_algebraMap, hz]⟩

end Field

end WittVector.FractionRing
