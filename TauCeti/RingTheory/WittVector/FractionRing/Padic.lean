/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.RingTheory.WittVector.FractionRing
public import TauCeti.RingTheory.WittVector.PadicConstants
import TauCeti.RingTheory.Perfect.Localization

/-!
# The Frobenius-fixed subfield of `K(p, k)` is `ℚ_[p]`

Let `k` be a domain of characteristic `p` and let `K(p, k)` be the fraction field of the Witt
vectors `W(k)`. The `p`-adic constants `ℤ_[p] → W(k)` extend to `ℚ_[p] → K(p, k)`.
When `k` is perfect, its image is the fixed subfield of the Frobenius `φ(p, k)`. This gives the
fixed coefficient embedding for finite isocrystals over `K(p, k)`.

## Main results

* `WittVector.FractionRing.padicMap`: the extension of the integral `p`-adic constants.
* `WittVector.FractionRing.frobenius_padicMap`: Frobenius fixes the image of `padicMap`.
* `WittVector.FractionRing.frobenius_eq_self_iff_mem_range_padicMap`: over a perfect domain,
  the Frobenius-fixed elements are precisely the elements in the image of `padicMap`.

## References

* `IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible` gives the field-case
  factorization.
* `TauCeti.WittVector.frobenius_eq_self_iff` identifies the integral fixed elements.
-/

public section

open scoped Isocrystal
namespace WittVector.FractionRing

open TauCeti.WittVector

section Domain

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [IsDomain k] [CharP k p]

/-- The ring map `ℚ_[p] → K(p, k)` that extends the `p`-adic constants `ℤ_[p] → W(k)`. -/
noncomputable def padicMap : ℚ_[p] →+* K(p, k) :=
  IsFractionRing.map (j := padicConstants p k) padicConstants_injective

variable {p k}

/-- `padicMap` extends the `p`-adic constants `ℤ_[p] → W(k)`. -/
@[simp]
theorem padicMap_algebraMap (z : ℤ_[p]) :
    padicMap p k (z : ℚ_[p]) =
      algebraMap (WittVector p k) K(p, k) (padicConstants p k z) := by
  rw [← PadicInt.algebraMap_apply]
  simp only [padicMap, IsFractionRing.map, IsLocalization.map_eq]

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

/-- Over a perfect field, the uniformizer factorization reduces a fixed fraction to a
Frobenius-fixed integral unit. -/
private theorem exists_padicMap_eq_of_frobenius_eq_self_field {x : K(p, k)}
    (h : φ(p, k) x = x) : ∃ q : ℚ_[p], padicMap p k q = x := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [map_zero, hx]⟩
  obtain ⟨n, u, hu⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
      (WittVector.irreducible p (k := k)) hx
  have hx' : x = (p : K(p, k)) ^ n * algebraMap (WittVector p k) K(p, k) u := by
    simpa only [Units.smul_def, Algebra.smul_def, map_natCast, mul_comm] using hu
  rw [hx'] at h ⊢
  rw [map_mul, map_zpow₀, map_natCast, frobenius_algebraMap] at h
  have hinj := IsFractionRing.injective (WittVector p k) K(p, k)
  obtain ⟨z, hz⟩ := TauCeti.WittVector.frobenius_eq_self_iff.mp
    (hinj (mul_left_cancel₀ (zpow_ne_zero n (WittVector.FractionRing.p_ne_zero p k)) h))
  exact ⟨(p : ℚ_[p]) ^ n * algebraMap ℤ_[p] ℚ_[p] z, by
    rw [map_mul, map_zpow₀, map_natCast, PadicInt.algebraMap_apply, padicMap_algebraMap, hz]⟩

end Field

section DomainFixed

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [IsDomain k] [CharP k p]
  [PerfectRing k p]

/-- Over a perfect domain of characteristic `p`, an element of `K(p, k)` is fixed by Frobenius
if and only if it is in the image of `ℚ_[p]`. -/
theorem frobenius_eq_self_iff_mem_range_padicMap {x : K(p, k)} :
    φ(p, k) x = x ↔ x ∈ (padicMap p k).range := by
  refine ⟨fun h => ?_, fun ⟨q, hq⟩ => hq ▸ frobenius_padicMap q⟩
  let L := _root_.FractionRing k
  letI : CharP L p := IsFractionRing.charP_of_isFractionRing k p
  letI : PerfectRing L p := IsLocalization.perfectRing p (nonZeroDivisors k) L
  let i : k →+* L := algebraMap k L
  have hi : Function.Injective i := IsFractionRing.injective k L
  let f : K(p, k) →+* K(p, L) :=
    IsFractionRing.map (j := WittVector.map i) (WittVector.map_injective i hi)
  have hf (a : WittVector p k) :
      f (algebraMap (WittVector p k) K(p, k) a) =
        algebraMap (WittVector p L) K(p, L) (WittVector.map i a) := by
    simp only [f, IsFractionRing.map, IsLocalization.map_eq]
  have hF (y : K(p, k)) : f (φ(p, k) y) = φ(p, L) (f y) := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := WittVector p k) y
    simp only [map_div₀, frobenius_algebraMap, hf, WittVector.map_frobenius]
  have hx : φ(p, L) (f x) = f x := by rw [← hF, h]
  obtain ⟨q, hq⟩ := exists_padicMap_eq_of_frobenius_eq_self_field hx
  refine ⟨q, f.injective ?_⟩
  have hC (r : ℚ_[p]) : f (padicMap p k r) = padicMap p L r := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) r
    simp only [map_div₀, PadicInt.algebraMap_apply, padicMap_algebraMap, hf, map_padicConstants]
  rw [hC, hq]

end DomainFixed

end WittVector.FractionRing
