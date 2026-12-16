/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.RingTheory.WittVector.FractionRing
public import TauCeti.RingTheory.WittVector.PadicConstants
import Mathlib.Algebra.CharP.Algebra

/-!
# The Frobenius-fixed subfield of `K(p, k)` is `ℚ_[p]`

Let `k` be a domain of prime characteristic `p`.
Let `K(p, k)` be the fraction field of the Witt vectors `W(k)`.
The integral constants `ℤ_[p] → W(k)` extend to a ring map `ℚ_[p] → K(p, k)`.
When `k` is perfect, the image of this map is the fixed subfield of the Frobenius `φ(p, k)`.
This gives the fixed coefficient embedding for finite isocrystals over `K(p, k)`.

## Main results

* `WittVector.FractionRing.padicMap`: the extension of the integral `p`-adic constants.
* `WittVector.FractionRing.frobenius_padicMap`: Frobenius fixes the image of `padicMap`.
* `WittVector.FractionRing.frobenius_eq_self_iff_mem_range_padicMap`: over a perfect domain,
  the image of `padicMap` consists exactly of the Frobenius-fixed elements.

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

/-- `padicMap` sends a `p`-adic integer to the corresponding Witt vector constant. -/
@[simp]
theorem padicMap_coe (z : ℤ_[p]) :
    padicMap p k (z : ℚ_[p]) =
      algebraMap (WittVector p k) K(p, k) (padicConstants p k z) := by
  rw [← PadicInt.algebraMap_apply]
  simp only [padicMap, IsFractionRing.map, IsLocalization.map_eq]

variable [PerfectRing k p]

/-- The Frobenius of `K(p, k)` fixes the image of `ℚ_[p]`. -/
@[simp]
theorem frobenius_padicMap (q : ℚ_[p]) : φ(p, k) (padicMap p k q) = padicMap p k q := by
  have h : φ(p, k).comp (padicMap p k) = padicMap p k := by
    apply IsFractionRing.ringHom_ext (A := ℤ_[p])
    intro z
    simp only [RingHom.comp_apply, PadicInt.algebraMap_apply, padicMap_coe,
      frobenius_algebraMap, frobenius_padicConstants]
  simpa only [RingHom.comp_apply] using congrArg (fun f : ℚ_[p] →+* K(p, k) => f q) h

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
    rw [map_mul, map_zpow₀, map_natCast, PadicInt.algebraMap_apply, padicMap_coe, hz]⟩

end Field

section DomainFixed

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [IsDomain k] [CharP k p]
  [PerfectRing k p]

/-- Over a perfect domain of characteristic `p`, an element of `K(p, k)` is fixed by Frobenius
if and only if it is in the image of `ℚ_[p]`. -/
theorem frobenius_eq_self_iff_mem_range_padicMap {x : K(p, k)} :
    φ(p, k) x = x ↔ x ∈ (padicMap p k).range := by
  refine ⟨fun h => ?_, fun ⟨q, hq⟩ => hq ▸ frobenius_padicMap q⟩
  let L := FractionRing k
  have : CharP L p := IsFractionRing.charP_of_isFractionRing k p
  have : PerfectRing L p := PerfectRing.ofSurjective L p (by
    intro y
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := k) y
    obtain ⟨a', ha⟩ := surjective_frobenius k p a
    obtain ⟨b', hb⟩ := surjective_frobenius k p b
    refine ⟨algebraMap k L a' / algebraMap k L b', ?_⟩
    rw [_root_.frobenius_def] at ha hb
    simp only [_root_.frobenius_def, div_pow, ← map_pow, ha, hb])
  let i : k →+* L := algebraMap k L
  let f : K(p, k) →+* K(p, L) :=
    IsFractionRing.map (j := WittVector.map i)
      (WittVector.map_injective (p := p) i (IsFractionRing.injective k L))
  have hf (a : WittVector p k) :
      f (algebraMap (WittVector p k) K(p, k) a) =
        algebraMap (WittVector p L) K(p, L) (WittVector.map i a) := by
    simp only [f, IsFractionRing.map, IsLocalization.map_eq]
  have hF (y : K(p, k)) : f (φ(p, k) y) = φ(p, L) (f y) := by
    have hc : f.comp φ(p, k) = φ(p, L).comp f := by
      apply IsFractionRing.ringHom_ext (A := WittVector p k)
      intro a
      simp only [RingHom.comp_apply, frobenius_algebraMap, hf, WittVector.map_frobenius]
    simpa only [RingHom.comp_apply] using
      congrArg (fun g : K(p, k) →+* K(p, L) => g y) hc
  have hfixed : φ(p, L) (f x) = f x := by rw [← hF, h]
  obtain ⟨q, hq⟩ := exists_padicMap_eq_of_frobenius_eq_self_field hfixed
  have hC : f.comp (padicMap p k) = padicMap p L := by
    apply IsFractionRing.ringHom_ext (A := ℤ_[p])
    intro z
    simp only [RingHom.comp_apply, PadicInt.algebraMap_apply, padicMap_coe, hf,
      map_padicConstants]
  have hq' : f (padicMap p k q) = padicMap p L q := by
    simpa only [RingHom.comp_apply] using
      congrArg (fun g : ℚ_[p] →+* K(p, L) => g q) hC
  exact ⟨q, f.injective (hq'.trans hq)⟩

end DomainFixed

end WittVector.FractionRing
