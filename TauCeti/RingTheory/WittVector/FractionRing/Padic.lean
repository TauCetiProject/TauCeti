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

Let `k` be a domain of prime characteristic `p`.
Let `K(p, k)` be the fraction field of the Witt vectors `W(k)`.
The integral constants `ℤ_[p] → W(k)` extend to a ring map `ℚ_[p] → K(p, k)`.
When `k` is perfect, the image of this map is the fixed subfield of the Frobenius `φ(p, k)`.
This gives the fixed coefficient embedding for finite isocrystals over `K(p, k)`.

## Main results

* `TauCeti.WittVector.FractionRing.padicMap` extends the integral `p`-adic constants.
* `TauCeti.WittVector.FractionRing.frobenius_padicMap` shows that Frobenius fixes the
  image of `padicMap`.
* `TauCeti.WittVector.FractionRing.frobenius_eq_self_iff_mem_range_padicMap`
  characterizes the Frobenius-fixed elements over a perfect domain.
-/

public section

open scoped Isocrystal

namespace TauCeti.WittVector.FractionRing

open _root_.WittVector.FractionRing (frobenius_algebraMap p_ne_zero)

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

/-- The Frobenius of `K(p, k)` fixes the image of `ℚ_[p]`. -/
@[simp]
theorem frobenius_padicMap [PerfectRing k p] (q : ℚ_[p]) :
    φ(p, k) (padicMap p k q) = padicMap p k q := by
  have h : φ(p, k).comp (padicMap p k) = padicMap p k := by
    apply IsFractionRing.ringHom_ext (A := ℤ_[p])
    intro z
    simp only [RingHom.comp_apply, PadicInt.algebraMap_apply, padicMap_coe,
      frobenius_algebraMap, frobenius_padicConstants]
  exact DFunLike.congr_fun h q

variable {L : Type*} [CommRing L] [IsDomain L] [CharP L p]

/-- An injective map of domains induces a map of their Witt vector fraction fields. -/
noncomputable def map (i : k →+* L) (hi : Function.Injective i) : K(p, k) →+* K(p, L) :=
  IsFractionRing.map (j := _root_.WittVector.map i)
    (_root_.WittVector.map_injective (p := p) i hi)

omit [IsDomain k] [CharP k p] in
/-- The map of fraction fields agrees with the Witt vector map on integral inputs. -/
@[simp]
theorem map_algebraMap (i : k →+* L) (hi : Function.Injective i) (a : WittVector p k) :
    map (p := p) i hi (algebraMap (WittVector p k) K(p, k) a) =
      algebraMap (WittVector p L) K(p, L) (_root_.WittVector.map i a) := by
  simp only [map, IsFractionRing.map, IsLocalization.map_eq]

/-- The map of fraction fields commutes with Frobenius over perfect domains. -/
theorem map_frobenius [PerfectRing k p] [PerfectRing L p]
    (i : k →+* L) (hi : Function.Injective i) (x : K(p, k)) :
    map (p := p) i hi (φ(p, k) x) = φ(p, L) (map (p := p) i hi x) := by
  have h : (map (p := p) i hi).comp φ(p, k) = φ(p, L).comp (map (p := p) i hi) := by
    apply IsFractionRing.ringHom_ext (A := WittVector p k)
    intro a
    simp only [RingHom.comp_apply, frobenius_algebraMap, map_algebraMap,
      _root_.WittVector.map_frobenius]
  exact DFunLike.congr_fun h x

/-- The map of fraction fields preserves the `p`-adic constant embedding. -/
@[simp]
theorem map_comp_padicMap (i : k →+* L) (hi : Function.Injective i) :
    (map (p := p) i hi).comp (padicMap p k) = padicMap p L := by
  apply IsFractionRing.ringHom_ext (A := ℤ_[p])
  intro z
  simp only [RingHom.comp_apply, PadicInt.algebraMap_apply, padicMap_coe, map_algebraMap,
    map_padicConstants]

end Domain

section Field

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

/-- Over a perfect field, every Frobenius-fixed element of `K(p, k)` lies in the image of
`padicMap`. -/
private theorem exists_padicMap_eq_of_frobenius_eq_self_field {x : K(p, k)}
    (h : φ(p, k) x = x) : ∃ q : ℚ_[p], padicMap p k q = x := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [map_zero, hx]⟩
  obtain ⟨n, u, hu⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
      (_root_.WittVector.irreducible p (k := k)) hx
  have hx' : x = (p : K(p, k)) ^ n * algebraMap (WittVector p k) K(p, k) u := by
    simpa only [Units.smul_def, Algebra.smul_def, map_natCast, mul_comm] using hu
  rw [hx'] at h ⊢
  rw [map_mul, map_zpow₀, map_natCast, frobenius_algebraMap] at h
  have hinj := IsFractionRing.injective (WittVector p k) K(p, k)
  obtain ⟨z, hz⟩ := TauCeti.WittVector.frobenius_eq_self_iff.mp
    (hinj (mul_left_cancel₀ (zpow_ne_zero n (p_ne_zero p k)) h))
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
  have : PerfectRing L p := IsLocalization.perfectRing p (nonZeroDivisors k) L
  let i : k →+* L := algebraMap k L
  have hi : Function.Injective i := IsFractionRing.injective k L
  let f := map (p := p) i hi
  have hfixed : φ(p, L) (f x) = f x := (map_frobenius i hi x).symm.trans (congrArg f h)
  obtain ⟨q, hq⟩ := exists_padicMap_eq_of_frobenius_eq_self_field hfixed
  exact ⟨q, f.injective ((DFunLike.congr_fun (map_comp_padicMap i hi) q).trans hq)⟩

end DomainFixed

end TauCeti.WittVector.FractionRing
