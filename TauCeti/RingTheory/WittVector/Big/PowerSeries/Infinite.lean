/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.PowerSeries
public import TauCeti.RingTheory.PowerSeries.OneUnits
public import TauCeti.RingTheory.WittVector.Big.Verschiebung

/-!
# Full big Witt vectors as formal power series

The additive group of full big Witt vectors over a commutative ring `R` is isomorphic to
the multiplicative group of series with constant coefficient one. The comparison sends
`(a_d)` to the inverse of the coefficientwise Euler product `∏ (1 - a_d X ^ d)`. Its jet
of order `N + 1` is the finite comparison on the first `N` Witt coordinates.

## References

* L. Hesselholt, *The big de Rham–Witt complex*, arXiv:1006.3125v3, Proposition 1.14 and
  Addendum 1.16, pp. 14–15.
-/

public section

open scoped Polynomial PowerSeries
open PowerSeries Finset

namespace TauCeti.BigWitt

variable {R : Type*} [CommRing R]

private noncomputable def eulerUnit (x : BigWittVector ⊤ R) : oneUnits R :=
  oneUnits.ofSeries (eulerDenominator x.coeff) (constantCoeff_eulerDenominator _)

private theorem jet_eulerUnit (N : ℕ) (x : BigWittVector ⊤ R) :
    oneUnits.toJet N (eulerUnit x) =
      (truncatedPowerSeriesEquiv R N (BigWittVector.restrict le_top x)).toMul⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  rw [oneUnits.val_toJet, eulerUnit, oneUnits.val_ofSeries, jet_eulerDenominator]
  refine (jet_prodOneSubCMulXPow _ _ _).trans ?_
  rw [Subgroup.coe_inv, truncatedPowerSeriesEquiv_apply_inv]
  exact prod_congr rfl fun d hd ↦ by
    rw [BigWittVector.coeff_restrict_of_mem _ _ (TruncationSet.mem_Ioc.mpr (mem_Ioc.mp hd))]

private theorem eulerUnit_add (x y : BigWittVector ⊤ R) :
    eulerUnit (x + y) = eulerUnit x * eulerUnit y := by
  apply oneUnits.ext_of_toJet
  intro N
  simp only [map_mul, jet_eulerUnit, map_add, toMul_add, mul_inv]

private noncomputable def powerSeriesHom : BigWittVector ⊤ R →+ Additive (oneUnits R) :=
  AddMonoidHom.mk' (fun x ↦ Additive.ofMul (eulerUnit x)⁻¹)
    fun x y ↦ by rw [eulerUnit_add, mul_inv, ofMul_mul]

private theorem toJet_powerSeriesHom (N : ℕ) (x : BigWittVector ⊤ R) :
    oneUnits.toJet N (powerSeriesHom x).toMul =
      (truncatedPowerSeriesEquiv R N (BigWittVector.restrict le_top x)).toMul := by
  simp [powerSeriesHom, jet_eulerUnit]

private theorem powerSeriesHom_injective : Function.Injective (powerSeriesHom (R := R)) := by
  intro x y h
  apply BigWittVector.ext
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [x.coeff_eq_zero_of_notMem _ (TruncationSet.zero_notMem _),
      y.coeff_eq_zero_of_notMem _ (TruncationSet.zero_notMem _)]
  have he := congrArg (fun z : Additive (oneUnits R) ↦ oneUnits.toJet n z.toMul) h
  simp only [toJet_powerSeriesHom] at he
  have hr := (truncatedPowerSeriesEquiv R n).injective (Additive.toMul.injective he)
  have hm : n ∈ TruncationSet.Ioc n := TruncationSet.mem_Ioc.mpr ⟨hn, le_rfl⟩
  simpa only [BigWittVector.coeff_restrict_of_mem _ _ hm] using
    congrArg (fun z : BigWittVector (TruncationSet.Ioc n) R ↦ z.coeff n) hr

/-- Recover the first `N` coordinates of a constant-one series using the finite comparison. -/
private noncomputable def coordinates (u : oneUnits R) (N : ℕ) :
    BigWittVector (TruncationSet.Ioc N) R :=
  (truncatedPowerSeriesEquiv R N).symm (Additive.ofMul (oneUnits.toJet N u))

private theorem jet_coordinates (u : oneUnits R) (N : ℕ) :
    jet R (N + 1) (prodOneSubCMulXPow N (coordinates u N).coeff) =
      jet R (N + 1) (↑(u.val⁻¹) : R⟦X⟧) := by
  have h := truncatedPowerSeriesEquiv_apply_inv N (coordinates u N)
  rw [coordinates, AddEquiv.apply_symm_apply, toMul_ofMul] at h
  rw [← Subgroup.coe_inv, ← map_inv, oneUnits.val_toJet, Subgroup.coe_inv,
    ← jet_prodOneSubCMulXPow] at h
  exact h.symm

private theorem coordinates_restrict (u : oneUnits R) {M N : ℕ} (h : M ≤ N) :
    BigWittVector.restrict (TruncationSet.monotone_Ioc h) (coordinates u N) = coordinates u M := by
  symm
  apply (truncatedPowerSeriesEquiv_symm_apply_eq_iff
    (u := Additive.ofMul (oneUnits.toJet M u))).2
  rw [toMul_ofMul,
    ← Subgroup.coe_inv, ← map_inv, oneUnits.val_toJet, Subgroup.coe_inv,
    ← jet_prodOneSubCMulXPow]
  apply jet_eq_jet_iff.mpr
  intro n hn
  rw [prodOneSubCMulXPow_congr M (fun d hd ↦
    BigWittVector.coeff_restrict_of_mem _ _ (TruncationSet.mem_Ioc.mpr (mem_Ioc.mp hd))),
    coeff_prodOneSubCMulXPow_cutoff (Nat.le_of_lt_succ hn),
    ← coeff_prodOneSubCMulXPow_cutoff ((Nat.le_of_lt_succ hn).trans h)]
  exact (jet_eq_jet_iff.mp (jet_coordinates u N) n (by omega)).symm

private theorem powerSeriesHom_surjective : Function.Surjective (powerSeriesHom (R := R)) := by
  intro u
  refine ⟨BigWittVector.mk' (fun n ↦ (coordinates u.toMul n).coeff n), ?_⟩
  apply Additive.toMul.injective
  apply oneUnits.ext_of_toJet
  intro N
  rw [toJet_powerSeriesHom]
  have h : BigWittVector.restrict le_top
      (BigWittVector.mk' (S := ⊤) (fun n ↦ (coordinates u.toMul n).coeff n)) =
        coordinates u.toMul N := by
    ext n
    by_cases hn : n ∈ TruncationSet.Ioc N
    · obtain ⟨hpos, hle⟩ := TruncationSet.mem_Ioc.mp hn
      rw [BigWittVector.coeff_restrict_of_mem _ _ hn,
        BigWittVector.coeff_mk'_of_mem _ (TruncationSet.mem_top.mpr hpos),
        ← coordinates_restrict u.toMul hle,
        BigWittVector.coeff_restrict_of_mem _ _ (TruncationSet.mem_Ioc.mpr ⟨hpos, le_rfl⟩)]
    · rw [BigWittVector.coeff_eq_zero_of_notMem _ _ hn,
        BigWittVector.coeff_eq_zero_of_notMem _ _ hn]
  rw [h, coordinates, AddEquiv.apply_symm_apply, toMul_ofMul]

/-- The additive group of full big Witt vectors is isomorphic to the multiplicative group
of constant-one series via the inverse Euler denominator product. -/
noncomputable def powerSeriesEquiv (R : Type*) [CommRing R] :
    BigWittVector ⊤ R ≃+ Additive (oneUnits R) :=
  AddEquiv.ofBijective powerSeriesHom ⟨powerSeriesHom_injective, powerSeriesHom_surjective⟩

/-- Taking the reciprocal of the associated series gives the coefficientwise product of
the factors `1 - C (x.coeff d) * X ^ d` for all positive `d`. -/
@[simp] theorem powerSeriesEquiv_apply_inv (x : BigWittVector ⊤ R) :
    (↑((powerSeriesEquiv R x).toMul.val⁻¹) : R⟦X⟧) = eulerDenominator x.coeff := by
  simp only [powerSeriesEquiv, AddEquiv.ofBijective_apply, powerSeriesHom,
    AddMonoidHom.mk'_apply, toMul_ofMul, Subgroup.coe_inv, inv_inv,
    eulerUnit, oneUnits.val_ofSeries]

/-- Reducing the comparison modulo `X ^ (N + 1)` gives the finite comparison on the
restriction to the first `N` Witt coordinates. -/
@[simp] theorem toJet_powerSeriesEquiv (N : ℕ) (x : BigWittVector ⊤ R) :
    oneUnits.toJet N (powerSeriesEquiv R x).toMul =
      (truncatedPowerSeriesEquiv R N (BigWittVector.restrict le_top x)).toMul :=
  toJet_powerSeriesHom N x

/-- The full power-series comparison commutes with coefficient maps. -/
@[simp] theorem map_powerSeriesEquiv {S : Type*} [CommRing S] (f : R →+* S)
    (x : BigWittVector ⊤ R) :
    oneUnits.map f (powerSeriesEquiv R x).toMul =
      (powerSeriesEquiv S (BigWittVector.map f x)).toMul := by
  apply inv_injective
  apply Subtype.ext
  apply Units.ext
  rw [← map_inv]
  simp only [oneUnits.val_map, Subgroup.coe_inv, powerSeriesEquiv_apply_inv, map_eulerDenominator]
  congr 1
  exact funext fun n ↦ (BigWittVector.coeff_map f x n).symm

/-- The series associated to a Teichmüller representative is the inverse of `1 - C r * X`. -/
theorem powerSeriesEquiv_teichmuller_inv (r : R) :
    (↑((powerSeriesEquiv R (BigWittVector.teichmuller ⊤ r)).toMul.val⁻¹) : R⟦X⟧) =
      1 - C r * X := by
  apply PowerSeries.ext
  intro n
  apply jet_eq_jet_iff.mp _ n (Nat.lt_succ_self n)
  have h := congrArg (fun u : jetOneUnits R n ↦ (u⁻¹).val.val)
    (toJet_powerSeriesEquiv n (BigWittVector.teichmuller ⊤ r))
  simp only [← map_inv, oneUnits.val_toJet, Subgroup.coe_inv, BigWittVector.restrict_teichmuller,
    truncatedPowerSeriesEquiv_teichmuller_inv] at h
  simpa only [map_sub, map_one, map_mul, jet_X, ← Polynomial.coe_C, jet_coe, AdjoinRoot.mk_C]
    using h

/-- On full big Witt vectors, Verschiebung is substitution `X ↦ X ^ p` in the
associated constant-one series. The input may be given on the shifted truncation set. -/
theorem powerSeriesEquiv_verschiebung {p : ℕ} (hp : p ≠ 0)
    (x : BigWittVector ((⊤ : TruncationSet) / p) R) :
    (↑(powerSeriesEquiv R (BigWittVector.verschiebung p x)).toMul.val : R⟦X⟧) =
      expand p hp (↑(powerSeriesEquiv R (BigWittVector.mk' x.coeff)).toMul.val : R⟦X⟧) := by
  let u := (powerSeriesEquiv R (BigWittVector.verschiebung p x)).toMul.val
  let v := (powerSeriesEquiv R (BigWittVector.mk' x.coeff)).toMul.val
  have h : (↑u⁻¹ : R⟦X⟧) = expand p hp (↑v⁻¹ : R⟦X⟧) := by
    simp only [u, v, powerSeriesEquiv_apply_inv]
    rw [expand_eulerDenominator]
    congr 1
    funext n
    rw [BigWittVector.coeff_verschiebung]
    split_ifs with hn
    · rcases Nat.eq_zero_or_pos (n / p) with hm | hpos
      · rw [hm, x.coeff_eq_zero_of_notMem _ (TruncationSet.zero_notMem _),
          BigWittVector.coeff_eq_zero_of_notMem _ _ (TruncationSet.zero_notMem _)]
      · exact (BigWittVector.coeff_mk'_of_mem _ (TruncationSet.mem_top.mpr hpos)).symm
    · rfl
  have huv : u = Units.map (expand (R := R) p hp).toMonoidHom v := by
    apply inv_injective
    apply Units.ext
    rw [← map_inv, Units.coe_map]
    exact h
  exact congrArg Units.val huv

end TauCeti.BigWitt
