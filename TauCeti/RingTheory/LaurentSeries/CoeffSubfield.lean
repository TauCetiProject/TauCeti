/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.HahnSeries.Map
public import TauCeti.RingTheory.LaurentSeries.Ramified
public import TauCeti.RingTheory.LaurentSeries.Rescale
import Mathlib.FieldTheory.PrimeField

/-!
# Laurent series with coefficients in a subfield or a subring

For a subfield `K` of a field `L`, the Laurent series over `L` all of whose coefficients lie in
`K` form a subfield of `L⸨X⸩`: it is the image of `K⸨X⸩` under the coefficientwise inclusion.
This is how one says that a `q`-expansion has, for instance, cyclotomic or rational coefficients,
and shows that this property is preserved by the field operations. In the same way the Laurent
series over a ring `R` with coefficients in a subring `S` form a subring of `R⸨X⸩`;
this expresses, for instance, that a `q`-expansion has algebraic integer coefficients.

## Main declarations

* `TauCeti.LaurentSeries.coeffSubring S`: the Laurent series over a ring `R` with coefficients in
  the subring `S`.
* `TauCeti.LaurentSeries.mem_coeffSubring`: membership is a condition on every coefficient.
* `TauCeti.LaurentSeries.coe_mem_coeffSubring`, `TauCeti.LaurentSeries.single_mem_coeffSubring`,
  `TauCeti.LaurentSeries.C_mem_coeffSubring`: power series, monomials and constants with
  coefficients in `S`.
* `TauCeti.LaurentSeries.expand_mem_coeffSubring_iff`: the substitution `X ↦ X ^ d` neither
  creates nor removes coefficients outside `S`.
* `TauCeti.LaurentSeries.rescale_mem_coeffSubring_iff`: neither does the rescaling `X ↦ u X` by a
  unit `u` with `u` and `u⁻¹` in `S`.
* `TauCeti.LaurentSeries.coeffSubfield K`: the Laurent series over a field `L` with coefficients
  in the subfield `K`; as a subring it is `coeffSubring K.toSubring`
  (`TauCeti.LaurentSeries.coeffSubfield_toSubring`), so the lemmas above specialize to it.
* `TauCeti.LaurentSeries.mem_coeffSubfield_bot_iff`: over a field of characteristic zero, having
  coefficients in the smallest subfield means having coefficients in the image of `ℚ`.
* `RingHom.inv_coe_map_units`: for `f : A →+* L`, inverses of units of `A⟦X⟧` stay in the image of
  `A⟦X⟧` in `L⸨X⸩`.
* `TauCeti.LaurentSeries.exists_powerSeries_map_eq`: a Laurent series with coefficients in the image
  of `A` that agrees with the image of `a : A` at `X = 0` is the image of a power series over `A`
  with constant coefficient `a`.
-/

public noncomputable section

namespace TauCeti.LaurentSeries

/-! ### Laurent series with coefficients in a subring -/

section Subring

variable {R : Type*} [Ring R] {S : Subring R}

variable (S) in
/-- The Laurent series over `R` whose coefficients all lie in the subring `S`, as the image of
`S⸨X⸩` under the coefficientwise inclusion (`TauCeti.LaurentSeries.mem_coeffSubring`). -/
def coeffSubring : Subring (LaurentSeries R) :=
  (HahnSeries.mapRingHom S.subtype : LaurentSeries S →+* LaurentSeries R).range

/-- A Laurent series lies in `coeffSubring S` exactly when all its coefficients lie in `S`. -/
@[simp]
theorem mem_coeffSubring {F : LaurentSeries R} : F ∈ coeffSubring S ↔ ∀ n, F.coeff n ∈ S := by
  rw [coeffSubring, RingHom.mem_range, ← RingHom.mem_rangeS, HahnSeries.mem_map_rangeS]
  simp

/-- A power series lies in `coeffSubring S`, as a Laurent series, exactly when all its
coefficients lie in `S`. It takes priority over `TauCeti.LaurentSeries.mem_coeffSubring`, so
`simp` states the condition on the coefficients of the power series. -/
@[simp high]
theorem coe_mem_coeffSubring {p : PowerSeries R} :
    (p : LaurentSeries R) ∈ coeffSubring S ↔ ∀ n, p.coeff n ∈ S := by
  rw [mem_coeffSubring]
  refine ⟨fun h n ↦ by simpa using h n, fun h n ↦ ?_⟩
  rw [PowerSeries.coeff_coe]
  split_ifs
  · exact S.zero_mem
  · exact h _

/-- A monomial Laurent series lies in `coeffSubring S` exactly when its coefficient lies in `S`.
It takes priority over `TauCeti.LaurentSeries.mem_coeffSubring`, and since `simp` writes the
constant `HahnSeries.C c` as `HahnSeries.single 0 c`, it also decides constants. -/
@[simp high]
theorem single_mem_coeffSubring {n : ℤ} {c : R} :
    HahnSeries.single n c ∈ coeffSubring S ↔ c ∈ S := by
  rw [mem_coeffSubring]
  refine ⟨fun h ↦ by simpa using h n, fun hc m ↦ ?_⟩
  rw [HahnSeries.coeff_single]
  split_ifs
  · exact hc
  · exact S.zero_mem

/-- A constant Laurent series lies in `coeffSubring S` exactly when its value lies in `S`. -/
theorem C_mem_coeffSubring {c : R} : HahnSeries.C c ∈ coeffSubring S ↔ c ∈ S := by
  rw [HahnSeries.C_apply, single_mem_coeffSubring]

end Subring

/-- The substitution `X ↦ X ^ d` keeps a Laurent series in `coeffSubring S`, and a Laurent series
whose substitution lies in `coeffSubring S` already lies there: the coefficients of
`LaurentSeries.expand R d F` are those of `F` and zeros. It takes priority over
`TauCeti.LaurentSeries.mem_coeffSubring`, so `simp` reduces the condition to `F`. -/
@[simp high]
theorem expand_mem_coeffSubring_iff {R : Type*} [CommRing R] {S : Subring R} (d : ℕ+)
    {F : LaurentSeries R} : LaurentSeries.expand R d F ∈ coeffSubring S ↔ F ∈ coeffSubring S := by
  simp only [mem_coeffSubring]
  refine ⟨fun h k ↦ by simpa using h ((d : ℤ) * k), fun h k ↦ ?_⟩
  by_cases hk : (d : ℤ) ∣ k
  · obtain ⟨m, rfl⟩ := hk
    rw [LaurentSeries.coeff_expand_mul]
    exact h m
  · rw [LaurentSeries.coeff_expand_of_not_dvd _ _ hk]
    exact S.zero_mem

/-- Rescaling `X ↦ u X` by a unit `u` such that `u` and `u⁻¹` lie in `S` keeps a Laurent series in
`coeffSubring S`, and a Laurent series whose rescaling lies in `coeffSubring S` already lies there:
the coefficient of `Xⁿ` is multiplied by `u ^ n`, an element of `S` with inverse in `S`. -/
theorem rescale_mem_coeffSubring_iff {R : Type*} [CommRing R] {S : Subring R} {u : Rˣ}
    (hu : (u : R) ∈ S) (hu' : (↑u⁻¹ : R) ∈ S) {F : LaurentSeries R} :
    rescale u F ∈ coeffSubring S ↔ F ∈ coeffSubring S := by
  have hpow (n : ℤ) : ((u ^ n : Rˣ) : R) ∈ S := by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rw [zpow_natCast, Units.val_pow_eq_pow_val]
      exact pow_mem hu m
    · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      exact pow_mem hu' m
  simp only [mem_coeffSubring, coeff_rescale]
  refine ⟨fun h n ↦ ?_, fun h n ↦ mul_mem (hpow n) (h n)⟩
  rw [← one_mul (F.coeff n), ← Units.val_one, ← zpow_zero u, ← neg_add_cancel n, zpow_add,
    Units.val_mul, mul_assoc]
  exact mul_mem (hpow (-n)) (h n)

/-! ### Laurent series with coefficients in a subfield -/

variable {L : Type*} [Field L]

/-- The Laurent series over `L` whose coefficients all lie in the subfield `K`, as the image of
`K⸨X⸩` under the coefficientwise inclusion (`TauCeti.LaurentSeries.mem_coeffSubfield`). As a
subring it is `TauCeti.LaurentSeries.coeffSubring K.toSubring`
(`TauCeti.LaurentSeries.coeffSubfield_toSubring`). -/
def coeffSubfield (K : Subfield L) : Subfield (LaurentSeries L) :=
  (HahnSeries.mapRingHom K.subtype : LaurentSeries K →+* LaurentSeries L).fieldRange

variable {K : Subfield L}

/-- The Laurent series with coefficients in a subfield `K` are, as a subring, the Laurent series
with coefficients in the subring `K.toSubring`. -/
theorem coeffSubfield_toSubring : (coeffSubfield K).toSubring = coeffSubring K.toSubring := by
  ext F
  rw [Subfield.mem_toSubring, coeffSubfield, RingHom.mem_fieldRange, ← RingHom.mem_rangeS,
    HahnSeries.mem_map_rangeS, mem_coeffSubring]
  simp

/-- A Laurent series lies in `coeffSubfield K` exactly when it lies in
`coeffSubring K.toSubring`. -/
theorem mem_coeffSubfield_iff_mem_coeffSubring {F : LaurentSeries L} :
    F ∈ coeffSubfield K ↔ F ∈ coeffSubring K.toSubring := by
  rw [← coeffSubfield_toSubring, Subfield.mem_toSubring]

/-- Over a field of characteristic zero, the Laurent series with coefficients in the smallest
subfield are those with rational coefficients. -/
theorem mem_coeffSubfield_bot_iff [CharZero L] {F : LaurentSeries L} :
    F ∈ coeffSubfield (⊥ : Subfield L) ↔ F ∈ coeffSubring (algebraMap ℚ L).range := by
  simp only [mem_coeffSubfield_iff_mem_coeffSubring, mem_coeffSubring, Subfield.mem_toSubring,
    Subfield.bot_eq_of_charZero, RingHom.mem_fieldRange, RingHom.mem_range]

/-- A Laurent series lies in `coeffSubfield K` exactly when all its coefficients lie in `K`. -/
@[simp]
theorem mem_coeffSubfield {F : LaurentSeries L} : F ∈ coeffSubfield K ↔ ∀ n, F.coeff n ∈ K := by
  simp only [mem_coeffSubfield_iff_mem_coeffSubring, mem_coeffSubring, Subfield.mem_toSubring]

/-- A power series lies in `coeffSubfield K`, as a Laurent series, exactly when all its
coefficients lie in `K`. It takes priority over `TauCeti.LaurentSeries.mem_coeffSubfield`, so
`simp` states the condition on the coefficients of the power series. -/
@[simp high]
theorem coe_mem_coeffSubfield {p : PowerSeries L} :
    (p : LaurentSeries L) ∈ coeffSubfield K ↔ ∀ n, p.coeff n ∈ K := by
  simp only [mem_coeffSubfield_iff_mem_coeffSubring, coe_mem_coeffSubring, Subfield.mem_toSubring]

/-- A monomial Laurent series lies in `coeffSubfield K` exactly when its coefficient lies in `K`.
It takes priority over `TauCeti.LaurentSeries.mem_coeffSubfield`, and since `simp` writes the
constant `HahnSeries.C c` as `HahnSeries.single 0 c`, it also decides constants. -/
@[simp high]
theorem single_mem_coeffSubfield {n : ℤ} {c : L} :
    HahnSeries.single n c ∈ coeffSubfield K ↔ c ∈ K := by
  rw [mem_coeffSubfield_iff_mem_coeffSubring, single_mem_coeffSubring, Subfield.mem_toSubring]

/-- A constant Laurent series lies in `coeffSubfield K` exactly when its value lies in `K`. -/
theorem C_mem_coeffSubfield {c : L} : HahnSeries.C c ∈ coeffSubfield K ↔ c ∈ K := by
  rw [mem_coeffSubfield_iff_mem_coeffSubring, C_mem_coeffSubring, Subfield.mem_toSubring]

/-! ### Coefficients in the image of a ring -/

/-- The inverse in `L⸨X⸩` of the image of a unit of `A⟦X⟧` is the image of its inverse. -/
theorem _root_.RingHom.inv_coe_map_units {A : Type*} [Semiring A] (f : A →+* L)
    (u : (PowerSeries A)ˣ) :
    (((u : PowerSeries A).map f : PowerSeries L) : LaurentSeries L)⁻¹ =
      (((↑u⁻¹ : PowerSeries A).map f : PowerSeries L) : LaurentSeries L) :=
  (map_units_inv ((HahnSeries.ofPowerSeries ℤ L).comp (PowerSeries.map f)) u).symm

/-- Let `F` be a Laurent series over a field with coefficients in the image of a ring `A`. If `F`
agrees with the image of `a` at `X = 0`, then `F` is the image of a power series over `A` with
constant coefficient `a`. -/
theorem exists_powerSeries_map_eq {A : Type*} [Ring A] {f : A →+* L} {F : LaurentSeries L}
    (hF : F ∈ coeffSubring f.range) {a : A} (h : Valued.v (F - HahnSeries.C (f a)) < 1) :
    ∃ P : PowerSeries A, PowerSeries.constantCoeff P = a ∧ (P.map f : LaurentSeries L) = F := by
  obtain ⟨g, hg⟩ := mem_range_ofPowerSeries_iff.2 (_root_.LaurentSeries.valuation_le_one_iff.1 h.le)
  have hg0 : PowerSeries.constantCoeff g = 0 := valuation_coe_lt_one_iff.1 (hg ▸ h)
  obtain rfl : ((PowerSeries.C (f a) + g : PowerSeries L) : LaurentSeries L) = F := by
    rw [PowerSeries.coe_add, PowerSeries.coe_C]
    exact add_eq_of_eq_sub' hg
  choose c hc using coe_mem_coeffSubring.1 hF
  refine ⟨.mk fun n => if n = 0 then a else c n, by simp, congrArg _ (PowerSeries.ext fun n => ?_)⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hg0]
  · simp [hn, hc]

end TauCeti.LaurentSeries
