/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.HahnSeries.Map

/-!
# Laurent series with coefficients in a subfield

For a subfield `K` of a field `L`, the Laurent series over `L` all of whose coefficients lie in
`K` form a subfield of `L⸨X⸩`: it is the image of `K⸨X⸩` under the coefficientwise inclusion.
This is how one says that a `q`-expansion has, for instance, cyclotomic or rational coefficients,
and shows that this property is preserved by the field operations.

## Main declarations

* `TauCeti.LaurentSeries.coeffSubfield K`: the Laurent series over `L` with coefficients in `K`.
* `TauCeti.LaurentSeries.mem_coeffSubfield`: membership is a condition on every coefficient.
* `TauCeti.LaurentSeries.coe_mem_coeffSubfield`, `TauCeti.LaurentSeries.single_mem_coeffSubfield`,
  `TauCeti.LaurentSeries.C_mem_coeffSubfield`: power series, monomials and constants with
  coefficients in `K`.
-/

public noncomputable section

namespace TauCeti.LaurentSeries

variable {L : Type*} [Field L]

/-- The Laurent series over `L` whose coefficients all lie in the subfield `K`, as the image of
`K⸨X⸩` under the coefficientwise inclusion (`TauCeti.LaurentSeries.mem_coeffSubfield`). -/
def coeffSubfield (K : Subfield L) : Subfield (LaurentSeries L) :=
  (HahnSeries.mapRingHom K.subtype : LaurentSeries K →+* LaurentSeries L).fieldRange

variable {K : Subfield L}

/-- A Laurent series lies in `coeffSubfield K` exactly when all its coefficients lie in `K`. -/
@[simp]
theorem mem_coeffSubfield {F : LaurentSeries L} : F ∈ coeffSubfield K ↔ ∀ n, F.coeff n ∈ K := by
  rw [coeffSubfield, RingHom.mem_fieldRange, ← RingHom.mem_rangeS, HahnSeries.mem_map_rangeS]
  simp

/-- A power series lies in `coeffSubfield K`, as a Laurent series, exactly when all its
coefficients lie in `K`. It takes priority over `TauCeti.LaurentSeries.mem_coeffSubfield`, so
`simp` states the condition on the coefficients of the power series. -/
@[simp high]
theorem coe_mem_coeffSubfield {p : PowerSeries L} :
    (p : LaurentSeries L) ∈ coeffSubfield K ↔ ∀ n, p.coeff n ∈ K := by
  rw [mem_coeffSubfield]
  refine ⟨fun h n ↦ by simpa using h n, fun h n ↦ ?_⟩
  rw [PowerSeries.coeff_coe]
  split_ifs
  · exact K.zero_mem
  · exact h _

/-- A monomial Laurent series lies in `coeffSubfield K` exactly when its coefficient lies in `K`.
It takes priority over `TauCeti.LaurentSeries.mem_coeffSubfield`, and since `simp` writes the
constant `HahnSeries.C c` as `HahnSeries.single 0 c`, it also decides constants. -/
@[simp high]
theorem single_mem_coeffSubfield {n : ℤ} {c : L} :
    HahnSeries.single n c ∈ coeffSubfield K ↔ c ∈ K := by
  rw [mem_coeffSubfield]
  refine ⟨fun h ↦ by simpa using h n, fun hc m ↦ ?_⟩
  rw [HahnSeries.coeff_single]
  split_ifs
  · exact hc
  · exact K.zero_mem

/-- A constant Laurent series lies in `coeffSubfield K` exactly when its value lies in `K`. -/
theorem C_mem_coeffSubfield {c : L} : HahnSeries.C c ∈ coeffSubfield K ↔ c ∈ K := by
  rw [HahnSeries.C_apply, single_mem_coeffSubfield]

end TauCeti.LaurentSeries
