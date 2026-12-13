/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Padic
public import TauCeti.RingTheory.FormalGroup.Height.Basic
public import TauCeti.RingTheory.FormalGroup.LubinTate.FormalModule
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.FormalGroup.Module.Height.RestrictScalars

/-!
# The ordinary height of a Lubin–Tate formal group

`IsLubinTateSeries.map_residue_formalGroup_height_eq_finrank` computes the ordinary height
of the special fibre over a DVR finite over `ℤ_[p]`: it is the rank of the DVR over `ℤ_[p]`,
by `IsLubinTateSeries.formalModule_height_eq_one` and
`FormalModule.formalGroup_height_eq_finrank_mul_height`.
`IsLubinTateSeries.map_residue_formalGroup_height_eq_finrank_integralClosure` identifies this
rank with the extension degree over `ℚ_[p]` using `IsIntegralClosure.rank`.
-/

public section

open IsLocalRing

namespace TauCeti.IsLubinTateSeries

variable {p : ℕ} [Fact p.Prime]

/-- The special fibre of a Lubin–Tate formal group over a DVR finite over `ℤ_[p]` has
`FormalGroup.height` at `p` equal to the rank over `ℤ_[p]`. Here `π` is a uniformizer and the
Lubin–Tate parameter is the residue-field cardinality. -/
theorem map_residue_formalGroup_height_eq_finrank {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    {π : O} {f : PowerSeries O} (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
    (hπ : Irreducible π) :
    ((hf.formalGroup hπ).map (residue O)).height p = Module.finrank ℤ_[p] O := by
  rw [(hf.formalModule hπ).formalGroup_height_eq_finrank_mul_height,
    hf.formalModule_height_eq_one hπ, mul_one]

/-- The special fibre of a Lubin–Tate formal group over the integers of a finite extension
`K/ℚ_[p]` has `FormalGroup.height` at `p` equal to the extension degree. -/
theorem map_residue_formalGroup_height_eq_finrank_integralClosure {K : Type*} [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Algebra ℤ_[p] K]
    [IsScalarTower ℤ_[p] ℚ_[p] K]
    {π : integralClosure ℤ_[p] K} {f : PowerSeries (integralClosure ℤ_[p] K)}
    (hf : IsLubinTateSeries π (Nat.card (ResidueField (integralClosure ℤ_[p] K))) f)
    (hπ : Irreducible π) :
    ((hf.formalGroup hπ).map (residue (integralClosure ℤ_[p] K))).height p =
      Module.finrank ℚ_[p] K := by
  have : Module.Finite ℤ_[p] (integralClosure ℤ_[p] K) :=
    IsIntegralClosure.finite ℤ_[p] ℚ_[p] K _
  have : Module.IsTorsionFree ℤ_[p] K := .trans_faithfulSMul ℤ_[p] ℚ_[p] K
  rw [hf.map_residue_formalGroup_height_eq_finrank hπ, IsIntegralClosure.rank ℤ_[p] ℚ_[p] K _]

end TauCeti.IsLubinTateSeries
