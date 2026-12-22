/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit.FiniteSupport

/-!
# Non-finite generation of fraction field units

`IsDedekindDomain.not_fg_units_of_infinite_heightOneSpectrum` contrasts the units of a fraction
field with the units of a ring of `S`-integers for finite `S`. It uses
`Subgroup.FG.exists_finset_le_unit` and the nontriviality of the height-one valuations.
-/

public section

namespace IsDedekindDomain

/-- The unit group of the fraction field of a Dedekind domain with infinitely many height-one
primes is not finitely generated. In particular, this applies to number fields by taking the
Dedekind domain to be the ring of integers. -/
theorem not_fg_units_of_infinite_heightOneSpectrum (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Infinite (HeightOneSpectrum R)] :
    ¬ Group.FG Kˣ := by
  classical
  intro hfg
  obtain ⟨S, hS⟩ := (Group.fg_def.mp hfg).exists_finset_le_unit R
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset S
  obtain ⟨x, hx₀, hx₁⟩ := Valuation.IsNontrivial.exists_val_nontrivial (v := v.valuation K)
  have hx : x ≠ 0 := (v.valuation K).ne_zero_iff.mp hx₀
  let u := Units.mk0 x hx
  have hu : u ∈ (S : Set (HeightOneSpectrum R)).unit K := hS (Subgroup.mem_top u)
  exact hx₁ ((Set.mem_unit_iff _ _).mp hu v hv)

end IsDedekindDomain
