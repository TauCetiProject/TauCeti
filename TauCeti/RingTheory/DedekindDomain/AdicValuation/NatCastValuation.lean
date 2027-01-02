/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.NatCastValuation
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.RamificationInertia.Basic

/-!
# Natural-number valuations in adic completions

Let `v` be a height-one prime of a Dedekind domain `R`, with finite residue field and fraction
field `K`. For a natural number whose image in the completion `K_v` is nonzero, its normalized
additive valuation there is the exponent of `v` in the principal ideal that the number generates
in `R`.

This identifies the local-field normalization, in which a uniformizer has valuation one, with
the global ideal-theoretic normalization by prime multiplicity. It is the bridge needed when a
local ramification bound contains the valuation of a natural number and is transported back to a
global prime.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.natCastValuation_completion_eq_multiplicity_span`:
  for `v` with finite residue field, if the image of `n` in `K_v` is nonzero, its normalized
  valuation there is the multiplicity of `v` in `(n)`.
* `IsDedekindDomain.HeightOneSpectrum.natCastValuation_completion_eq_ramificationIdx`: if `v` lies
  over `p`, the normalized valuation of `p` in `K_v` is the ramification index of `v` over `ℤ`.
-/

public section
noncomputable section

open scoped WithZero algebraMap

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- If a height-one prime has finite residue field and a natural number has nonzero image in its
adic completion, the normalized valuation there is its multiplicity in the corresponding global
principal ideal. -/
@[simp] theorem natCastValuation_completion_eq_multiplicity_span
    (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] (n : ℕ)
    (hn : (n : v.adicCompletion K) ≠ 0) :
    TauCeti.natCastValuation (v.adicCompletion K) n hn =
      multiplicity v.asIdeal (Ideal.span {(n : R)}) := by
  have hnR : (n : R) ≠ 0 := by
    intro h
    apply hn
    rw [← map_natCast (algebraMap R (v.adicCompletion K)) n, h, map_zero]
  have hCompletion :
      WithZero.exp (TauCeti.natCastValuation (v.adicCompletion K) n hn : ℤ) =
        (Valued.v (n : v.adicCompletion K))⁻¹ := by
    exact (TauCeti.normalizedValuationWithZero_natCast (v.adicCompletion K) n hn).symm.trans
      (v.normalizedValuationWithZero_adicCompletion (K := K) (n : v.adicCompletion K))
  have hAlgebraMap :
      Valued.v (n : v.adicCompletion K) = v.intValuation (n : R) := by
    calc
      Valued.v (n : v.adicCompletion K) =
          Valued.v (algebraMap R (v.adicCompletion K) (n : R)) := by simp only [map_natCast]
      _ = v.valuation K (n : R) := v.valuedAdicCompletion_eq_valuation (K := K) (n : R)
      _ = v.intValuation (n : R) := v.valuation_of_algebraMap (K := K) (n : R)
  have hMultiplicity :
      v.intValuation (n : R) =
        WithZero.exp (-(multiplicity v.asIdeal (Ideal.span {(n : R)}) : ℤ)) :=
    v.intValuation_eq_exp_neg_multiplicity hnR
  have hExp :
      WithZero.exp (TauCeti.natCastValuation (v.adicCompletion K) n hn : ℤ) =
        WithZero.exp (multiplicity v.asIdeal (Ideal.span {(n : R)}) : ℤ) := by
    calc
      _ = (Valued.v (n : v.adicCompletion K))⁻¹ := hCompletion
      _ = (v.intValuation (n : R))⁻¹ := congrArg Inv.inv hAlgebraMap
      _ = (WithZero.exp
          (-(multiplicity v.asIdeal (Ideal.span {(n : R)}) : ℤ)))⁻¹ :=
        congrArg Inv.inv hMultiplicity
      _ = WithZero.exp (multiplicity v.asIdeal (Ideal.span {(n : R)}) : ℤ) := by
        simp only [← WithZero.exp_neg, neg_neg]
  exact_mod_cast WithZero.exp_injective hExp

/-- For a height-one prime `v` with finite residue field over a natural number `p` that is not zero
in `K_v`, the normalized valuation of `p` in `K_v` is the ramification index of `v` over `ℤ`. -/
theorem natCastValuation_completion_eq_ramificationIdx (v : HeightOneSpectrum R)
    [Finite (R ⧸ v.asIdeal)] (p : ℕ) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hp : (p : v.adicCompletion K) ≠ 0) :
    TauCeti.natCastValuation (v.adicCompletion K) p hp = v.asIdeal.ramificationIdx ℤ := by
  classical
  have hpR : (p : R) ≠ 0 := fun h ↦ hp (by
    rw [← map_natCast (algebraMap R (v.adicCompletion K)), h, map_zero])
  rw [v.natCastValuation_completion_eq_multiplicity_span,
    Ideal.ramificationIdx_eq_count_normalizedFactors_span_natCast v.asIdeal hpR,
    Ideal.count_normalizedFactors_eq_multiplicity]

end IsDedekindDomain.HeightOneSpectrum

end

end
