/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import TauCeti.RingTheory.Nagata

import Mathlib.Algebra.Algebra.ZMod
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.LocalRing.CoefficientField
import TauCeti.RingTheory.LocalRing.CohenRing
import TauCeti.RingTheory.LocalRing.SystemOfParameters.Basic
import TauCeti.RingTheory.Localization.Rat
import TauCeti.RingTheory.MvPowerSeries.Japanese
import TauCeti.RingTheory.NoetherNormalization.CompleteLocal
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.MvPowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Complete Noetherian local rings are Nagata

Let `R` be a Noetherian local ring which is complete for the adic topology of its maximal ideal.
If `R` is a domain, it is Japanese: its integral closure in every finite extension of its fraction
field is a finite `R`-module. Quotients of `R` are again complete, so in general `R` is Nagata.

By Noether normalization (`TauCeti.exists_injective_finite_mvPowerSeries`) a complete local domain
`R` is a finite extension of a power series ring `Λ⟦X₁, …, Xₙ⟧` over a coefficient ring `Λ`, so it
suffices that this ring is Japanese. If `R` contains a field, `Λ` is its residue field and the
statement is `TauCeti.MvPowerSeries.isJapanese`. Otherwise `R` has characteristic zero and residue
characteristic `p > 0`. Then `Λ` is a Cohen ring, a complete discrete valuation ring with
uniformizer `p` (`TauCeti.exists_isDiscreteValuationRing_subring`), and `Λ⟦X₁, …, Xₙ⟧` is a
regular ring with a fraction field of characteristic zero.

This is the finiteness of normalization behind the theory of analytically unramified local rings,
and it makes quasi-excellent rings Nagata.

## Main results

* `TauCeti.Ring.IsJapanese.of_isAdicComplete`: a complete Noetherian local domain is Japanese.
* `TauCeti.Ring.IsNagata.of_isAdicComplete`: a complete Noetherian local ring is Nagata.

## References

* [Stacks Project, Lemma 10.162.8 (032W)](https://stacks.math.columbia.edu/tag/032W)
-/

public section

open IsLocalRing Ideal RingTheory.Sequence

namespace TauCeti.Ring

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (maximalIdeal R) R]

/-- A complete Noetherian local domain containing a field is Japanese, being a finite extension of
a power series ring over its residue field. -/
private theorem IsJapanese.of_isAdicComplete_of_field [IsDomain R] (k : Type*) [Field k]
    [Algebra k R] : IsJapanese R := by
  obtain ⟨s, hs⟩ := exists_residueFieldSection k R
  obtain ⟨xs, hxs⟩ := exists_isSystemOfParameters R
  obtain ⟨φ, -, -, hinj, hfin⟩ := exists_injective_finite_mvPowerSeries s
    (.of_surjective _ fun a ↦ ⟨a, hs a⟩)
    (fun i : Fin xs.length ↦ xs[i])
    (by rw [maximalIdeal_eq_bot, Ideal.map_bot, bot_sup_eq, ← ofList_eq_span_range_getElem,
      hxs.radical_ofList_eq])
    (by simp [← hxs.length_eq])
  let := φ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin xs.length) (ResidueField R)) R := hfin
  have : FaithfulSMul (MvPowerSeries (Fin xs.length) (ResidueField R)) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  exact .of_finite (MvPowerSeries (Fin xs.length) (ResidueField R)) R

/-- A complete Noetherian local domain of mixed characteristic is Japanese, being a finite extension
of a power series ring over a complete discrete valuation ring of characteristic zero. -/
private theorem IsJapanese.of_isAdicComplete_of_charZero [IsDomain R] [CharZero R] {p : ℕ}
    [Fact p.Prime] (hp : (p : R) ∈ maximalIdeal R) : IsJapanese R := by
  have hp0 : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hreg : IsRegular (p : R) := isRegular_iff_ne_zero.mpr hp0
  obtain ⟨Λ, _, _, hmax, _, hres⟩ := exists_isDiscreteValuationRing_subring hp hreg
  -- Extend `p` to a system of parameters `p, z₁, …, zₙ` of `R`.
  obtain ⟨zs, hzs⟩ := RingTheory.Sequence.IsRegular.exists_isSystemOfParameters_append
    (rs := [(p : R)]) <|
      (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal (by simpa using hp)).mpr <|
        (isWeaklyRegular_singleton_iff R _).mpr hreg.left.isSMulRegular
  obtain ⟨φ, -, -, hinj, hfin⟩ := exists_injective_finite_mvPowerSeries Λ.subtype
    (.of_surjective _ hres) (fun i : Fin zs.length ↦ zs[i])
    (by
      rw [← ofList_eq_span_range_getElem, hmax, map_span, Set.image_singleton, map_natCast,
        ← hzs.radical_ofList_eq, List.singleton_append, ofList_cons])
    (by
      rw [IsDiscreteValuationRing.ringKrullDim_eq_one, ← hzs.length_eq]
      simp [add_comm])
  let := φ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin zs.length) Λ) R := hfin
  have : FaithfulSMul (MvPowerSeries (Fin zs.length) Λ) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : CharZero (MvPowerSeries (Fin zs.length) Λ) := φ.charZero
  exact .of_finite (MvPowerSeries (Fin zs.length) Λ) R

variable (R) in
/-- **A complete Noetherian local domain is Japanese**: its integral closure in every finite
extension of its fraction field, inseparable extensions included, is a finite module. Stacks,
Lemma 10.162.8 (032W). -/
instance IsJapanese.of_isAdicComplete [IsDomain R] : IsJapanese R := by
  obtain _ | ⟨p, _, _⟩ := CharP.exists' R
  swap
  · -- `R` contains `𝔽_p`.
    let : Algebra (ZMod p) R := ZMod.algebra R p
    exact .of_isAdicComplete_of_field (ZMod p)
  obtain _ | ⟨q, _, hq⟩ := CharP.exists' (ResidueField R)
  swap
  · -- Mixed characteristic.
    exact .of_isAdicComplete_of_charZero ((charP_residueField_iff Fact.out).mp hq)
  · -- The residue field has characteristic zero, so `R` contains `ℚ`.
    obtain ⟨_⟩ := nonempty_algebra_of_isUnit_natCast_succ (R := R) fun n ↦ by
      rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_add, map_natCast, map_one]
      exact n.cast_add_one_ne_zero
    exact .of_isAdicComplete_of_field ℚ

variable (R) in
/-- **A complete Noetherian local ring is Nagata.** Stacks, Lemma 10.162.8 (032W). This is not an
instance, since `IsNagata` extends `IsNoetherianRing`, which is a hypothesis here. -/
theorem IsNagata.of_isAdicComplete : IsNagata R where
  isJapanese_quotient P _ := by
    have : IsLocalRing (R ⧸ P) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have := IsAdicComplete.of_finite_of_isLocalRing R (R ⧸ P)
    exact .of_isAdicComplete (R ⧸ P)

end TauCeti.Ring
