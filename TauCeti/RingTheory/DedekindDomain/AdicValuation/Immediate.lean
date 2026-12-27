/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.Valuation.Ramification.Idx
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.Ramification.Immediate

/-!
# The completion is an immediate extension

Let `K` be the fraction field of a Dedekind domain and `P` a nonzero prime of it. The completion of
`K` at `P` has the same value group and the same residue field as `K`: since `K` is dense in it,
every nonzero element `c` is approximated by an element of `K` better than to its own size, and this
characterizes immediate extensions
(`Valuation.HasExtension.ramificationIdx_eq_one_and_surjective_algebraMap_residueField_iff`).

Every surjective valuation `v : K → ℤᵐ⁰` of a field is of this form, since its valuation ring is a
discrete valuation ring.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.hasExtension_valued_adicCompletion`: the valuation of the
  completion at `P` extends the `P`-adic valuation.
* `ramificationIdx_eq_one_and_surjective_algebraMap_residueField_adicCompletion` (in the same
  namespace): the completion at `P` is an immediate extension.
* `Valuation.exists_isAdicComplete_immediate`: a normalized discrete valuation has an immediate
  extension to a complete field.

## References

* J.-P. Serre, *Local Fields*, Chapter II.
-/

public section

open IsDedekindDomain IsLocalRing

open scoped WithZero

universe u

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (P : HeightOneSpectrum R)

/-- The valuation of the completion of `K` at `P` extends the `P`-adic valuation of `K`. -/
instance hasExtension_valued_adicCompletion :
    (P.valuation K).HasExtension (Valued.v : Valuation (P.adicCompletion K) ℤᵐ⁰) where
  val_isEquiv_comap := .of_eq (Valuation.ext fun x ↦ (P.valuedAdicCompletion_algebraMap x).symm)

/-- **The completion is an immediate extension.** The completion of `K` at `P` has ramification
index `1` over `K`, and its residue field is that of the `P`-adic valuation of `K`. -/
theorem ramificationIdx_eq_one_and_surjective_algebraMap_residueField_adicCompletion :
    (Valued.v : Valuation (P.adicCompletion K) ℤᵐ⁰).ramificationIdx K = 1 ∧
      Function.Surjective (algebraMap (ResidueField (P.valuation K).valuationSubring)
        (ResidueField (Valued.v : Valuation (P.adicCompletion K) ℤᵐ⁰).valuationSubring)) := by
  -- By density every nonzero `c` is approximated by an element of `K` better than to its own size.
  refine (Valuation.HasExtension.ramificationIdx_eq_one_and_surjective_algebraMap_residueField_iff
    (P.valuation K)).2 fun c hc ↦ ?_
  have hc' : Valued.v c ≠ (0 : ℤᵐ⁰) := (Valuation.ne_zero_iff _).2 hc
  obtain ⟨a, ha⟩ := P.exists_valued_sub_algebraMap_le c (1 - WithZero.log (Valued.v c))
  refine ⟨a, ha.trans_lt ?_⟩
  rw [← WithZero.lt_log_iff_exp_lt hc']
  lia

end IsDedekindDomain.HeightOneSpectrum

namespace Valuation

/-- **A normalized discrete valuation has a complete immediate extension.** For a surjective
valuation `v : K → ℤᵐ⁰` there are an extension `K'` of `K` and a surjective valuation
`v' : K' → ℤᵐ⁰` extending `v` such that `K'` is complete and `K' / K` is immediate: the ramification
index is `1` and the residue field map is surjective. The proof takes the completion of `K`. -/
theorem exists_isAdicComplete_immediate {K : Type u} [Field K] (v : Valuation K ℤᵐ⁰)
    (hv : Function.Surjective v) :
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (v' : Valuation K' ℤᵐ⁰)
      (_ : v.HasExtension v'), Function.Surjective v' ∧
      IsAdicComplete (maximalIdeal v'.valuationSubring) v'.valuationSubring ∧
      v'.ramificationIdx K = 1 ∧ Function.Surjective
        (algebraMap (ResidueField v.valuationSubring) (ResidueField v'.valuationSubring)) := by
  have := valuationSubring_isDiscreteValuationRing_of_surjective v hv
  obtain ⟨P, hP, -⟩ :=
    existsUnique_heightOneSpectrum_valuation_eq v.valuationSubring hv fun a ↦ a.property
  -- `P` is a prime of the valuation ring of `v`, so state the claim for any `u` equal to `v`.
  suffices ∀ u : Valuation K ℤᵐ⁰, P.valuation K = u →
      ∃ _ : u.HasExtension (Valued.v : Valuation (P.adicCompletion K) ℤᵐ⁰),
        (Valued.v : Valuation (P.adicCompletion K) ℤᵐ⁰).ramificationIdx K = 1 ∧
        Function.Surjective (algebraMap (ResidueField u.valuationSubring) (ResidueField
          (Valued.v : Valuation (P.adicCompletion K) ℤᵐ⁰).valuationSubring)) by
    obtain ⟨h, h'⟩ := this v hP
    exact ⟨P.adicCompletion K, inferInstance, inferInstance, Valued.v, h,
      P.valuedAdicCompletion_surjective K, P.isAdicComplete_adicCompletionIntegers, h'⟩
  rintro _ rfl
  exact ⟨inferInstance,
    P.ramificationIdx_eq_one_and_surjective_algebraMap_residueField_adicCompletion K⟩

end Valuation
