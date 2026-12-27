/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.RingTheory.Valuation.Ramification.Idx
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.Valuation.Center
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.Ramification.Immediate
import TauCeti.RingTheory.Valuation.Surjective

/-!
# The completion is an immediate extension

Let `v : K → ℤᵐ⁰` be a surjective valuation of a field. Its valuation ring is a discrete valuation
ring, and `v` is the adic valuation of the maximal ideal. The completion of `K` at this ideal is an
extension of `K` with the same value group and the same residue field: since `K` is dense in it,
every nonzero element `c` is approximated by an element of `K` better than to its own size, and this
characterizes immediate extensions
(`Valuation.HasExtension.ramificationIdx_eq_one_and_surjective_algebraMap_residueField_iff`).

## Main results

* `Valuation.exists_isAdicComplete_immediate`: a normalized discrete valuation has an immediate
  extension to a complete field.

## References

* J.-P. Serre, *Local Fields*, Chapter II.
-/

public section

open IsDedekindDomain IsLocalRing

open scoped WithZero

universe u

namespace Valuation

/-- **The completion is an immediate extension.** For a surjective valuation `v : K → ℤᵐ⁰` there
are an extension `K'` of `K` and a surjective valuation `v' : K' → ℤᵐ⁰` extending `v` such that
`K'` is complete and `K' / K` is immediate: the ramification index is `1` and the residue field map
is surjective. -/
theorem exists_isAdicComplete_immediate {K : Type u} [Field K] (v : Valuation K ℤᵐ⁰)
    (hv : Function.Surjective v) :
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (v' : Valuation K' ℤᵐ⁰)
      (_ : v.HasExtension v'), Function.Surjective v' ∧
      IsAdicComplete (maximalIdeal v'.valuationSubring) v'.valuationSubring ∧
      v'.ramificationIdx K = 1 ∧ Function.Surjective
        (algebraMap (ResidueField v.valuationSubring) (ResidueField v'.valuationSubring)) := by
  have := valuationSubring_isDiscreteValuationRing_of_surjective v hv
  have := isNontrivial_of_surjective hv
  let P := heightOneSpectrum v.valuationSubring v fun a ↦ a.property
  have hP : P.valuation K = v := valuation_heightOneSpectrum hv _
  have hval (x : K) : Valued.v (algebraMap K (P.adicCompletion K) x) = v x := by
    rw [HeightOneSpectrum.valuedAdicCompletion_algebraMap, hP]
  have : v.HasExtension (Valued.v : Valuation (P.adicCompletion K) ℤᵐ⁰) :=
    ⟨isEquiv_of_val_le_one fun {x} ↦ by rw [comap_apply, hval]⟩
  refine ⟨P.adicCompletion K, inferInstance, inferInstance, Valued.v, this, fun γ ↦ ?_,
    P.isAdicComplete_adicCompletionIntegers, ?_⟩
  · obtain ⟨x, rfl⟩ := hv γ
    exact ⟨_, hval x⟩
  -- By density every nonzero `c` is approximated by an element of `K` better than to its own size.
  refine (HasExtension.ramificationIdx_eq_one_and_surjective_algebraMap_residueField_iff v).2
    fun c hc ↦ ?_
  have hc' : Valued.v c ≠ (0 : ℤᵐ⁰) := (Valuation.ne_zero_iff _).2 hc
  obtain ⟨a, ha⟩ := P.exists_valued_sub_algebraMap_le c (1 - WithZero.log (Valued.v c))
  refine ⟨a, ha.trans_lt ?_⟩
  rw [← WithZero.lt_log_iff_exp_lt hc']
  lia

end Valuation
