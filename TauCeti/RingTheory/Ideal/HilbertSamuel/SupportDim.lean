/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Module
public import TauCeti.RingTheory.Ideal.HilbertSamuel

import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.LocalRing.Quotient
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.SMulTop
import TauCeti.RingTheory.LocalRing.SystemOfParameters

/-!
# Support-dimension bound for the Hilbert–Samuel polynomial

Over a noetherian local ring `(A, 𝔪)`, for a finite `A`-module `M` and any ideal `I` of `A`, the
Hilbert–Samuel polynomial `I.hilbertSamuelPoly M` has degree at most the support dimension
`Module.supportDim A M` (`Ideal.natDegree_hilbertSamuelPoly_le_of_supportDim_le`).

When `M = 0` or `M / IM` does not have finite length, the polynomial vanishes identically.
Otherwise, replacing `A` by the noetherian local ring `B = A ⧸ Module.annihilator A M` preserves
the Hilbert–Samuel polynomial and reduces `Module.supportDim A M` to `ringKrullDim B`. A system
of parameters of `B` generates an `𝔪_B`-primary ideal `Q` by `dim B` elements, whose
Hilbert–Samuel polynomial has degree at most `dim B`. Because `M / IM` has finite length, its
annihilator in `B` has Artinian quotient, hence contains a power of `𝔪_B` and therefore a power
of `Q`. Thus `Q ^ k • ⊤ ≤ (I B) • ⊤`, and `Ideal.natDegree_hilbertSamuelPoly_le_of_pow_smul_top_le`
bounds the degree for `I` by that for `Q`.

## Main results

* `Ideal.natDegree_hilbertSamuelPoly_le_of_supportDim_le`: over a noetherian local ring `A`, for
  a finite `A`-module `M` with `Module.supportDim A M ≤ d`, every ideal `I` satisfies
  `(I.hilbertSamuelPoly M).natDegree ≤ d`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison–Wesley (1969),
  Chapter 11, Proposition 11.4 and Theorem 11.14.
* The Stacks Project, [Proposition 10.60.9 (Tag 00KQ)](https://stacks.math.columbia.edu/tag/00KQ)
  and [Lemma 10.62.6 (Tag 00L8)](https://stacks.math.columbia.edu/tag/00L8).
-/

public section

open IsLocalRing

namespace Ideal

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- **Support-dimension bound on the degree of the Hilbert–Samuel polynomial.** Over a noetherian
local ring `A`, for a finite `A`-module `M` and any ideal `I` of `A`, if
`Module.supportDim A M ≤ d`, then `(I.hilbertSamuelPoly M).natDegree ≤ d`. -/
theorem natDegree_hilbertSamuelPoly_le_of_supportDim_le [IsLocalRing A] [IsNoetherianRing A]
    [Module.Finite A M] (I : Ideal A) {d : ℕ} (hd : Module.supportDim A M ≤ d) :
    (I.hilbertSamuelPoly M).natDegree ≤ d := by
  by_cases hfl : IsFiniteLength A (M ⧸ (I • (⊤ : Submodule A M)))
  · cases subsingleton_or_nontrivial M
    · simp
    -- Pass to the faithful noetherian local quotient `B = A ⧸ ann_A(M)`.
    set B := A ⧸ Module.annihilator A M
    have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr fun h ↦
      not_subsingleton M ((Module.annihilator_eq_top_iff (R := A) (M := M)).mp h)
    have : IsLocalRing B :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    let _ : Module B M := Module.quotientAnnihilator
    have : Module.Finite B M := Module.Finite.of_restrictScalars_finite A B M
    set IB : Ideal B := I.map (algebraMap A B)
    rw [← I.hilbertSamuelPoly_map_algebraMap_of_surjective (S := B) Ideal.Quotient.mk_surjective]
    -- `M / IB M` has finite length over `B`, so a power of `𝔪_B` annihilates it.
    have hflB : IsFiniteLength B (M ⧸ (IB • (⊤ : Submodule B M))) := by
      rw [← Module.length_ne_top_iff,
        I.length_quotient_map_algebraMap_smul_top (S := B) Ideal.Quotient.mk_surjective]
      exact Module.length_ne_top_iff.mpr hfl
    have : IsArtinianRing (B ⧸ Module.annihilator B (M ⧸ (IB • (⊤ : Submodule B M)))) :=
      TauCeti.isArtinianRing_quotient_annihilator hflB
    obtain ⟨k, hk⟩ := IsLocalRing.exists_maximalIdeal_pow_le_of_isArtinianRing_quotient
      (Module.annihilator B (M ⧸ (IB • (⊤ : Submodule B M))))
    -- Choose a system of parameters of `B`; it generates an `𝔪_B`-primary ideal `Q` by `dim B`
    -- elements, and `Q ^ k • ⊤ ≤ IB • ⊤`.
    obtain ⟨xs, hxs⟩ := TauCeti.exists_isSystemOfParameters B
    set Q : Ideal B := Ideal.ofList xs
    have hQfl : IsFiniteLength B (M ⧸ (Q • (⊤ : Submodule B M))) :=
      Q.isFiniteLength_quotient_smul_top_of_isMaximal_radical
        (hxs.radical_ofList_eq ▸ maximalIdeal.isMaximal B) M
    have hQk : Q ^ k • (⊤ : Submodule B M) ≤ IB • (⊤ : Submodule B M) :=
      Submodule.smul_le.mpr fun b hb m _ ↦ (Submodule.Quotient.mk_eq_zero _).mp <| by
        rw [Submodule.Quotient.mk_smul]
        exact Module.mem_annihilator.mp (hk (pow_le_pow_left hxs.ofList_le_maximalIdeal k hb)) _
    have hdeg_le := IB.natDegree_hilbertSamuelPoly_le_of_pow_smul_top_le
      (IsNoetherian.noetherian Q) hQfl hQk
    classical
    have hQdeg : (Q.hilbertSamuelPoly M).natDegree ≤ xs.toFinset.card :=
      Polynomial.natDegree_le_of_degree_le
        (Q.degree_hilbertSamuelPoly_le (by simp [Q, Ideal.ofList]) hQfl)
    have hlen : xs.length ≤ d := by
      exact_mod_cast (hxs.length_eq.trans_le
        (Module.supportDim_eq_ringKrullDim_quotient_annihilator A M ▸ hd) :
        (xs.length : WithBot ℕ∞) ≤ d)
    exact hdeg_le.trans (hQdeg.trans (xs.toFinset_card_le.trans hlen))
  · rw [I.hilbertSamuelPoly_eq_zero_of_not_isFiniteLength hfl]
    simp

end Ideal
