/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.LocalInner
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic

/-!
# Local inner products of residue lifts

For a nonzero ideal `N` whose prime divisors lie in `S`, this file computes integrals and local
inner products above `S` of lifts `TauCeti.integralBoxResidueLift S N Ψ` of functions `Ψ` on the
residues `(Ô / N Ô)^ι`. For an additively left-invariant measure finite on compact sets, the
integral of a lift is the mean of `Ψ` times the mass of the integral lattice `Ô^ι`: the translates
of `Ψ` by the residues have lifts with equal integrals and sum to a multiple of the indicator of
`integralBox S`.

## Main results

* `TauCeti.setIntegral_integralBoxResidueLift`: the integral of a lift over the vectors integral
  outside `S` is the mean of `Ψ` over the residues, times the mass of `Ô^ι`.
* `TauCeti.localInner_integralBoxResidueLift`: the local inner product of two lifts is the mean of
  `conj Ψ * Ψ'` over the residues, times the mass of `Ô^ι`.

## References

The inner product formula is adapted from `New.Modulus.localInner_liftFn` in
[`grh/src/Lib/Weil/DualPair/Defs.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/Defs.lean)
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC). The source reduces through a fixed map `Ô → 𝒪_E / 𝔪`; here the residues are taken in
`Ô / 𝔪 Ô` directly.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory
open scoped ComplexConjugate

namespace TauCeti

variable {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Finite ι]

variable [MeasurableSpace (ι → FiniteAdeleRing R K)]
  [OpensMeasurableSpace (ι → FiniteAdeleRing R K)]
  [MeasurableAdd (ι → FiniteAdeleRing R K)]
  [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]

/-- Let every place dividing the nonzero ideal `N` lie in `S`, and let the residues modulo `N Ô`
be finite in number. For an additively left-invariant measure finite on compact sets, the
integral of the lift of `F` over the vectors integral outside `S` is the mean of `F` over the
residues, times the mass of the integral lattice `Ô^ι`. -/
theorem setIntegral_integralBoxResidueLift {S : Set (HeightOneSpectrum R)} {N : Ideal R}
    (hN : N ≠ ⊥) (hS : ∀ v : HeightOneSpectrum R, N ≤ v.asIdeal → v ∈ S)
    [Fintype (ι → integralAdeles R K ⧸ completedIdeal K N)]
    (μ : Measure (ι → FiniteAdeleRing R K)) [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (F : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) :
    ∫ x in (integralBox (K := K) (ι := ι) Sᶜ : Set _), integralBoxResidueLift S N F x ∂μ =
      μ.real (piIntegralAdeles R K ι : Set (ι → FiniteAdeleRing R K)) * (∑ b, F b) /
        Fintype.card (ι → integralAdeles R K ⧸ completedIdeal K N) := by
  set B : Set (ι → FiniteAdeleRing R K) := SetLike.coe (integralBox (K := K) (ι := ι) Sᶜ)
  -- Every translate of `F` by a residue has the same integral: the residue comes from an
  -- integral vector, and the integral is invariant under translation by it.
  have htr (y : ι → integralAdeles R K ⧸ completedIdeal K N) :
      ∫ x in B, integralBoxResidueLift S N (fun b ↦ F (y + b)) x ∂μ =
        ∫ x in B, integralBoxResidueLift S N F x ∂μ := by
    obtain ⟨z, rfl⟩ := (Ideal.Quotient.mk_surjective (I := completedIdeal K N)).comp_left y
    simp only [Function.comp_def, integralBoxResidueLift_mk_add hS]
    exact setIntegral_add_left_eq_self_of_mem (μ := μ) _ (coe_mem_integralBox Sᶜ z)
  -- The translates sum to `∑ b, F b` times the indicator of `integralBox S`.
  have hsum (x : ι → FiniteAdeleRing R K) :
      ∑ y, integralBoxResidueLift S N (fun b ↦ F (y + b)) x =
        (∑ b, F b) * (integralBox (K := K) (ι := ι) S : Set _).indicator (fun _ ↦ 1) x := by
    by_cases hx : x ∈ integralBox (K := K) (ι := ι) S
    · simpa [hx] using Fintype.sum_equiv (Equiv.addRight _) _ F fun _ ↦ rfl
    · simp [hx]
  have hint (y : ι → integralAdeles R K ⧸ completedIdeal K N) :
      Integrable (integralBoxResidueLift S N (fun b ↦ F (y + b))) (μ.restrict B) :=
    (isSchwartzBruhatAbove_integralBoxResidueLift S hN _).integrableOn_integralBox_compl μ
  have hBS := (integralBox (K := K) (ι := ι) S).isOpen.measurableSet
  rw [eq_div_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_comm]
  calc _ = ∑ y, ∫ x in B, integralBoxResidueLift S N (fun b ↦ F (y + b)) x ∂μ := by
        simp only [htr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∫ x in B, ∑ y, integralBoxResidueLift S N (fun b ↦ F (y + b)) x ∂μ :=
        (integral_finsetSum _ fun y _ ↦ hint y).symm
    _ = ∫ x in B, (∑ b, F b) *
          (integralBox (K := K) (ι := ι) S : Set _).indicator (fun _ ↦ 1) x ∂μ := by
        simp only [hsum]
    _ = _ := by
        rw [integral_const_mul, integral_indicator_const _ hBS, measureReal_restrict_apply hBS,
          coe_integralBox_inter_coe_integralBox_compl, Complex.real_smul, mul_one, mul_comm]

/-- **Inner products of lifts.** Let every place dividing the nonzero ideal `N` lie in `S`, and
let the residues modulo `N Ô` be finite in number. For an additively left-invariant measure
finite on compact sets, the local inner product above `S` of the lifts of `Ψ` and `Ψ'` is the
mean of `conj Ψ * Ψ'` over the residues, times the mass of the integral lattice `Ô^ι`; for Haar
measure giving `Ô^ι` mass one, it is `#((Ô / N Ô)^ι)⁻¹ * ∑ b, conj (Ψ b) * Ψ' b`. Here
`Ô / N Ô ≅ R / N` (`FiniteAdeleRing.quotientEquivQuotientCompletedIdeal`). -/
theorem localInner_integralBoxResidueLift {S : Set (HeightOneSpectrum R)} {N : Ideal R}
    (hN : N ≠ ⊥) (hS : ∀ v : HeightOneSpectrum R, N ≤ v.asIdeal → v ∈ S)
    [Fintype (ι → integralAdeles R K ⧸ completedIdeal K N)]
    (μ : Measure (ι → FiniteAdeleRing R K)) [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (Ψ Ψ' : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) :
    localInner S μ (integralBoxResidueLift S N Ψ) (integralBoxResidueLift S N Ψ') =
      μ.real (piIntegralAdeles R K ι : Set (ι → FiniteAdeleRing R K)) *
        (∑ b, conj (Ψ b) * Ψ' b) /
          Fintype.card (ι → integralAdeles R K ⧸ completedIdeal K N) := by
  have h := setIntegral_integralBoxResidueLift (K := K) hN hS μ (star Ψ * Ψ')
  simp only [integralBoxResidueLift_mul, integralBoxResidueLift_star, Pi.mul_apply,
    Pi.star_apply, Complex.star_def] at h
  rw [localInner_def, h]

end TauCeti
