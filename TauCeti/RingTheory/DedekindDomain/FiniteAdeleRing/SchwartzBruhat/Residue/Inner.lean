/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.LocalInner
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue
import TauCeti.MeasureTheory.Group.OpenSubgroup.FiniteQuotient

/-!
# Local inner products of residue lifts

For a nonzero ideal `N` whose prime divisors lie in `S`, this file computes integrals and local
inner products above `S` of lifts `TauCeti.integralBoxResidueLift S N Ψ` of functions `Ψ` on the
residues `(Ô / N Ô)^ι`. For an additively left-invariant measure finite on compact sets, the
integral of a lift is the mean of `Ψ` times the mass of the integral lattice `Ô^ι`: the lift
vanishes off `integralBox S`, and on `Ô^ι` it factors through the componentwise reduction modulo
`N Ô`, so `MeasureTheory.card_smul_setIntegral_eq_measureReal_smul_sum` applies.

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
  [BorelSpace (ι → FiniteAdeleRing R K)]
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
  have hBS := coe_integralBox_inter_coe_integralBox_compl (K := K) (ι := ι) S
  -- The lift vanishes off `integralBox S`, which meets `integralBox Sᶜ` in `Ô^ι`.
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (integralBox Sᶜ).isOpen.measurableSet
    (fun x hx ↦ (hBS.ge hx).2) fun x hx ↦
      integralBoxResidueLift_of_notMem S N F fun h ↦ hx.2 (hBS.le ⟨h, hx.1⟩)]
  -- On `Ô^ι`, the lift factors through the componentwise reduction modulo `N Ô`.
  let π : piIntegralAdeles R K ι →+ (ι → integralAdeles R K ⧸ completedIdeal K N) :=
    { toFun x i := Ideal.Quotient.mk _ ⟨x.val i, mem_piIntegralAdeles.1 x.property i⟩
      map_zero' := funext fun _ ↦ map_zero (Ideal.Quotient.mk _)
      map_add' _ _ := funext fun _ ↦ by rw [Pi.add_apply, ← map_add]; rfl }
  have hπ (Ψ : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ)
      (x : piIntegralAdeles R K ι) : integralBoxResidueLift S N Ψ x = Ψ (π x) :=
    (integralBoxResidueLift_of_mem S N Ψ (coe_mem_integralBox S _)).trans <| congrArg Ψ <|
      integralBoxResidue_coe_eq_mk hS fun i ↦ ⟨x.val i, mem_piIntegralAdeles.1 x.property i⟩
  -- `π` is locally constant, as the lift of an injective function is.
  let g (b : ι → integralAdeles R K ⧸ completedIdeal K N) : ℂ := (Fintype.equivFin _ b : ℕ)
  have hπc : IsLocallyConstant π := .desc π g (funext (hπ g) ▸
    (isLocallyConstant_integralBoxResidueLift S hN g).comp_continuous continuous_subtypeVal :
      IsLocallyConstant fun x ↦ g (π x))
    fun _ _ h ↦ (Fintype.equivFin _).injective (Fin.val_injective (Nat.cast_injective h))
  have hc : IsCompact (piIntegralAdeles R K ι : Set (ι → FiniteAdeleRing R K)) :=
    (coe_piIntegralAdeles R K ι).symm ▸ isCompact_univ_pi fun _ ↦ isCompact_integralAdeles
  rw [eq_div_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_comm, ← nsmul_eq_mul,
    card_smul_setIntegral_eq_measureReal_smul_sum (isOpen_piIntegralAdeles R K ι)
      (hc.measure_lt_top (μ := μ)).ne (π := π) (fun b ↦ ⟨⟨fun i ↦ (b i).out,
        mem_piIntegralAdeles.2 fun i ↦ (b i).out.property⟩,
          funext fun i ↦ Ideal.Quotient.mk_out (b i)⟩)
      hπc (hπ F), Complex.real_smul]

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
