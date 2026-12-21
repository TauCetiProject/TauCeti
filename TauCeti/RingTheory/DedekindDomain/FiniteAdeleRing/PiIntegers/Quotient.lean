/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Reducing the integers at a set of places modulo an ideal

Let `R` be a Dedekind domain with fraction field `K`, `Ô` its integral finite adeles, `N` an ideal
of `R` and `S` a set of places containing every place that divides `N`. The class of an integral
finite adele modulo `NÔ` depends only on its components at `S`, so the reduction `Ô → Ô ⧸ NÔ`
factors through the integers `∏_{v ∈ S} 𝒪_v`
(`IsDedekindDomain.FiniteAdeleRing.piIntegersQuotient`). Functions modulo `N` can therefore be read
as functions on the completions at the places dividing `N`.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.piIntegersQuotient`: the reduction
  `∏_{v ∈ S} 𝒪_v → Ô ⧸ NÔ`, for a set `S` that contains the places dividing `N`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.piIntegersQuotient_eq_mk`: if `y` has the components of an
  integral finite adele `x` at the places dividing `N`, its reduction is the class of `x`.
* `IsDedekindDomain.FiniteAdeleRing.piIntegersQuotient_surjective`: the reduction is surjective.
* `IsDedekindDomain.FiniteAdeleRing.isLocalHom_piIntegersQuotient`: if every place in `S` divides
  `N`, the reduction reflects units.
* `IsDedekindDomain.FiniteAdeleRing.isLocallyConstant_piIntegersQuotient`: if `N ≠ 0`, the
  reduction is locally constant.
* `IsDedekindDomain.FiniteAdeleRing.quotientCompletedIdealResidue_piIntegersQuotient`: the residue
  of the reduction of `y` at a place `v` dividing `N` is the residue of the component `y_v`;
  `IsDedekindDomain.FiniteAdeleRing.quotientResidue_piIntegersQuotient` is the version read in
  `R ⧸ N`, for `N ≠ 0`.

## References

Adapted from `New.Exchange.exists_semilocalModReduction` and
`New.Exchange.isLocalHom_and_semilocalChar_eq_of_modulusResidue` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the reduction is shown to exist for the
ramified places of a tame character of a CM field; here it is defined for any Dedekind domain, any
ideal `N` and any set of places containing those that divide `N`.
-/

public section
noncomputable section

open IsDedekindDomain HeightOneSpectrum

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {S : Set (HeightOneSpectrum R)} {N : Ideal R}
  (hN : ∀ v : HeightOneSpectrum R, N ≤ v.asIdeal → v ∈ S)

/-- The reduction `∏_{v ∈ S} 𝒪_v → Ô ⧸ NÔ` modulo an ideal `N`, for a set `S` of places containing
every place that divides `N`: an element is extended by zero to an integral finite adele and then
reduced modulo `NÔ`. -/
def piIntegersQuotient : piIntegers K S →+* integralAdeles R K ⧸ completedIdeal K N where
  __ := (Ideal.Quotient.mk (completedIdeal K N)).toNonUnitalRingHom.comp
    (piIntegersExtendByZero K S)
  map_one' := by
    refine (quotientMk_completedIdeal_eq_of_forall_integralProj_eq fun v hv ↦ ?_).trans
      (map_one (Ideal.Quotient.mk (completedIdeal K N)))
    exact (integralProj_piIntegersExtendByZero_of_mem 1 (hN v hv)).trans
      ((map_one _).trans (map_one _).symm)

/-- The reduction of `y` modulo `NÔ` is the class of its extension by zero. -/
theorem piIntegersQuotient_apply (y : piIntegers K S) :
    piIntegersQuotient hN y = Ideal.Quotient.mk _ (piIntegersExtendByZero K S y) :=
  (rfl)

/-- If the integral finite adele `x` has the components of `y` at the places dividing `N`, then
the reduction of `y` modulo `NÔ` is the class of `x`. -/
theorem piIntegersQuotient_eq_mk {y : piIntegers K S} {x : integralAdeles R K}
    (h : ∀ v (hv : N ≤ v.asIdeal), piIntegersEval K S ⟨v, hN v hv⟩ y = integralProj K v x) :
    piIntegersQuotient hN y = Ideal.Quotient.mk _ x := by
  rw [piIntegersQuotient_apply]
  exact quotientMk_completedIdeal_eq_of_forall_integralProj_eq fun v hv ↦
    (integralProj_piIntegersExtendByZero_of_mem y (hN v hv)).trans (h v hv)

/-- The reduction `∏_{v ∈ S} 𝒪_v → Ô ⧸ NÔ` is surjective. -/
theorem piIntegersQuotient_surjective :
    Function.Surjective (piIntegersQuotient (K := K) hN) := by
  intro r
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  refine ⟨⟨restrictAt K S x, mem_piIntegers.2 fun v ↦ ?_⟩,
    piIntegersQuotient_eq_mk hN fun v hv ↦ Subtype.ext ?_⟩
  · rw [restrictAt_apply]
    exact mem_integralAdeles.1 x.property v
  · rw [coe_piIntegersEval_apply, coe_integralProj_apply]
    exact restrictAt_apply _ _

/-- For a place `v` dividing `N`, the residue at `v` of the reduction of `y` modulo `NÔ` is the
residue of the component `y_v`. -/
@[simp]
theorem quotientCompletedIdealResidue_piIntegersQuotient {v : HeightOneSpectrum R}
    (hv : N ≤ v.asIdeal) (y : piIntegers K S) :
    v.quotientCompletedIdealResidue K hv (piIntegersQuotient hN y) =
      IsLocalRing.residue _ (piIntegersEval K S ⟨v, hN v hv⟩ y) := by
  rw [piIntegersQuotient_apply, quotientCompletedIdealResidue_mk,
    integralProj_piIntegersExtendByZero_of_mem y (hN v hv)]

/-- For a nonzero ideal `N` and a place `v` dividing `N`, the residue at `v` of the reduction of `y`
modulo `NÔ`, read in `R ⧸ N ≃ Ô ⧸ NÔ`, is the residue of the component `y_v`. -/
@[simp]
theorem quotientResidue_piIntegersQuotient (hN₀ : N ≠ ⊥) {v : HeightOneSpectrum R}
    (hv : N ≤ v.asIdeal) (y : piIntegers K S) :
    v.quotientResidue K hv ((quotientEquivQuotientCompletedIdeal K hN₀).symm
        (piIntegersQuotient hN y)) =
      IsLocalRing.residue _ (piIntegersEval K S ⟨v, hN v hv⟩ y) := by
  rw [quotientResidue_quotientEquivQuotientCompletedIdeal_symm,
    quotientCompletedIdealResidue_piIntegersQuotient]

/-- If `S` is the set of places dividing the ideal `N`, then the reduction
`∏_{v ∈ S} 𝒪_v → Ô ⧸ NÔ` reflects units. -/
theorem isLocalHom_piIntegersQuotient (hSN : ∀ v ∈ S, N ≤ v.asIdeal) :
    IsLocalHom (piIntegersQuotient (K := K) hN) where
  map_nonunit y hy := by
    refine isUnit_of_isUnit_piIntegersResidue (Pi.isUnit_iff.2 fun v ↦ ?_)
    rw [piIntegersResidue_apply,
      ← quotientCompletedIdealResidue_piIntegersQuotient hN (hSN v v.property)]
    exact hy.map _

/-- For a nonzero ideal `N`, the reduction `∏_{v ∈ S} 𝒪_v → Ô ⧸ NÔ` is locally constant. -/
theorem isLocallyConstant_piIntegersQuotient (hN₀ : N ≠ ⊥) :
    IsLocallyConstant (piIntegersQuotient (K := K) hN) := by
  -- Only the components at the finite set `T` of places dividing `N` matter.
  let T : Set (HeightOneSpectrum R) := {v | N ≤ v.asIdeal}
  have hT : T.Finite := by simpa only [T, Ideal.dvd_iff_le] using Ideal.finite_factors hN₀
  let g (y : piIntegers K S) : integralAdeles R K := piIntegersExtendByZero K T
    ⟨fun v ↦ y.val ⟨v, hN v v.property⟩, mem_piIntegers.2 fun v ↦
      mem_piIntegers.1 y.property ⟨v, hN v v.property⟩⟩
  have hg : Continuous g := by
    refine continuous_induced_rng.2 ?_
    simp only [Function.comp_def, g, coe_piIntegersExtendByZero hT]
    exact (continuous_extendByZeroAt hT).comp <|
      continuous_pi fun v ↦ (continuous_apply _).comp continuous_subtypeVal
  have hgy (y : piIntegers K S) : piIntegersQuotient hN y = Ideal.Quotient.mk _ (g y) :=
    piIntegersQuotient_eq_mk hN fun v hv ↦ Subtype.ext <| by
      rw [integralProj_piIntegersExtendByZero_of_mem _ (show v ∈ T from hv),
        coe_piIntegersEval_apply, coe_piIntegersEval_apply]
  refine (piIntegersQuotient (K := K) hN).toAddMonoidHom.isLocallyConstant_of_isOpen_ker ?_
  have hker : ((piIntegersQuotient (K := K) hN).toAddMonoidHom.ker : Set (piIntegers K S)) =
      g ⁻¹' completedIdeal K N := by
    ext y
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, Set.mem_preimage, SetLike.mem_coe,
      ← Ideal.Quotient.eq_zero_iff_mem, ← hgy, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass]
  rw [hker]
  exact (isOpen_completedIdeal K hN₀).preimage hg

end IsDedekindDomain.FiniteAdeleRing
