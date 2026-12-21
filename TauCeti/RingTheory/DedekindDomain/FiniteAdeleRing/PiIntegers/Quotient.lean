/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Reducing the integers at a finite set of places modulo an ideal

Let `R` be a Dedekind domain with fraction field `K`, `Ô` its integral finite adeles, `N` an ideal
of `R` and `S` a finite set of places containing every place that divides `N`. The class of an
integral finite adele modulo `NÔ` depends only on its components at `S`, so the reduction
`Ô → Ô ⧸ NÔ` factors through the integers `∏_{v ∈ S} 𝒪_v`
(`IsDedekindDomain.FiniteAdeleRing.piIntegersQuotient`). The reduction of a product of local rings
of integers obtained in this way is surjective, locally constant if `N ≠ 0`, and reflects units if
`S` consists of the places dividing `N`. Functions modulo `N` can therefore be read as functions on
the completions at the places dividing `N`.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.piIntegersQuotient`: the reduction
  `∏_{v ∈ S} 𝒪_v → Ô ⧸ NÔ`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.piIntegersQuotient_eq_mk`: if `y` has the components of an
  integral finite adele `x` at the places dividing `N`, its reduction is the class of `x`.
* `IsDedekindDomain.FiniteAdeleRing.piIntegersQuotient_surjective`,
  `IsDedekindDomain.FiniteAdeleRing.isLocalHom_piIntegersQuotient`,
  `IsDedekindDomain.FiniteAdeleRing.isLocallyConstant_piIntegersQuotient`: the reduction is
  surjective, reflects units and is locally constant.
* `IsDedekindDomain.FiniteAdeleRing.quotientResidue_piIntegersQuotient`: it is compatible with the
  residue maps at the places dividing `N`.
* `IsDedekindDomain.FiniteAdeleRing.mem_integralBox_iff_forall_restrictAt_mem`: a vector lies in the
  box `B_S` exactly when the components at `S` of its coordinates lie in `∏_{v ∈ S} 𝒪_v`.
* `TauCeti.integralBoxResidue_eq_piIntegersQuotient`: the residue of a vector of the box `B_S` is
  the reduction of the components at `S` of its coordinates.

## References

Adapted from `New.Exchange.exists_semilocalModReduction` and
`New.Exchange.isLocalHom_and_semilocalChar_eq_of_modulusResidue` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the reduction is shown to exist for the
ramified places of a tame character of a CM field; here it is defined for any Dedekind domain, any
ideal `N` and any finite set of places containing those that divide `N`.
-/

public section
noncomputable section

open IsDedekindDomain HeightOneSpectrum

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {S : Set (HeightOneSpectrum R)} (hS : S.Finite) {N : Ideal R}

variable (hN : ∀ v : HeightOneSpectrum R, N ≤ v.asIdeal → v ∈ S)

/-- The reduction `∏_{v ∈ S} 𝒪_v → Ô ⧸ NÔ` modulo an ideal `N`, for a finite set `S` of places
containing every place that divides `N`: an element is extended by zero to an integral finite adele
and then reduced modulo `NÔ`. -/
def piIntegersQuotient : piIntegers K S →+* integralAdeles R K ⧸ completedIdeal K N where
  toFun y := Ideal.Quotient.mk _
    ⟨extendByZeroAt hS y, (extendByZeroAt_mem_integralAdeles_iff hS).2 y.property⟩
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (completedIdeal K N))]
    exact quotientMk_completedIdeal_eq_of_forall_apply_eq fun v hv ↦
      extendByZeroAt_apply_of_mem hS _ (hN v hv)
  map_mul' y z := by
    rw [← map_mul]
    exact congrArg _ (Subtype.ext (map_mul (extendByZeroAt hS) y.val z.val))
  map_zero' := by
    rw [← map_zero (Ideal.Quotient.mk (completedIdeal K N))]
    exact congrArg _ (Subtype.ext (map_zero (extendByZeroAt hS)))
  map_add' y z := by
    rw [← map_add]
    exact congrArg _ (Subtype.ext (map_add (extendByZeroAt hS) y.val z.val))

/-- The reduction of `y` modulo `NÔ` is the class of its extension by zero. -/
theorem piIntegersQuotient_apply (y : piIntegers K S) :
    piIntegersQuotient hS hN y = Ideal.Quotient.mk _
      ⟨extendByZeroAt hS y, (extendByZeroAt_mem_integralAdeles_iff hS).2 y.property⟩ :=
  (rfl)

/-- If the integral finite adele `x` has the components of `y` at the places dividing `N`, then
the reduction of `y` modulo `NÔ` is the class of `x`. -/
theorem piIntegersQuotient_eq_mk {y : piIntegers K S} {x : integralAdeles R K}
    (h : ∀ v (hv : N ≤ v.asIdeal), y.val ⟨v, hN v hv⟩ = (x : FiniteAdeleRing R K) v) :
    piIntegersQuotient hS hN y = Ideal.Quotient.mk _ x := by
  rw [piIntegersQuotient_apply]
  exact quotientMk_completedIdeal_eq_of_forall_apply_eq fun v hv ↦
    (extendByZeroAt_apply_of_mem hS _ (hN v hv)).trans (h v hv)

/-- The reduction `∏_{v ∈ S} 𝒪_v → Ô ⧸ NÔ` is surjective. -/
theorem piIntegersQuotient_surjective :
    Function.Surjective (piIntegersQuotient (K := K) hS hN) := by
  intro r
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact ⟨⟨restrictAt K S x, mem_piIntegers.2 fun v ↦
    (restrictAt_apply x.val v).symm ▸ mem_integralAdeles.1 x.property v⟩,
    piIntegersQuotient_eq_mk hS hN fun v hv ↦ restrictAt_apply _ _⟩

/-- For a nonzero ideal `N` and a place `v` dividing `N`, the residue at `v` of the reduction of `y`
modulo `NÔ`, read in `R ⧸ N ≃ Ô ⧸ NÔ`, is the residue of the component `y_v`. -/
theorem quotientResidue_piIntegersQuotient (hN₀ : N ≠ ⊥) {v : HeightOneSpectrum R}
    (hv : N ≤ v.asIdeal) (y : piIntegers K S) :
    v.quotientResidue K hv ((quotientEquivQuotientCompletedIdeal K hN₀).symm
        (piIntegersQuotient hS hN y)) =
      IsLocalRing.residue _ (piIntegersEval K S ⟨v, hN v hv⟩ y) := by
  rw [piIntegersQuotient_apply, quotientResidue_quotientEquivQuotientCompletedIdeal_symm_mk]
  refine congrArg _ (Subtype.ext ?_)
  rw [coe_integralProj_apply, coe_piIntegersEval_apply]
  exact extendByZeroAt_apply_of_mem hS _ _

/-- If `S` is the set of places dividing the ideal `N`, then the reduction
`∏_{v ∈ S} 𝒪_v → Ô ⧸ NÔ` reflects units. -/
theorem isLocalHom_piIntegersQuotient (hSN : ∀ v ∈ S, N ≤ v.asIdeal) :
    IsLocalHom (piIntegersQuotient (K := K) hS hN) where
  map_nonunit y hy := by
    refine isUnit_of_isUnit_piIntegersResidue (Pi.isUnit_iff.2 fun v ↦ ?_)
    -- The residue map `Ô ⧸ NÔ → k_v`, defined since `N` lies in the prime ideal of `v`.
    let ρ : integralAdeles R K ⧸ completedIdeal K N →+*
        IsLocalRing.ResidueField (v.val.adicCompletionIntegers K) :=
      Ideal.Quotient.lift _ ((IsLocalRing.residue _).comp (integralProj K v.val)) fun x hx ↦
        (v.val.residue_integralProj_eq_zero_iff x).2 (completedIdeal_mono K (hSN v v.property) hx)
    have hρ : ρ (piIntegersQuotient hS hN y) = piIntegersResidue K S y v := by
      rw [piIntegersQuotient_apply, Ideal.Quotient.lift_mk, RingHom.comp_apply,
        piIntegersResidue_apply]
      refine congrArg _ (Subtype.ext ?_)
      rw [coe_integralProj_apply, coe_piIntegersEval_apply]
      exact extendByZeroAt_apply_of_mem hS _ v.property
    exact hρ ▸ hy.map ρ

/-- For a nonzero ideal `N`, the reduction `∏_{v ∈ S} 𝒪_v → Ô ⧸ NÔ` is locally constant. -/
theorem isLocallyConstant_piIntegersQuotient (hN₀ : N ≠ ⊥) :
    IsLocallyConstant (piIntegersQuotient (K := K) hS hN) := by
  refine (piIntegersQuotient (K := K) hS hN).toAddMonoidHom.isLocallyConstant_of_isOpen_ker ?_
  have hker : ((piIntegersQuotient (K := K) hS hN).toAddMonoidHom.ker : Set (piIntegers K S)) =
      (fun y : piIntegers K S ↦ (⟨extendByZeroAt hS y,
        (extendByZeroAt_mem_integralAdeles_iff hS).2 y.property⟩ : integralAdeles R K)) ⁻¹'
        completedIdeal K N := by
    ext y
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [hker]
  exact (isOpen_completedIdeal K hN₀).preimage
    (((continuous_extendByZeroAt hS).comp continuous_subtypeVal).subtype_mk _)

end IsDedekindDomain.FiniteAdeleRing

namespace TauCeti

open IsDedekindDomain.FiniteAdeleRing

variable {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Finite ι] {S : Set (HeightOneSpectrum R)} (hS : S.Finite) {N : Ideal R}
  (hN : ∀ v : HeightOneSpectrum R, N ≤ v.asIdeal → v ∈ S)

/-- A finite adelic vector lies in the box `B_S` exactly when the components at `S` of its
coordinates lie in `∏_{v ∈ S} 𝒪_v`. -/
theorem _root_.IsDedekindDomain.FiniteAdeleRing.mem_integralBox_iff_forall_restrictAt_mem
    {S : Set (HeightOneSpectrum R)} {x : ι → FiniteAdeleRing R K} :
    x ∈ integralBox S ↔ ∀ i, restrictAt K S (x i) ∈ piIntegers K S := by
  simp only [mem_integralBox_iff_forall_mem, mem_piIntegers, restrictAt_apply, Subtype.forall]

/-- The residue modulo `NÔ` of a vector of the box `B_S` is the reduction of the components at `S`
of its coordinates. -/
theorem integralBoxResidue_eq_piIntegersQuotient (x : integralBox (K := K) (ι := ι) S) (i : ι) :
    integralBoxResidue S N x i = piIntegersQuotient hS hN
      ⟨restrictAt K S (x.val i), mem_integralBox_iff_forall_restrictAt_mem.1 x.property i⟩ := by
  rw [integralBoxResidue_apply]
  refine (piIntegersQuotient_eq_mk hS hN fun v hv ↦ ?_).symm
  simp [projectPlaces_apply, hN v hv]

end TauCeti
