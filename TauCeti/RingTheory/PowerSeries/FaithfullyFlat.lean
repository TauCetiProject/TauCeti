/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RingHom.Flat
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.PowerSeries.Jacobson

/-!
# Extending the coefficients of a power series ring

Let `R → S` be a flat map of noetherian rings. Then the coefficientwise map `R⟦X⟧ → S⟦X⟧` is flat
(`PowerSeries.flat_powerSeries`), and it is faithfully flat when `R → S` is
(`PowerSeries.faithfullyFlat_powerSeries`).

The main example is an extension of discrete valuation rings `O → O'`, such as a finite
extension or the completed maximal unramified extension `Ô^ur` of the ring of integers `O` of a
finite extension of `ℚ_p`. Then `O⟦X⟧ → O'⟦X⟧` is the coefficient extension of Iwasawa
algebras, along which characteristic ideals of finitely generated torsion modules are compatible
(`TauCeti.Iwasawa.charIdeal_baseChange`). When `O'` is infinite over `O`, as for `Ô^ur`, the ring
`O'⟦X⟧` is not the base change `O' ⊗[O] O⟦X⟧`, so flatness does not follow from base change.

Flatness comes from the local criterion for flatness (`Module.Flat.of_flat_quotSMulTop`) applied
to `X`, which is a nonzerodivisor in the Jacobson radical of `S⟦X⟧`: reducing modulo `X` turns
`R⟦X⟧ → S⟦X⟧` into the flat map `R → S`. For faithful flatness, a proper ideal of `R⟦X⟧` has
proper image under the constant coefficient, and this image stays proper in `S`.

## Main results

* `PowerSeries.flat_powerSeries`: for a flat map `R → S` of noetherian rings, `S⟦X⟧` is flat over
  `R⟦X⟧`.
* `PowerSeries.faithfullyFlat_powerSeries`: if moreover `R → S` is faithfully flat, then `S⟦X⟧`
  is faithfully flat over `R⟦X⟧`.

## References

* [Stacks Project, Lemma 00ML](https://stacks.math.columbia.edu/tag/00ML), the local criterion
  for flatness.
-/

public section

open Module

namespace PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Modulo `X`, the coefficient extension `R⟦X⟧ → S⟦X⟧` is the flat map `R → S`. -/
private theorem flat_quotient_span_X [Flat R S] :
    Flat (R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧)})
      (S⟦X⟧ ⧸ (Ideal.span {(X : R⟦X⟧)}).map (algebraMap R⟦X⟧ S⟦X⟧)) := by
  have hJ : (Ideal.span {(X : R⟦X⟧)}).map (algebraMap R⟦X⟧ S⟦X⟧) = Ideal.span {(X : S⟦X⟧)} := by
    simp [Ideal.map_span, algebraMap_apply'']
  let eR := (quotientSpanXAlgEquiv R R).toRingEquiv
  let eS := (Ideal.quotEquivOfEq hJ).trans (quotientSpanXAlgEquiv S S).toRingEquiv
  -- The reduction of `R⟦X⟧ → S⟦X⟧` modulo `X` is `R → S`, read through `eR` and `eS`.
  have h : algebraMap (R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧)})
      (S⟦X⟧ ⧸ (Ideal.span {(X : R⟦X⟧)}).map (algebraMap R⟦X⟧ S⟦X⟧)) =
      (eS.symm : S →+* _).comp ((algebraMap R S).comp (eR : _ →+* R)) := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun f ↦ ?_)
    rw [RingHom.comp_apply, Ideal.Quotient.algebraMap_quotient_map_quotient]
    apply eS.injective
    simp [eR, eS, algebraMap_apply'']
  rw [← RingHom.flat_algebraMap_iff, h]
  exact ((RingHom.Flat.of_bijective eR.bijective).comp
    (RingHom.flat_algebraMap_iff.mpr ‹_›)).comp (RingHom.Flat.of_bijective eS.symm.bijective)

variable [IsNoetherianRing R] [IsNoetherianRing S]

/-- **Extending the coefficients of a power series ring is flat.** For a flat map `R → S` of
noetherian rings, `S⟦X⟧` is flat over `R⟦X⟧`. -/
instance flat_powerSeries [Flat R S] : Flat R⟦X⟧ S⟦X⟧ := by
  set I := Ideal.span {(X : R⟦X⟧)}
  set J := I.map (algebraMap R⟦X⟧ S⟦X⟧)
  have : Flat (R⟦X⟧ ⧸ I) (S⟦X⟧ ⧸ J) := flat_quotient_span_X
  -- Modulo `X`, the map is flat, and `X` is a nonzerodivisor in the Jacobson radical of `S⟦X⟧`.
  let e : QuotSMulTop (X : R⟦X⟧) S⟦X⟧ ≃ₗ[R⟦X⟧] S⟦X⟧ ⧸ J :=
    Submodule.quotEquivOfEq _ (J.restrictScalars R⟦X⟧)
      (by rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_top_eq_map]) ≪≫ₗ
      Submodule.Quotient.restrictScalarsEquiv R⟦X⟧ J
  have : Flat (R⟦X⟧ ⧸ I) (QuotSMulTop (X : R⟦X⟧) S⟦X⟧) :=
    .of_linearEquiv (e.extendScalarsOfSurjective Ideal.Quotient.mk_surjective)
  have hX : algebraMap R⟦X⟧ S⟦X⟧ X = X := by rw [algebraMap_apply'', map_X]
  have reg : IsSMulRegular S⟦X⟧ (algebraMap R⟦X⟧ S⟦X⟧ X) :=
    hX ▸ IsLeftRegular.isSMulRegular fun _ _ ↦ X_mul_cancel
  exact Flat.of_flat_quotSMulTop (S := S⟦X⟧) (hX ▸ mem_jacobson_iff.mpr (by simp))
    ((isSMulRegular_algebraMap_iff (A := S⟦X⟧)).1 reg)

/-- **Extending the coefficients of a power series ring is faithfully flat.** For a faithfully
flat map `R → S` of noetherian rings, `S⟦X⟧` is faithfully flat over `R⟦X⟧`. -/
instance faithfullyFlat_powerSeries [FaithfullyFlat R S] : FaithfullyFlat R⟦X⟧ S⟦X⟧ := by
  refine (FaithfullyFlat.iff_flat_and_ideal_smul_eq_top _ _).mpr ⟨inferInstance, fun I hI ↦ ?_⟩
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff] at hI
  -- The constant coefficients of `I` generate `R`, since those of `I S⟦X⟧` generate `S`.
  have hcomm : (constantCoeff (R := S)).comp (algebraMap R⟦X⟧ S⟦X⟧) =
      (algebraMap R S).comp constantCoeff := RingHom.ext fun f ↦ by simp [algebraMap_apply'']
  have h : I.map constantCoeff = ⊤ := by
    have := congrArg (Ideal.map (constantCoeff (R := S))) hI
    rw [Ideal.map_top, Ideal.map_map, hcomm, ← Ideal.map_map] at this
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) (I.map constantCoeff), this,
      Ideal.comap_top]
  obtain ⟨f, hf, hf1⟩ := (Ideal.mem_map_iff_of_surjective _
    (fun r ↦ ⟨C r, constantCoeff_C r⟩)).mp (h ▸ Submodule.mem_top : (1 : R) ∈ I.map constantCoeff)
  exact Ideal.eq_top_of_isUnit_mem _ hf (isUnit_iff_constantCoeff.mpr (hf1 ▸ isUnit_one))

end PowerSeries
