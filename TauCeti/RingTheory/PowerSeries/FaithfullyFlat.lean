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
import TauCeti.RingTheory.Flat.AdicComplete
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.PowerSeries.Adic.Module
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# Extending the coefficients of a power series ring

Let `R → S` be a flat map of commutative rings with `R` noetherian. Then the coefficientwise map
`R⟦X⟧ → S⟦X⟧` is flat (`PowerSeries.flat_powerSeries`), and it is faithfully flat when `R → S` is
(`PowerSeries.faithfullyFlat_powerSeries`).

The main example is an extension of discrete valuation rings `O → O'`, such as a finite
extension or the completed maximal unramified extension `Ô^ur` of the ring of integers `O` of a
finite extension of `ℚ_p`. Then `O⟦X⟧ → O'⟦X⟧` is the coefficient extension of Iwasawa
algebras, along which characteristic ideals of finitely generated torsion modules are compatible
(`TauCeti.Iwasawa.charIdeal_baseChange`). When `O'` is infinite over `O`, as for `Ô^ur`, the ring
`O'⟦X⟧` is not the base change `O' ⊗[O] O⟦X⟧`, so flatness does not follow from base change.

Flatness comes from the local criterion for flatness of adically complete modules
(`Module.Flat.of_flat_quotSMulTop_of_isAdicComplete`) applied to `X`, which is a nonzerodivisor on
the `X`-adically complete ring `S⟦X⟧`: reducing modulo `X` turns `R⟦X⟧ → S⟦X⟧` into the flat map
`R → S`. For faithful flatness, a proper ideal of `R⟦X⟧` has proper image under the constant
coefficient, and this image stays proper in `S`.

Without any hypothesis on `R → S`, the part of flatness that concerns the ideal `(X)` still holds:
`S⟦X⟧ ⊗ (X) → S⟦X⟧` is injective (`PowerSeries.span_X_subtype_lTensor_injective`).

## Main results

* `PowerSeries.span_X_subtype_lTensor_injective`: for every `R`-algebra `S`, the ideal `(X)` of
  `R⟦X⟧` stays a submodule after tensoring with `S⟦X⟧`.
* `PowerSeries.flat_powerSeries`: for a flat map `R → S` with `R` noetherian, `S⟦X⟧` is flat
  over `R⟦X⟧`.
* `PowerSeries.faithfullyFlat_powerSeries`: if moreover `R → S` is faithfully flat, then `S⟦X⟧`
  is faithfully flat over `R⟦X⟧`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128
  (2018), Remark 4.31, the local criterion for flatness of adically complete modules.
-/

public section

open Module

namespace PowerSeries

/-- **`Tor₁` with `R⟦X⟧ ⧸ (X)` vanishes.** For every `R`-algebra `S`, flat or not, the map
`S⟦X⟧ ⊗ (X) → S⟦X⟧ ⊗ R⟦X⟧` over `R⟦X⟧` is injective, since multiplication by `X` is injective on
`S⟦X⟧`. For commutative rings this is the vanishing of `Tor₁`; over commutative semirings only the
injectivity is meaningful. -/
theorem span_X_subtype_lTensor_injective {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] : Function.Injective ((Ideal.span {(X : R⟦X⟧)}).subtype.lTensor S⟦X⟧) :=
  (LinearMap.lTensor_inj_iff_rTensor_inj _ _).2 <|
    IsSMulRegular.span_singleton_subtype_rTensor_injective <|
      (isSMulRegular_algebraMap_iff S⟦X⟧).1 <| by
        rw [algebraMap_X]
        exact X_mul_injective

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Modulo `X`, the coefficient extension `R⟦X⟧ → S⟦X⟧` is the flat map `R → S`. -/
private theorem flat_quotient_span_X [Flat R S] :
    Flat (R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧)})
      (S⟦X⟧ ⧸ (Ideal.span {(X : R⟦X⟧)}).map (algebraMap R⟦X⟧ S⟦X⟧)) := by
  have hJ : (Ideal.span {(X : R⟦X⟧)}).map (algebraMap R⟦X⟧ S⟦X⟧) = Ideal.span {(X : S⟦X⟧)} :=
    map_algebraMap_span_X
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

variable [IsNoetherianRing R]

/-- **Extending the coefficients of a power series ring is flat.** For a flat map `R → S` with `R`
noetherian, `S⟦X⟧` is flat over `R⟦X⟧`. -/
instance flat_powerSeries [Flat R S] : Flat R⟦X⟧ S⟦X⟧ := by
  -- Modulo `X`, the map is flat, and `S⟦X⟧` is `X`-adically complete without `X`-torsion.
  have := flat_quotient_span_X (R := R) (S := S)
  have : Flat (R⟦X⟧ ⧸ Ideal.span {X}) (QuotSMulTop (X : R⟦X⟧) S⟦X⟧) :=
    Flat.quotSMulTop_of_flat_quotient_map
  have := isAdicComplete_span_X_of_finite_projective R S S⟦X⟧
  exact Flat.of_flat_quotSMulTop_of_isAdicComplete (isSMulRegular_X_of_flat R S S⟦X⟧)

/-- **Extending the coefficients of a power series ring is faithfully flat.** For a faithfully
flat map `R → S` with `R` noetherian, `S⟦X⟧` is faithfully flat over `R⟦X⟧`. -/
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
  obtain ⟨f, hf, hf1⟩ := (Ideal.mem_map_iff_of_surjective _ constantCoeff_surj).mp
    (h ▸ Submodule.mem_top : (1 : R) ∈ I.map constantCoeff)
  exact Ideal.eq_top_of_isUnit_mem _ hf (isUnit_iff_constantCoeff.mpr (hf1 ▸ isUnit_one))

end PowerSeries
