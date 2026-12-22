/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.CompletedAugmentation
public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Map
public import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.NumberTheory.Padics.FractionField
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.BoundedQuotient
import TauCeti.RingTheory.AdicCompletion.Quotient
import TauCeti.RingTheory.Regular.Pair

/-!
# From the completed principal envelope to the `ξ`-adic completion of `A[1/p]`

Let `A` be a `p`-adically complete `ℤ_[p]`-algebra and `ξ ∈ A` such that `(p, ξ)` is a weakly
regular pair, and let `J` be an ideal of `A[1/p]` containing `ξ`. This file constructs the ring
homomorphism
`TauCeti.periodPDEnvelopeCompletion.toAdicCompletion : D̂ →+* (A[1/p])^_J`
from the `p`-adic completion `D̂` of the principal envelope `D = A[ξ ^ n / n!] ⊆ A[1/p]` to the
`J`-adic completion of `A[1/p]`. On `D` it is the inclusion `D ⊆ A[1/p]` followed by the
completion map (`TauCeti.periodPDEnvelopeCompletion.toAdicCompletion_algebraMap`).

For Fontaine's data, `A = A_inf`, `D̂ = A_cris` and `J = ker θ[1/p]`, the target is Mathlib's
`BDeRhamPlus`, and this is the map `A_cris → B_dR⁺`. A divided power series `∑ aₙ ξ ^ n / n!`
with `aₙ → 0` `p`-adically converges in every quotient `A[1/p] ⧸ J ^ m`, where all but finitely
many of its terms vanish. The construction makes this precise without choosing such expansions:

* For every `n`, the class of `ξ` in `Aₙ = A ⧸ (ξ ^ n)` is nilpotent, so its envelope `Dₙ`
  lies between `Aₙ` and `(n !)⁻¹ Aₙ` inside `Aₙ[1/p]`. As `Aₙ` is `p`-adically complete and
  `p`-torsion-free by the weak regularity of `(p, ξ)`, so is `Dₙ`
  (`TauCeti.periodPDEnvelope.isAdicComplete_of_pow_eq_zero`).
* Hence the reduction `D → Dₙ` extends to `D̂`, and composing with `Aₙ[1/p] → A[1/p] ⧸ J ^ n`
  gives maps `D̂ → A[1/p] ⧸ J ^ n` that are compatible in `n`. Their limit is the map.

For a ring homomorphism `f : A → B` killing `ξ` into a `p`-adically complete and `p`-torsion-free
ring `B`, and an extension `γ : A[1/p] → B[1/p]` of `f` killing `J`, the first projection of the
map, followed by `γ`, is the augmentation `D̂ → B` of `f`
(`TauCeti.periodPDEnvelopeCompletion.quotientLift_evalOneₐ_toAdicCompletion`). For Fontaine's
data this says that `θ_dR` restricts to `θ_cris` on `A_cris`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §2.3.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory*, §9.1.
-/

public section

open Ideal Nat RingTheory.Sequence

namespace TauCeti

namespace periodPDEnvelope

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Algebra ℤ_[p] A] {ξ : A}

/-- **The envelope of a nilpotent element is complete.** If `A` is `p`-adically complete and
`p`-torsion-free and `ξ` is nilpotent, the envelope of `ξ` is `p`-adically complete: for
`ξ ^ n = 0` it lies between `A` and `(n !)⁻¹ A`. -/
theorem isAdicComplete_of_pow_eq_zero [IsAdicComplete (span {(p : A)}) A]
    (hp : IsSMulRegular A (p : A)) {n : ℕ} (hξ : ξ ^ n = 0) :
    IsAdicComplete (span {(p : periodPDEnvelope p A ξ)}) (periodPDEnvelope p A ξ) := by
  obtain ⟨k, c, hc⟩ := PadicInt.exists_natCast_dvd_natCast_pow (p := p) (R := A)
    (factorial_ne_zero n)
  have hk : span {(p : A)} ^ k • (⊤ : Submodule A (periodPDEnvelope p A ξ)) ≤
      LinearMap.range (Algebra.linearMap A (periodPDEnvelope p A ξ)) := by
    rw [span_singleton_pow, Submodule.ideal_span_singleton_smul]
    intro y hy
    obtain ⟨x, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    obtain ⟨b, hb⟩ := exists_factorial_mul_eq_algebraMap p A hξ x
    refine ⟨c * b, ?_⟩
    simp only [Algebra.linearMap_apply, map_mul, Algebra.smul_def, hc, map_natCast, ← hb]
    ring
  have h := LinearMap.isAdicComplete_of_injective_of_pow_smul_top_le_range
    (Algebra.linearMap A (periodPDEnvelope p A ξ)) (algebraMap_injective p A ξ hp) hk
  have hmap : (span {(p : A)}).map (algebraMap A (periodPDEnvelope p A ξ)) =
      span {(p : periodPDEnvelope p A ξ)} := by
    rw [map_span, Set.image_singleton, map_natCast]
  exact { toIsHausdorff := hmap ▸ IsHausdorff.map_algebraMap_iff.mpr h.toIsHausdorff
          toIsPrecomplete := hmap ▸ IsPrecomplete.map_algebraMap_iff.mpr h.toIsPrecomplete }

end periodPDEnvelope

namespace periodPDEnvelopeCompletion

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Algebra ℤ_[p] A] {ξ : A}
  [IsAdicComplete (span {(p : A)}) A]

local notation "E" n => periodPDEnvelope p (A ⧸ span {ξ ^ n}) (Ideal.Quotient.mk (span {ξ ^ n}) ξ)

/-- The envelope of the class of `ξ` in `A ⧸ (ξ ^ n)` is `p`-adically complete. -/
private theorem isAdicComplete_quotient (hreg : IsWeaklyRegular A [(p : A), ξ]) (n : ℕ) :
    IsAdicComplete (span {(p : E n)}) (E n) := by
  have := hreg.isAdicComplete_quotient_span_pow n
  rw [map_natCast] at this
  exact periodPDEnvelope.isAdicComplete_of_pow_eq_zero
    (by simpa using hreg.isSMulRegular_mk_quotient_span_pow n)
    (by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact mem_span_singleton_self _)

/-- The ring map `(A ⧸ (ξ ^ n))[1/p] → A[1/p] ⧸ J ^ n` for an ideal `J` containing `ξ`. -/
private noncomputable def quotientLocalizationMap {J : Ideal (Localization.Away (p : A))}
    (hJ : algebraMap A (Localization.Away (p : A)) ξ ∈ J) (n : ℕ) :
    Localization.Away (p : A ⧸ span {ξ ^ n}) →+* Localization.Away (p : A) ⧸ J ^ n :=
  Localization.awayLift
    (Ideal.Quotient.lift (span {ξ ^ n})
      ((Ideal.Quotient.mk (J ^ n)).comp (algebraMap A (Localization.Away (p : A))))
      fun a ha ↦ by
        obtain ⟨c, rfl⟩ := mem_span_singleton'.mp ha
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
        exact mul_mem_left _ _ (pow_mem_pow hJ n))
    (p : A ⧸ span {ξ ^ n}) (by
      simpa using (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : A))
        (p : A)).map (Ideal.Quotient.mk (J ^ n)))

omit [Fact p.Prime] [Algebra ℤ_[p] A] [IsAdicComplete (span {(p : A)}) A] in
private theorem quotientLocalizationMap_algebraMap {J : Ideal (Localization.Away (p : A))}
    (hJ : algebraMap A (Localization.Away (p : A)) ξ ∈ J) (n : ℕ) (a : A) :
    quotientLocalizationMap hJ n
        (algebraMap (A ⧸ span {ξ ^ n}) _ (Ideal.Quotient.mk _ a)) =
      Ideal.Quotient.mk (J ^ n) (algebraMap A _ a) := by
  simp [quotientLocalizationMap, Localization.awayLift]

omit [Fact p.Prime] [Algebra ℤ_[p] A] [IsAdicComplete (span {(p : A)}) A] in
private theorem quotientLocalizationMap_awayNatCastMap {J : Ideal (Localization.Away (p : A))}
    (hJ : algebraMap A (Localization.Away (p : A)) ξ ∈ J) (n : ℕ)
    (x : Localization.Away (p : A)) :
    quotientLocalizationMap hJ n (Localization.awayNatCastMap p (Ideal.Quotient.mk _) x) =
      Ideal.Quotient.mk (J ^ n) x := by
  have h : (quotientLocalizationMap hJ n).comp
      (Localization.awayNatCastMap p (Ideal.Quotient.mk (span {ξ ^ n}))) =
        Ideal.Quotient.mk (J ^ n) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : A))
    ext a
    simp [Localization.awayNatCastMap_algebraMap, quotientLocalizationMap_algebraMap]
  exact RingHom.congr_fun h x

omit [Fact p.Prime] [Algebra ℤ_[p] A] [IsAdicComplete (span {(p : A)}) A] in
private theorem factorPow_comp_quotientLocalizationMap {J : Ideal (Localization.Away (p : A))}
    (hJ : algebraMap A (Localization.Away (p : A)) ξ ∈ J) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow J hmn).comp (quotientLocalizationMap hJ n) =
      (quotientLocalizationMap hJ m).comp (Localization.awayNatCastMap p
        (Ideal.Quotient.factor (span_singleton_le_span_singleton.mpr (pow_dvd_pow ξ hmn)))) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : A ⧸ span {ξ ^ n}))
  apply Ideal.Quotient.ringHom_ext
  ext a
  simp only [RingHom.comp_apply, Localization.awayNatCastMap_algebraMap, Ideal.Quotient.factor_mk,
    quotientLocalizationMap_algebraMap]

/-- The reduction of the envelope of `ξ` to the envelope of the class of `ξ` in `A ⧸ (ξ ^ n)`. -/
private noncomputable abbrev reduction (n : ℕ) : periodPDEnvelope p A ξ →+* E n :=
  (Ideal.Quotient.mk (span {ξ ^ n})).mapPeriodPDEnvelope (dvd_refl _)

/-- The extension of the reduction to the completed envelope, with values in the envelope of the
class of `ξ` in `A ⧸ (ξ ^ n)`, which is already `p`-adically complete. -/
private noncomputable def toQuotient (hreg : IsWeaklyRegular A [(p : A), ξ]) (n : ℕ) :
    periodPDEnvelopeCompletion p A ξ →+* E n :=
  letI := isAdicComplete_quotient hreg n
  ((AdicCompletion.ofAlgEquiv (span {(p : E n)})).symm : _ →+* E n).comp
    (reduction n).mapPeriodPDEnvelopeCompletion

private theorem toQuotient_algebraMap (hreg : IsWeaklyRegular A [(p : A), ξ]) (n : ℕ)
    (x : periodPDEnvelope p A ξ) :
    toQuotient hreg n (algebraMap _ (periodPDEnvelopeCompletion p A ξ) x) = reduction n x := by
  let := isAdicComplete_quotient hreg n
  rw [toQuotient, RingHom.comp_apply, RingHom.mapPeriodPDEnvelopeCompletion_of,
    AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, RingHom.coe_coe,
    AdicCompletion.ofAlgEquiv_symm_of]

private theorem eq_toQuotient (hreg : IsWeaklyRegular A [(p : A), ξ]) (n : ℕ)
    {g : periodPDEnvelopeCompletion p A ξ →+* E n}
    (hg : ∀ x, g (algebraMap _ (periodPDEnvelopeCompletion p A ξ) x) = reduction n x) :
    g = toQuotient hreg n := by
  let := isAdicComplete_quotient hreg n
  apply AdicCompletion.ringHom_ext (J := span {(p : E n)}) (Submodule.fg_span_singleton _)
  · simp
  · simp
  · exact RingHom.ext fun x ↦ by simp [hg, toQuotient_algebraMap]

/-- The map from the completed envelope to `A[1/p] ⧸ J ^ n`. -/
private noncomputable def levelMap (hreg : IsWeaklyRegular A [(p : A), ξ])
    {J : Ideal (Localization.Away (p : A))}
    (hJ : algebraMap A (Localization.Away (p : A)) ξ ∈ J) (n : ℕ) :
    periodPDEnvelopeCompletion p A ξ →+* Localization.Away (p : A) ⧸ J ^ n :=
  (quotientLocalizationMap hJ n).comp ((E n).val.toRingHom.comp (toQuotient hreg n))

private theorem levelMap_algebraMap (hreg : IsWeaklyRegular A [(p : A), ξ])
    {J : Ideal (Localization.Away (p : A))}
    (hJ : algebraMap A (Localization.Away (p : A)) ξ ∈ J) (n : ℕ) (x : periodPDEnvelope p A ξ) :
    levelMap hreg hJ n (algebraMap _ (periodPDEnvelopeCompletion p A ξ) x) =
      Ideal.Quotient.mk (J ^ n) (x : Localization.Away (p : A)) := by
  simp [levelMap, toQuotient_algebraMap, RingHom.coe_mapPeriodPDEnvelope,
    quotientLocalizationMap_awayNatCastMap]

private theorem factorPow_comp_levelMap (hreg : IsWeaklyRegular A [(p : A), ξ])
    {J : Ideal (Localization.Away (p : A))}
    (hJ : algebraMap A (Localization.Away (p : A)) ξ ∈ J) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow J hmn).comp (levelMap hreg hJ n) = levelMap hreg hJ m := by
  let π : (A ⧸ span {ξ ^ n}) →+* A ⧸ span {ξ ^ m} :=
    Ideal.Quotient.factor (span_singleton_le_span_singleton.mpr (pow_dvd_pow ξ hmn))
  have hπ : Ideal.Quotient.mk (span {ξ ^ m}) ξ ∣ π (Ideal.Quotient.mk (span {ξ ^ n}) ξ) := by
    simp [π]
  -- The reductions modulo `ξ ^ n` and `ξ ^ m` are compatible on the complete envelopes.
  have h1 : (π.mapPeriodPDEnvelope (p := p) hπ).comp (toQuotient hreg n) = toQuotient hreg m := by
    refine eq_toQuotient hreg m fun x ↦ ?_
    rw [RingHom.comp_apply, toQuotient_algebraMap, ← RingHom.comp_apply,
      ← RingHom.mapPeriodPDEnvelope_comp]
    rfl
  refine RingHom.ext fun x ↦ ?_
  have h2 := RingHom.congr_fun (factorPow_comp_quotientLocalizationMap hJ hmn)
    (toQuotient hreg n x : Localization.Away (p : A ⧸ span {ξ ^ n}))
  simp only [RingHom.comp_apply] at h2
  simp only [levelMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Subalgebra.coe_val, h2, ← RingHom.congr_fun h1 x, RingHom.coe_mapPeriodPDEnvelope]
  rfl

variable {J : Ideal (Localization.Away (p : A))}

/-- **The completed principal envelope maps to the `J`-adic completion of `A[1/p]`**, for a
`p`-adically complete `A`, a weakly regular pair `(p, ξ)` and an ideal `J` of `A[1/p]`
containing `ξ`. On the envelope it is the inclusion into `A[1/p]` followed by the completion map
(`TauCeti.periodPDEnvelopeCompletion.toAdicCompletion_algebraMap`). For Fontaine's data this is
the map `A_cris → B_dR⁺`. -/
noncomputable def toAdicCompletion (hreg : IsWeaklyRegular A [(p : A), ξ])
    (hJ : algebraMap A (Localization.Away (p : A)) ξ ∈ J) :
    periodPDEnvelopeCompletion p A ξ →+* AdicCompletion J (Localization.Away (p : A)) :=
  AdicCompletion.liftRingHom J (levelMap hreg hJ) fun hle ↦ factorPow_comp_levelMap hreg hJ hle

private theorem evalₐ_toAdicCompletion (hreg : IsWeaklyRegular A [(p : A), ξ])
    (hJ : algebraMap A (Localization.Away (p : A)) ξ ∈ J) (n : ℕ)
    (x : periodPDEnvelopeCompletion p A ξ) :
    AdicCompletion.evalₐ J n (toAdicCompletion hreg hJ x) = levelMap hreg hJ n x :=
  AdicCompletion.evalₐ_liftRingHom _ _ _ n x

/-- On the envelope, the map to the `J`-adic completion of `A[1/p]` is the inclusion into `A[1/p]`
followed by the completion map. -/
@[simp]
theorem toAdicCompletion_algebraMap (hreg : IsWeaklyRegular A [(p : A), ξ])
    (hJ : algebraMap A (Localization.Away (p : A)) ξ ∈ J) (x : periodPDEnvelope p A ξ) :
    toAdicCompletion hreg hJ (algebraMap _ (periodPDEnvelopeCompletion p A ξ) x) =
      algebraMap (Localization.Away (p : A)) _ (x : Localization.Away (p : A)) :=
  AdicCompletion.ext_evalₐ fun n ↦ by
    rw [evalₐ_toAdicCompletion hreg hJ, levelMap_algebraMap, AdicCompletion.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, AdicCompletion.evalₐ_of]

/-- **Compatibility with augmentations.** Let `f : A → B` kill `ξ`, where `B` is `p`-adically
complete and `p`-torsion-free, and let `γ : A[1/p] → B[1/p]` extend `f` and kill `J`. Then the
projection of the map to `A[1/p] ⧸ J`, followed by `γ`, is the augmentation of the completed
envelope along `f`. For Fontaine's data this says that `θ_dR` restricts to `θ_cris`. -/
theorem quotientLift_evalOneₐ_toAdicCompletion (hreg : IsWeaklyRegular A [(p : A), ξ])
    (hJ : algebraMap A (Localization.Away (p : A)) ξ ∈ J) {B : Type*} [CommRing B]
    [IsAdicComplete (span {(p : B)}) B] (f : A →+* B) (hξ : f ξ = 0) (hp : IsRegular (p : B))
    (γ : Localization.Away (p : A) →+* Localization.Away (p : B))
    (hγ : ∀ a, γ (algebraMap A _ a) = algebraMap B _ (f a)) (hJγ : J ≤ RingHom.ker γ)
    (x : periodPDEnvelopeCompletion p A ξ) :
    Ideal.Quotient.lift J γ hJγ (AdicCompletion.evalOneₐ J (toAdicCompletion hreg hJ x)) =
      algebraMap B _ (f.augmentPeriodPDEnvelopeCompletion hξ hp x) := by
  have hf : span {ξ ^ 1} ≤ RingHom.ker f := by
    rw [pow_one, span_singleton_le_iff_mem, RingHom.mem_ker, hξ]
  let f₁ := Ideal.Quotient.lift (span {ξ ^ 1}) f hf
  have hξ₁ : f₁ (Ideal.Quotient.mk _ ξ) = 0 := hξ
  let κ := f₁.augmentPeriodPDEnvelope hξ₁ hp
  have hη : Ideal.Quotient.mk (span {ξ ^ 1}) ξ ^ 1 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_singleton_self _
  have hdp {n : ℕ} (hn : n ≠ 0) : periodPDEnvelope.dp p _ (Ideal.Quotient.mk _ ξ) n = 0 :=
    periodPDEnvelope.dp_eq_zero_of_pow_eq_zero p _ hη (Nat.one_le_iff_ne_zero.mpr hn)
  -- On the envelope of the class of `ξ` modulo `ξ`, both sides are determined by `f`.
  have hA : ((Ideal.Quotient.lift J γ hJγ).comp ((Ideal.Quotient.factor (by rw [pow_one])).comp
      ((quotientLocalizationMap hJ 1).comp (E 1).val.toRingHom))) =
      (algebraMap B _).comp κ := by
    refine periodPDEnvelope.ringHom_ext' p _ _ (fun a ↦ ?_) fun n ↦ ?_
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      simp only [κ, f₁, RingHom.comp_apply, RingHom.augmentPeriodPDEnvelope_algebraMap,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val, Subalgebra.coe_algebraMap,
        quotientLocalizationMap_algebraMap, Ideal.Quotient.factor_mk]
      exact hγ a
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [periodPDEnvelope.dp_zero]
      · simp [hdp hn]
  -- Composed with the reduction, `κ` is the completed augmentation.
  have hB : κ.comp (toQuotient hreg 1) = f.augmentPeriodPDEnvelopeCompletion hξ hp := by
    refine RingHom.augmentPeriodPDEnvelopeCompletion_unique _ _ _ _ fun d ↦ ?_
    rw [RingHom.comp_apply, toQuotient_algebraMap, ← RingHom.comp_apply]
    congr 1
    refine periodPDEnvelope.ringHom_ext' p A ξ (fun a ↦ ?_) fun n ↦ ?_
    · simp [κ, f₁]
      rfl
    · rw [RingHom.comp_apply, RingHom.mapPeriodPDEnvelope_dp _ _ rfl]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [periodPDEnvelope.dp_zero]
      · rw [RingHom.augmentPeriodPDEnvelope_dp _ _ _ hn,
          RingHom.augmentPeriodPDEnvelope_dp _ _ _ hn]
  rw [← hB, RingHom.comp_apply, ← RingHom.comp_apply (algebraMap B _), ← hA,
    ← AdicCompletion.factorₐ_evalₐ_one, evalₐ_toAdicCompletion hreg hJ]
  rfl

end periodPDEnvelopeCompletion

end TauCeti
