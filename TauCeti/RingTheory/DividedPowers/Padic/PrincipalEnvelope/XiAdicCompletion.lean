/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.CompletedAugmentation
public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Map
public import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.BoundedQuotient
import TauCeti.RingTheory.AdicCompletion.Localization.Subalgebra
import TauCeti.RingTheory.AdicCompletion.Quotient
import TauCeti.RingTheory.Localization.Away.Basic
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

Accordingly, modulo `J ^ n` the image of a `p`-adically convergent series of envelope elements
whose terms eventually lie in `ξ ^ n A[1/p]` is a finite partial sum
(`TauCeti.periodPDEnvelopeCompletion.evalₐ_toAdicCompletion_of_hasSum`). This computes the
image of the crystalline logarithm in `B_dR⁺`.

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
  exact hmap ▸ (IsAdicComplete.map_algebraMap_iff _ _).mpr h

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
  AdicCompletion.liftOfComplete (reduction n) (Ideal.map_span_natCast _ p).le

private theorem toQuotient_algebraMap (hreg : IsWeaklyRegular A [(p : A), ξ]) (n : ℕ)
    (x : periodPDEnvelope p A ξ) :
    toQuotient hreg n (algebraMap _ (periodPDEnvelopeCompletion p A ξ) x) = reduction n x := by
  let := isAdicComplete_quotient hreg n
  rw [toQuotient, AdicCompletion.liftOfComplete_algebraMap]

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
    let := isAdicComplete_quotient hreg m
    conv_rhs => rw [toQuotient]
    refine AdicCompletion.liftOfComplete_unique (Submodule.fg_span_singleton _) _ _
      ((Ideal.map_span_natCast _ p).le.trans Ideal.span_natCast_le_comap)
      (periodPDEnvelope.ringHom_ext' p A ξ (fun a ↦ ?_) fun k ↦ ?_)
    · simp [toQuotient_algebraMap, π]
    · simp only [RingHom.comp_apply, toQuotient_algebraMap]
      rw [RingHom.mapPeriodPDEnvelope_dp _ _ rfl,
        RingHom.mapPeriodPDEnvelope_dp _ _ (Ideal.Quotient.factor_mk _ ξ),
        RingHom.mapPeriodPDEnvelope_dp _ _ rfl]
  refine RingHom.ext fun x ↦ ?_
  have h2 := RingHom.congr_fun (factorPow_comp_quotientLocalizationMap hJ hmn)
    (toQuotient hreg n x : Localization.Away (p : A ⧸ span {ξ ^ n}))
  simp only [RingHom.comp_apply] at h2
  simp only [levelMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Subalgebra.coe_val, h2, ← RingHom.congr_fun h1 x, RingHom.coe_mapPeriodPDEnvelope, π]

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
    simp [evalₐ_toAdicCompletion, levelMap_algebraMap]

/-- If the new generator divides the old one, the comparison commutes with every
map of completed envelopes fixing the base ring. -/
theorem toAdicCompletion_comp {η : A} (hreg : IsWeaklyRegular A [(p : A), ξ])
    (hreg' : IsWeaklyRegular A [(p : A), η]) (hd : η ∣ ξ)
    (hJ : algebraMap A (Localization.Away (p : A)) ξ ∈ J)
    (hJ' : algebraMap A (Localization.Away (p : A)) η ∈ J)
    (g : periodPDEnvelopeCompletion p A ξ →ₐ[A] periodPDEnvelopeCompletion p A η) :
    (toAdicCompletion hreg' hJ').comp g.toRingHom = toAdicCompletion hreg hJ := by
  refine RingHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  let π : (A ⧸ span {ξ ^ n}) →+* A ⧸ span {η ^ n} :=
    Ideal.Quotient.factor (span_singleton_le_span_singleton.mpr (pow_dvd_pow_of_dvd hd n))
  have hπ : Ideal.Quotient.mk (span {η ^ n}) η ∣ π (Ideal.Quotient.mk (span {ξ ^ n}) ξ) := by
    simpa [π] using map_dvd (Ideal.Quotient.mk (span {η ^ n})) hd
  have h₁ : (π.mapPeriodPDEnvelope (p := p) hπ).comp (toQuotient hreg n) =
      (toQuotient hreg' n).comp g.toRingHom := by
    have := isAdicComplete_quotient hreg' n
    apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway (periodPDEnvelope p A ξ)
      p (Subalgebra.isSMulRegular_natCast_localizationAway p _)
    intro a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    rw [IsScalarTower.algebraMap_apply A (periodPDEnvelope p A ξ)
        (periodPDEnvelopeCompletion p A ξ),
      IsScalarTower.algebraMap_apply A (periodPDEnvelope p A η) (periodPDEnvelopeCompletion p A η)]
    simp [toQuotient_algebraMap, π]
  have h₂ : (quotientLocalizationMap hJ' n).comp (Localization.awayNatCastMap p π) =
      quotientLocalizationMap hJ n := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : A ⧸ span {ξ ^ n}))
    apply Ideal.Quotient.ringHom_ext
    ext a
    simp only [RingHom.comp_apply, Localization.awayNatCastMap_algebraMap, π,
      Ideal.Quotient.factor_mk, quotientLocalizationMap_algebraMap]
  rw [RingHom.comp_apply, evalₐ_toAdicCompletion, evalₐ_toAdicCompletion]
  have h := RingHom.congr_fun h₁ x
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  simp only [levelMap, RingHom.comp_apply, ← h, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Subalgebra.coe_val, RingHom.coe_mapPeriodPDEnvelope]
  exact RingHom.congr_fun h₂ _

omit [IsAdicComplete (span {(p : A)}) A] in
/-- Reduction modulo `ξ ^ n` kills the envelope elements lying in `ξ ^ n A[1/p]`. -/
private theorem reduction_eq_zero {n : ℕ} {d : periodPDEnvelope p A ξ}
    (hd : (d : Localization.Away (p : A)) ∈
      span {algebraMap A (Localization.Away (p : A)) ξ ^ n}) :
    reduction n d = 0 := by
  obtain ⟨c, hc⟩ := mem_span_singleton'.mp hd
  have hξ : Ideal.Quotient.mk (span {ξ ^ n}) ξ ^ n = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_singleton_self _
  apply Subtype.ext
  rw [RingHom.coe_mapPeriodPDEnvelope, ← hc, map_mul, map_pow,
    Localization.awayNatCastMap_algebraMap, ← map_pow, hξ]
  simp

/-- The reduction modulo `ξ ^ n` of the tail of a `p`-adically convergent sum vanishes once its
terms lie in `ξ ^ n A[1/p]`: the tail is `p`-adically small, and its terms are killed. -/
private theorem toQuotient_sub_sum_eq_zero (hreg : IsWeaklyRegular A [(p : A), ξ])
    {d : ℕ → periodPDEnvelope p A ξ} {s : periodPDEnvelopeCompletion p A ξ}
    (hs : HasSum (fun m ↦ algebraMap _ (periodPDEnvelopeCompletion p A ξ) (d m)) s) {n M : ℕ}
    (hd : ∀ m, M ≤ m → (d m : Localization.Away (p : A)) ∈
      span {algebraMap A (Localization.Away (p : A)) ξ ^ n}) :
    toQuotient hreg n
      (s - algebraMap _ (periodPDEnvelopeCompletion p A ξ) (∑ m ∈ Finset.range M, d m)) = 0 := by
  let := isAdicComplete_quotient hreg n
  refine IsHausdorff.haus (I := span {(p : E n)}) inferInstance _ fun k ↦ ?_
  have hopen : ((span {(p : periodPDEnvelopeCompletion p A ξ)} ^ k : Ideal _) : Set _) ∈
      nhds (0 : periodPDEnvelopeCompletion p A ξ) :=
    (isAdic p A ξ).hasBasis_nhds_zero.mem_of_mem trivial
  have hlim : Filter.Tendsto (fun N ↦ s - ∑ m ∈ Finset.range N,
      algebraMap _ (periodPDEnvelopeCompletion p A ξ) (d m)) Filter.atTop (nhds 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := s)).sub hs.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim hopen)
  obtain ⟨y, hy⟩ := mem_span_singleton'.mp
    (span_singleton_pow (p : periodPDEnvelopeCompletion p A ξ) k ▸ hN (max M N) (le_max_right M N))
  have hsplit : s - algebraMap _ (periodPDEnvelopeCompletion p A ξ) (∑ m ∈ Finset.range M, d m) =
      y * (p : periodPDEnvelopeCompletion p A ξ) ^ k +
        algebraMap _ _ (∑ m ∈ Finset.range (max M N), d m - ∑ m ∈ Finset.range M, d m) := by
    dsimp only at hy
    rw [hy, map_sub, map_sum, map_sum]
    abel
  have hzero : reduction n (∑ m ∈ Finset.range (max M N), d m -
      ∑ m ∈ Finset.range M, d m) = 0 := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_left M N), add_sub_cancel_left, map_sum]
    exact Finset.sum_eq_zero fun m hm ↦ reduction_eq_zero (hd m (Finset.mem_Ico.mp hm).1)
  simp only [SModEq.zero, smul_eq_mul, mul_top, hsplit, map_add, toQuotient_algebraMap, hzero,
    add_zero, map_mul, map_pow, map_natCast, span_singleton_pow]
  exact mul_mem_left _ _ (mem_span_singleton_self _)

/-- **Truncation of convergent series.** If `s` is the `p`-adic sum of the images of `dₘ ∈ D` and
`dₘ ∈ ξ ^ n A[1/p]` for every `m ≥ M`, then modulo `J ^ n` the image of `s` in the `J`-adic
completion of `A[1/p]` is the finite sum `∑ m < M, dₘ`. For instance a divided power series
`∑ aₘ ξ ^ m / m!` is computed modulo `J ^ n` by its terms of degree less than `n`. -/
theorem evalₐ_toAdicCompletion_of_hasSum (hreg : IsWeaklyRegular A [(p : A), ξ])
    (hJ : algebraMap A (Localization.Away (p : A)) ξ ∈ J) {d : ℕ → periodPDEnvelope p A ξ}
    {s : periodPDEnvelopeCompletion p A ξ}
    (hs : HasSum (fun m ↦ algebraMap _ (periodPDEnvelopeCompletion p A ξ) (d m)) s) {n M : ℕ}
    (hd : ∀ m, M ≤ m → (d m : Localization.Away (p : A)) ∈
      span {algebraMap A (Localization.Away (p : A)) ξ ^ n}) :
    AdicCompletion.evalₐ J n (toAdicCompletion hreg hJ s) =
      Ideal.Quotient.mk (J ^ n) (∑ m ∈ Finset.range M, (d m : Localization.Away (p : A))) := by
  let := isAdicComplete_quotient hreg n
  let P := algebraMap _ (periodPDEnvelopeCompletion p A ξ) (∑ m ∈ Finset.range M, d m)
  have htail : toQuotient hreg n (s - P) = 0 := toQuotient_sub_sum_eq_zero hreg hs hd
  have hP : AdicCompletion.evalₐ J n (toAdicCompletion hreg hJ P) =
      Ideal.Quotient.mk (J ^ n) (∑ m ∈ Finset.range M, (d m : Localization.Away (p : A))) := by
    simp [P]
  rw [← sub_add_cancel s P, map_add, map_add, hP, evalₐ_toAdicCompletion]
  simp [levelMap, htail]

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
  have hf : ∀ a ∈ span {ξ ^ 1}, f a = 0 := fun a ha ↦ by
    obtain ⟨c, rfl⟩ := mem_span_singleton'.mp ha
    rw [map_mul, pow_one, hξ, mul_zero]
  let f₁ := Ideal.Quotient.lift (span {ξ ^ 1}) f hf
  have hξ₁ : f₁ (Ideal.Quotient.mk _ ξ) = 0 := by simp only [f₁, Ideal.Quotient.lift_mk, hξ]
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
    · simp only [κ, f₁, RingHom.comp_apply, RingHom.mapPeriodPDEnvelope_algebraMap,
        RingHom.augmentPeriodPDEnvelope_algebraMap, Ideal.Quotient.lift_mk]
    · rw [RingHom.comp_apply, RingHom.mapPeriodPDEnvelope_dp _ _ rfl]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [periodPDEnvelope.dp_zero]
      · rw [RingHom.augmentPeriodPDEnvelope_dp _ _ _ hn,
          RingHom.augmentPeriodPDEnvelope_dp _ _ _ hn]
  rw [← hB, RingHom.comp_apply, ← RingHom.comp_apply (algebraMap B _), ← hA,
    ← AdicCompletion.factorₐ_evalₐ_one, evalₐ_toAdicCompletion hreg hJ]
  simp only [levelMap, RingHom.comp_apply]

end periodPDEnvelopeCompletion

end TauCeti
