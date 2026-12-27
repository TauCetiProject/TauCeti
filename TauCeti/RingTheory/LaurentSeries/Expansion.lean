/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Expansion
public import TauCeti.RingTheory.LaurentSeries.Rescale
import TauCeti.RingTheory.AdicCompletion.Fracture
import TauCeti.RingTheory.LaurentSeries.Jet

/-!
# Laurent expansion along a split principal ideal

Let a nonzerodivisor `t` generate the kernel of an algebra retraction to `R`.
Completing at `t` and then inverting it gives the Laurent series algebra over `R`.
Laurent expansion detects membership in the original algebra and bounds on pole orders,
even when the algebra is not separated.
-/

public noncomputable section

open scoped LaurentSeries
open PowerSeries

namespace AlgHom

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (ε : A →ₐ[R] R) {t : A} (h : RingHom.ker (ε : A →+* R) = Ideal.span {t})
  (ht : IsLeftRegular t)

-- Use the coefficientwise R-action on Laurent series, as in the target of the equivalence.
attribute [local instance high] HahnSeries.instAlgebra

variable (P : Type*) [CommRing P] [Algebra R P]
  [Algebra (AdicCompletion (Ideal.span {t}) A) P]
  [IsScalarTower R (AdicCompletion (Ideal.span {t}) A) P]
  [IsLocalization.Away (algebraMap A (AdicCompletion (Ideal.span {t}) A) t) P]

/-- Inverting the parameter after completion identifies the result with Laurent series. -/
def puncturedCompletionEquivOfKer (h : RingHom.ker (ε : A →+* R) = Ideal.span {t})
    (ht : IsLeftRegular t) : P ≃ₐ[R] R⸨X⸩ :=
  IsLocalization.algEquivOfAlgEquiv
    (M := Submonoid.powers (algebraMap A (AdicCompletion (Ideal.span {t}) A) t))
    (T := Submonoid.powers (X : R⟦X⟧)) P R⸨X⸩ (ε.completionEquivOfKer h ht) (by
      rw [Submonoid.map_powers, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
        completionEquivOfKer_of, expansionOfKer_parameter])

@[simp]
theorem puncturedCompletionEquivOfKer_algebraMap
    (x : AdicCompletion (Ideal.span {t}) A) :
    ε.puncturedCompletionEquivOfKer P h ht (algebraMap (AdicCompletion (Ideal.span {t}) A) P x) =
      algebraMap R⟦X⟧ R⸨X⸩ (ε.completionEquivOfKer h ht x) :=
  IsLocalization.algEquivOfAlgEquiv_eq _ x

/-- The inverse equivalence sends a power series to the image of the corresponding
element of the completion. -/
@[simp]
theorem puncturedCompletionEquivOfKer_symm_coe (g : R⟦X⟧) :
    (ε.puncturedCompletionEquivOfKer P h ht).symm (g : R⸨X⸩) =
      algebraMap (AdicCompletion (Ideal.span {t}) A) P ((ε.completionEquivOfKer h ht).symm g) := by
  rw [AlgEquiv.symm_apply_eq, puncturedCompletionEquivOfKer_algebraMap,
    AlgEquiv.apply_symm_apply, LaurentSeries.coe_algebraMap]

/-- The Laurent monomial of degree one corresponds to the original parameter.
This is the simp normal form of the image of the power series variable. -/
@[simp]
theorem puncturedCompletionEquivOfKer_symm_single_one :
    (ε.puncturedCompletionEquivOfKer P h ht).symm (HahnSeries.single 1 1) =
      algebraMap (AdicCompletion (Ideal.span {t}) A) P (AdicCompletion.of _ _ t) := by
  rw [← HahnSeries.ofPowerSeries_X, puncturedCompletionEquivOfKer_symm_coe,
    completionEquivOfKer_symm_X]

variable (L : Type*) [CommRing L] [Algebra A L] [IsLocalization.Away t L]

/-- Laurent expansion of an element with poles allowed along the section. -/
def laurentExpansionOfKer (h : RingHom.ker (ε : A →+* R) = Ideal.span {t})
    (ht : IsLeftRegular t) : L →+* R⸨X⸩ :=
  IsLocalization.Away.lift t
    (g := (algebraMap R⟦X⟧ R⸨X⸩).comp (ε.expansionOfKer h ht).toRingHom) (by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, coe_toRingHom, expansionOfKer_parameter]
      exact IsLocalization.Away.algebraMap_isUnit X)

@[simp]
theorem laurentExpansionOfKer_algebraMap (x : A) :
    ε.laurentExpansionOfKer L h ht (algebraMap A L x) =
      algebraMap R⟦X⟧ R⸨X⸩ (ε.expansionOfKer h ht x) :=
  IsLocalization.Away.lift_eq t _ x

/-- Localizing the completion map and then using Laurent coordinates gives the
same expansion as first expanding elements of the original ring and then localizing. -/
@[simp]
theorem puncturedCompletionEquivOfKer_awayMap (z : L) :
    ε.puncturedCompletionEquivOfKer P h ht
      (IsLocalization.Away.map L P (algebraMap A (AdicCompletion (Ideal.span {t}) A)) t z) =
      ε.laurentExpansionOfKer L h ht z := by
  suffices (ε.puncturedCompletionEquivOfKer P h ht).toRingEquiv.toRingHom.comp
      (IsLocalization.Away.map L P (algebraMap A (AdicCompletion (Ideal.span {t}) A)) t) =
        ε.laurentExpansionOfKer L h ht from DFunLike.congr_fun this z
  apply IsLocalization.ringHom_ext (Submonoid.powers t)
  ext a : 1
  rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.map_eq,
    AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
    RingHom.comp_apply, laurentExpansionOfKer_algebraMap]
  exact (ε.puncturedCompletionEquivOfKer_algebraMap h ht P
    (AdicCompletion.of (Ideal.span {t}) A a)).trans
      (congrArg (algebraMap R⟦X⟧ R⸨X⸩) (ε.completionEquivOfKer_of h ht a))

@[simp]
theorem puncturedCompletionEquivOfKer_symm_laurentExpansionOfKer (z : L) :
    (ε.puncturedCompletionEquivOfKer P h ht).symm (ε.laurentExpansionOfKer L h ht z) =
      IsLocalization.Away.map L P (algebraMap A (AdicCompletion (Ideal.span {t}) A)) t z :=
  by rw [← puncturedCompletionEquivOfKer_awayMap (P := P), AlgEquiv.symm_apply_apply]

/-- An element of the localization has Laurent expansion equal to a power series `g`
if and only if it comes from a unique element of `A` with expansion `g`. -/
theorem laurentExpansionOfKer_eq_algebraMap_iff (z : L) (g : R⟦X⟧) :
    ε.laurentExpansionOfKer L h ht z = algebraMap R⟦X⟧ R⸨X⸩ g ↔
      ∃! a : A, algebraMap A L a = z ∧ ε.expansionOfKer h ht a = g := by
  constructor
  · intro hz
    let C := AdicCompletion (Ideal.span {t}) A
    let Q := Localization.Away (algebraMap A C t)
    let : Algebra L Q := (IsLocalization.Away.map L Q (algebraMap A C) t).toAlgebra
    have : IsScalarTower A L Q := IsScalarTower.of_algebraMap_eq fun a ↦ by
      rw [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map_eq,
        IsScalarTower.algebraMap_apply A C Q]
    have sq := (isLeftRegular_iff_isRegular.mp ht).glueingPair_adicCompletion.exactSquare L Q
    have he (x : A) : algebraMap A C x = (ε.completionEquivOfKer h ht).symm g ↔
        ε.expansionOfKer h ht x = g := by
      rw [AlgEquiv.eq_symm_apply, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
        completionEquivOfKer_of]
    obtain ⟨a, ha, haz⟩ := (sq.exists_algebraMap_eq_iff
      ((ε.completionEquivOfKer h ht).symm g) z).mpr (by
        apply (ε.puncturedCompletionEquivOfKer Q h ht).injective
        rw [puncturedCompletionEquivOfKer_algebraMap, AlgEquiv.apply_symm_apply,
          ← hz, RingHom.algebraMap_toAlgebra, puncturedCompletionEquivOfKer_awayMap])
    exact ⟨a, ⟨haz, (he a).mp ha⟩, fun y hy ↦ sq.injective
      (Prod.ext (((he y).mpr hy.2).trans ha.symm) (hy.1.trans haz.symm))⟩
  · rintro ⟨a, ⟨rfl, rfl⟩, -⟩
    exact ε.laurentExpansionOfKer_algebraMap h ht L a

/-- The comparison from the punctured ring to the punctured completion is faithful
exactly when the original ring is separated in the parameter-adic topology. -/
theorem laurentExpansionOfKer_injective_iff :
    Function.Injective (ε.laurentExpansionOfKer L h ht) ↔ IsHausdorff (Ideal.span {t}) A := by
  have hi := (IsLocalization.Away.injective_iff_isRegular (S := L) t).mpr
    (isLeftRegular_iff_isRegular.mp ht)
  have hj : Function.Injective (algebraMap R⟦X⟧ R⸨X⸩) := HahnSeries.ofPowerSeries_injective
  rw [← ε.expansionOfKer_injective_iff h ht,
    IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers t)]
  simp only [laurentExpansionOfKer_algebraMap, hi.eq_iff, hj.eq_iff]
  exact ⟨fun H x y ↦ (H x y).mpr, fun H x y ↦ ⟨congrArg _, fun e ↦ H e⟩⟩

/-- Clearing a power of the parameter multiplies the Laurent expansion by the
corresponding monomial, giving the power series expansion of the numerator. -/
theorem ofPowerSeries_expansionOfKer_eq_single_mul_laurentExpansionOfKer
    {z : L} {n : ℕ} {a : A} (ha : z * algebraMap A L t ^ n = algebraMap A L a) :
    HahnSeries.ofPowerSeries ℤ R (ε.expansionOfKer h ht a) =
      HahnSeries.single (n : ℤ) 1 * ε.laurentExpansionOfKer L h ht z := by
  have he := congrArg (ε.laurentExpansionOfKer L h ht) ha.symm
  rw [map_mul, map_pow, laurentExpansionOfKer_algebraMap, laurentExpansionOfKer_algebraMap,
    expansionOfKer_parameter, ← map_pow, LaurentSeries.coe_algebraMap,
    HahnSeries.ofPowerSeries_X_pow, mul_comm] at he
  exact he

/-- For a fraction with denominator `t ^ n`, a lower bound on the Laurent order is
a divisibility test on the numerator. The zero expansion has order `⊤`. -/
theorem le_orderTop_laurentExpansionOfKer_iff {z : L} {n : ℕ} {a : A}
    (ha : z * algebraMap A L t ^ n = algebraMap A L a) (k : ℤ) :
    (k : WithTop ℤ) ≤ (ε.laurentExpansionOfKer L h ht z).orderTop ↔ t ^ (k + n).toNat ∣ a := by
  have he := ε.ofPowerSeries_expansionOfKer_eq_single_mul_laurentExpansionOfKer h ht L ha
  rw [TauCeti.LaurentSeries.le_orderTop_iff_jet_eq_zero he, PowerSeries.jet_eq_zero_iff,
    X_pow_dvd_expansionOfKer_iff]

/-- Laurent expansion commutes with simultaneous coefficient change and scaling of the
parameter by a unit. The map on the localizations need only extend the given ring map. -/
theorem laurentExpansionOfKer_apply_eq_rescale_mapRingHom
    {S B M : Type*} [CommRing S] [CommRing B] [Algebra S B] [CommRing M] [Algebra B M]
    (δ : B →ₐ[S] S) {u : B} [IsLocalization.Away u M]
    (h' : RingHom.ker (δ : B →+* S) = Ideal.span {u}) (hu : IsLeftRegular u)
    (φ : R →+* S) (f : A →+* B) (hc : f.comp (algebraMap R A) = (algebraMap S B).comp φ)
    (q : Sˣ) (hf : f t = algebraMap S B q * u)
    (F : L →+* M) (hF : F.comp (algebraMap A L) = (algebraMap B M).comp f) (z : L) :
    δ.laurentExpansionOfKer M h' hu (F z) =
      TauCeti.LaurentSeries.rescale q
        (HahnSeries.mapRingHom φ (ε.laurentExpansionOfKer L h ht z)) := by
  suffices (δ.laurentExpansionOfKer M h' hu).comp F =
      (TauCeti.LaurentSeries.rescale q).toRingEquiv.toRingHom.comp
        ((HahnSeries.mapRingHom φ).comp (ε.laurentExpansionOfKer L h ht)) from
    DFunLike.congr_fun this z
  apply IsLocalization.ringHom_ext (Submonoid.powers t)
  rw [RingHom.comp_assoc, hF]
  ext x : 1
  simp only [RingHom.comp_apply, laurentExpansionOfKer_algebraMap, LaurentSeries.coe_algebraMap,
    HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries]
  rw [ε.expansionOfKer_apply_eq_rescale_map h ht δ h' hu φ f hc q hf]
  exact (TauCeti.LaurentSeries.rescale_coe q _).symm

end AlgHom
