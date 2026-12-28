/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.Ideal.Cotangent.LocalRing
public import TauCeti.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Smooth.AdicCompletion
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.Ideal.Quotient.Nilpotent
import TauCeti.RingTheory.LocalRing.Retraction
import TauCeti.RingTheory.MvPowerSeries.Cotangent

/-!
# Formal curves in local algebras and their derivatives

Let `A` be a local algebra over a field `k`, with maximal ideal `𝔪`. A `k`-algebra homomorphism
`φ : A → k⟦X⟧` is a formal curve through the closed point of `Spec A`: it is automatically local
(`AlgHom.isLocalHom_powerSeries`), so it takes `𝔪` into `(X)`, and `a ↦ coeff 1 (φ a)` is a
`k`-linear functional on `𝔪 ⧸ 𝔪 ^ 2`, the derivative `φ.curveDerivative` of the curve.

When `k` is the residue field of `A`, every functional `v` on `𝔪 ⧸ 𝔪 ^ 2` comes from a
`k`-algebra homomorphism `A → k[ε]` (`IsLocalRing.exists_algHom_dualNumber_eq_inr`). If `A` is
moreover formally smooth over `k`, this first-order curve lifts to a formal one, because `k⟦X⟧` is
complete for the ideal `(X ^ 2)`; so every tangent vector is the derivative of a formal curve. This
can fail when `A` is not formally smooth: the class of a nilpotent element of `𝔪` is killed by every
derivative of a formal curve, so if such a class is not zero, some tangent vector is not the
derivative of a formal curve.

## Main declarations

* `AlgHom.curveDerivative`: the derivative of a formal curve, as a functional on `𝔪 ⧸ 𝔪 ^ 2`.
* `AlgHom.curveDerivative_comp`: the chain rule.
* `AlgHom.map_maximalIdeal_of_line`: a formal curve sending generators of `𝔪` to multiples of `X`,
  not all zero, maps `𝔪` onto the maximal ideal of `k⟦X⟧`.
* `Algebra.FormallySmooth.exists_curveDerivative_eq`: for `A` formally smooth with residue field
  `k`, every functional on `𝔪 ⧸ 𝔪 ^ 2` is the derivative of a formal curve.
-/

public section

open IsLocalRing PowerSeries

namespace AlgHom

variable {k A B : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]
  [CommRing B] [IsLocalRing B] [Algebra k B]

/-- A formal curve takes the maximal ideal to power series without constant term. -/
theorem constantCoeff_apply_eq_zero_of_mem_maximalIdeal (φ : A →ₐ[k] k⟦X⟧) {a : A}
    (ha : a ∈ maximalIdeal A) : constantCoeff (φ a) = 0 := by
  simpa using ((constantCoeffAlgHom k).comp φ).mem_maximalIdeal_iff_apply_eq_zero.1 ha

/-- The derivative at the closed point of a formal curve `φ : A → k⟦X⟧`: the functional on
`𝔪 ⧸ 𝔪 ^ 2` taking the class of `a` to the linear coefficient of `φ a`. -/
noncomputable def curveDerivative (φ : A →ₐ[k] k⟦X⟧) : Module.Dual k (CotangentSpace A) :=
  LinearMap.proj () ∘ₗ TauCeti.cotangentCoeff (σ := Unit) (R := k) ∘ₗ
    Ideal.mapCotangent _ (RingHom.ker (MvPowerSeries.constantCoeff (σ := Unit) (R := k))) φ
      fun a ha ↦ by
        rw [Ideal.mem_comap, RingHom.mem_ker, ← PowerSeries.constantCoeff_eq]
        exact φ.constantCoeff_apply_eq_zero_of_mem_maximalIdeal ha

/-- The derivative of `φ` takes the class of `a` to the linear coefficient of `φ a`. -/
@[simp]
theorem curveDerivative_toCotangent (φ : A →ₐ[k] k⟦X⟧) (a : maximalIdeal A) :
    φ.curveDerivative ((maximalIdeal A).toCotangent a) = coeff 1 (φ a) := by
  rw [curveDerivative, LinearMap.comp_apply, LinearMap.comp_apply, Ideal.mapCotangent_toCotangent,
    LinearMap.proj_apply, TauCeti.cotangentCoeff_toCotangent, coeff_def Finsupp.single_eq_same]

/-- **Chain rule.** The derivative of `φ ∘ ψ` is the derivative of `φ` composed with the map
induced by `ψ` on cotangent spaces. -/
theorem curveDerivative_comp (φ : A →ₐ[k] k⟦X⟧) (ψ : B →ₐ[k] A) [IsLocalHom ψ] :
    (φ.comp ψ).curveDerivative = ψ.cotangentSpaceMap.dualMap φ.curveDerivative := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨b, rfl⟩ := (maximalIdeal B).toCotangent_surjective v
  simp

/-- The derivative of a formal curve kills the classes of nilpotent elements. -/
theorem curveDerivative_toCotangent_eq_zero_of_isNilpotent (φ : A →ₐ[k] k⟦X⟧)
    {a : maximalIdeal A} (ha : IsNilpotent (a : A)) :
    φ.curveDerivative ((maximalIdeal A).toCotangent a) = 0 := by
  rw [curveDerivative_toCotangent, (ha.map φ).eq_zero, map_zero]

/-- A formal curve sending generators `x i` of the maximal ideal to multiples `a i * X`, not all
zero, that is, a line through the closed point, maps the maximal ideal onto the maximal ideal of
`k⟦X⟧`. -/
theorem map_maximalIdeal_of_line (φ : A →ₐ[k] k⟦X⟧) {ι : Type*} {x : ι → A}
    (hx : Ideal.span (Set.range x) = maximalIdeal A) {a : ι → k} (ha : a ≠ 0)
    (hφ : ∀ i, φ (x i) = C (a i) * X) :
    (maximalIdeal A).map (φ : A →+* k⟦X⟧) = maximalIdeal k⟦X⟧ := by
  rw [← hx, Ideal.map_span, maximalIdeal_eq_span_X]
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [RingHom.coe_coe, hφ]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    have hu : IsUnit (C (a i)) := (IsUnit.mk0 _ hi).map C
    rw [Ideal.span_singleton_le_iff_mem, ← Ideal.unit_mul_mem_iff_mem _ hu, ← hφ]
    exact Ideal.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩

end AlgHom

variable {k A : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]

/-- **Formally smooth points are curve-spanned, one vector at a time.** Let `A` be a formally
smooth local algebra over a field `k` with residue field `k`. Every functional on `𝔪 ⧸ 𝔪 ^ 2` is
the derivative of a formal curve `A → k⟦X⟧`. -/
theorem Algebra.FormallySmooth.exists_curveDerivative_eq [Algebra.FormallySmooth k A]
    (hk : Function.Surjective (algebraMap k (ResidueField A)))
    (v : Module.Dual k (CotangentSpace A)) :
    ∃ φ : A →ₐ[k] k⟦X⟧, φ.curveDerivative = v := by
  obtain ⟨φ₁, hφ₁⟩ := exists_algHom_dualNumber_eq_inr hk v
  let I : Ideal k⟦X⟧ := Ideal.span {X} ^ 2
  have : IsAdicComplete I k⟦X⟧ := IsAdicComplete.pow two_ne_zero
  have hX : Ideal.Quotient.mk I X * Ideal.Quotient.mk I X = 0 := by
    rw [← pow_two]
    exact Ideal.Quotient.mk_pow_eq_zero_of_mem (Ideal.mem_span_singleton_self X) 2
  -- Identify `k[ε]` with `k⟦X⟧ ⧸ (X ^ 2)` and lift along the completion.
  let j : DualNumber k →ₐ[k] k⟦X⟧ ⧸ I :=
    DualNumber.lift ⟨(Algebra.ofId k _, Ideal.Quotient.mk I X), hX, fun _ ↦ .all _ _⟩
  obtain ⟨φ, hφ⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (j.comp φ₁)
  refine ⟨φ, LinearMap.ext fun w ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (maximalIdeal A).toCotangent_surjective w
  set c := v ((maximalIdeal A).toCotangent a)
  have h : Ideal.Quotient.mk I (φ a) = Ideal.Quotient.mk I (C c * X) := by
    have h := congr($hφ a)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
    rw [h, hφ₁, map_mul, DualNumber.lift_apply_apply]
    simp [c, Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap]
  rw [Ideal.Quotient.eq, show I = Ideal.span {X ^ 2} from Ideal.span_singleton_pow X 2,
    Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  simpa [sub_eq_zero] using h 1 one_lt_two
