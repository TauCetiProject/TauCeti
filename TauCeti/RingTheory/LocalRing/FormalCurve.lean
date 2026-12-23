/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.Ideal.Cotangent.LocalRing
import TauCeti.RingTheory.Ideal.Cotangent.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Smooth.AdicCompletion
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import TauCeti.RingTheory.LocalRing.Retraction

/-!
# Formal curves in local algebras and their derivatives

Let `A` be a local algebra over a field `k`, with maximal ideal `𝔪`. A `k`-algebra homomorphism
`φ : A → k⟦X⟧` is a formal curve through the closed point of `Spec A`: it is automatically local,
so it takes `𝔪` into `(X)`, and `a ↦ coeff 1 (φ a)` is a `k`-linear functional on `𝔪 ⧸ 𝔪 ^ 2`,
the derivative `φ.curveDerivative` of the curve.

When `k` is the residue field of `A`, every functional `v` on `𝔪 ⧸ 𝔪 ^ 2` comes from a
`k`-algebra homomorphism `A → k[ε]`. If `A` is moreover formally smooth over `k`, this first-order
curve lifts to a formal one, because `k⟦X⟧` is complete for the ideal `(X ^ 2)`; so every tangent
vector is the derivative of a formal curve. This can fail when `A` is not formally smooth: the class
of a nilpotent element of `𝔪` is killed by every derivative of a formal curve, so if such a class is
not zero, some tangent vector is not the derivative of a formal curve.

## Main declarations

* `AlgHom.isLocalHom_powerSeries`: a `k`-algebra homomorphism `A → k⟦X⟧` is local.
* `AlgHom.curveDerivative`: the derivative of a formal curve, as a functional on `𝔪 ⧸ 𝔪 ^ 2`.
* `AlgHom.curveDerivative_comp`: the chain rule.
* `IsLocalRing.exists_algHom_dualNumber_eq_inr`: tangent vectors are first-order curves.
* `Algebra.FormallySmooth.exists_curveDerivative_eq`: for `A` formally smooth with residue field
  `k`, every functional on `𝔪 ⧸ 𝔪 ^ 2` is the derivative of a formal curve.
-/

public section

open IsLocalRing PowerSeries

namespace AlgHom

/-- An `R`-algebra homomorphism from a local `R`-algebra to `R⟦X⟧` is local, since the constant
coefficient makes it a surjection onto `R`. -/
instance isLocalHom_powerSeries {R A : Type*} [CommRing R] [CommRing A]
    [IsLocalRing A] [Algebra R A] (φ : A →ₐ[R] R⟦X⟧) : IsLocalHom φ := by
  have : Nontrivial R := (algebraMap R A).domain_nontrivial
  have : IsLocalHom ((constantCoeff (R := R)).comp (φ : A →+* R⟦X⟧)) :=
    .of_surjective _ fun c ↦ ⟨algebraMap R A c, by simp⟩
  have := isLocalHom_of_comp (φ : A →+* R⟦X⟧) (constantCoeff (R := R))
  exact ⟨fun a ha ↦ isUnit_of_map_unit (φ : A →+* R⟦X⟧) a ha⟩

variable {k A B : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]
  [CommRing B] [IsLocalRing B] [Algebra k B]

/-- A formal curve takes the maximal ideal to power series without constant term. -/
theorem constantCoeff_apply_eq_zero_of_mem_maximalIdeal (φ : A →ₐ[k] k⟦X⟧) {a : A}
    (ha : a ∈ maximalIdeal A) : constantCoeff (φ a) = 0 := by
  by_contra h
  exact ha (isUnit_of_map_unit φ a (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)))

/-- The derivative at the closed point of a formal curve `φ : A → k⟦X⟧`: the functional on
`𝔪 ⧸ 𝔪 ^ 2` taking the class of `a` to the linear coefficient of `φ a`. -/
noncomputable def curveDerivative (φ : A →ₐ[k] k⟦X⟧) : Module.Dual k (CotangentSpace A) :=
  Ideal.Cotangent.lift
    (((coeff (R := k) 1).comp φ.toLinearMap).comp
      ((maximalIdeal A).subtype.restrictScalars k)) fun x y ↦ by
    simp [coeff_one_mul, φ.constantCoeff_apply_eq_zero_of_mem_maximalIdeal x.property,
      φ.constantCoeff_apply_eq_zero_of_mem_maximalIdeal y.property]

/-- The derivative of `φ` takes the class of `a` to the linear coefficient of `φ a`. -/
@[simp]
theorem curveDerivative_toCotangent (φ : A →ₐ[k] k⟦X⟧) (a : maximalIdeal A) :
    φ.curveDerivative ((maximalIdeal A).toCotangent a) = coeff 1 (φ a) := by
  simp [curveDerivative]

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

end AlgHom

variable {k A : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]

/-- **Tangent vectors are first-order curves.** Let `A` be a local algebra over a field `k` with
residue field `k`. Every functional `v` on `𝔪 ⧸ 𝔪 ^ 2` is the `ε`-part, on `𝔪`, of a `k`-algebra
homomorphism `A → k[ε]`. -/
theorem IsLocalRing.exists_algHom_dualNumber_eq_inr
    (hk : Function.Surjective (algebraMap k (ResidueField A)))
    (v : Module.Dual k (CotangentSpace A)) :
    ∃ φ : A →ₐ[k] DualNumber k, ∀ a : maximalIdeal A,
      φ a = TrivSqZeroExt.inr (v ((maximalIdeal A).toCotangent a)) := by
  obtain ⟨ρ, hρ⟩ := exists_algHom_ker_eq_maximalIdeal hk
  let e : (RingHom.ker (ρ : A →+* k)).Cotangent →ₗ[k] CotangentSpace A :=
    Ideal.mapCotangent _ _ (AlgHom.id k A) hρ.le
  -- `v` as a functional on `ker ρ`, semilinear because `A` acts on cotangent vectors through `ρ`.
  let l : RingHom.ker (ρ : A →+* k) →ₛₗ[(ρ : A →+* k)] k :=
    { toFun a := v (e (Ideal.toCotangent _ a))
      map_add' a b := by simp only [map_add]
      map_smul' a b := by
        rw [map_smul, ρ.smul_cotangent_ker, map_smul, map_smul, RingHom.coe_coe] }
  have ho : (Algebra.ofId k k).comp ρ = ρ := AlgHom.ext fun _ ↦ rfl
  refine ⟨TauCeti.tangentDualLift ho l, fun a ↦ ?_⟩
  have ha : (a : A) ∈ RingHom.ker (ρ : A →+* k) := hρ.ge a.property
  have hl : l ⟨a, ha⟩ = v ((maximalIdeal A).toCotangent a) := by
    simp only [l, LinearMap.coe_mk, AddHom.coe_mk]
    exact congrArg v ((Ideal.mapCotangent_toCotangent _ _ (AlgHom.id k A) hρ.le ⟨a, ha⟩).trans
      (congrArg _ (Subtype.ext (AlgHom.id_apply (R := k) (a : A)))))
  ext
  · rw [TauCeti.tangentDualLift_fst, TrivSqZeroExt.fst_inr]
    exact RingHom.mem_ker.mp ha
  · rw [TauCeti.tangentDualLift_snd_of_mem_ker ho l ha, hl, TrivSqZeroExt.snd_inr]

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
  have hX : (Ideal.Quotient.mk I X) * Ideal.Quotient.mk I X = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← pow_two]
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self X) 2
  -- Identify `k[ε]` with `k⟦X⟧ ⧸ (X ^ 2)` and lift along the completion.
  let j : DualNumber k →ₐ[k] k⟦X⟧ ⧸ I :=
    DualNumber.lift ⟨(Algebra.ofId k _, Ideal.Quotient.mk I X), hX, fun _ ↦ .all _ _⟩
  obtain ⟨φ, hφ⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (j.comp φ₁)
  refine ⟨φ, LinearMap.ext fun w ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (maximalIdeal A).toCotangent_surjective w
  set c := v ((maximalIdeal A).toCotangent a)
  have h : Ideal.Quotient.mk I (φ a) = Ideal.Quotient.mk I (C c * X) := by
    refine (congr($hφ a)).trans ?_
    rw [AlgHom.comp_apply, hφ₁, map_mul, DualNumber.lift_apply_apply]
    simp [c, Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap]
  rw [Ideal.Quotient.eq, show I = Ideal.span {X ^ 2} from Ideal.span_singleton_pow X 2,
    Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  simpa [sub_eq_zero] using h 1 one_lt_two
