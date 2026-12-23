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

/-!
# Formal curves in local algebras and their derivatives

Let `A` be a local algebra over a field `k`, with maximal ideal `𝔪`. A `k`-algebra homomorphism
`φ : A → k⟦X⟧` is a formal curve through the closed point of `Spec A`: it is automatically local,
so it takes `𝔪` into `(X)`, and `a ↦ coeff 1 (φ a)` is a `k`-linear functional on `𝔪 ⧸ 𝔪 ^ 2`,
the derivative `φ.curveDerivative` of the curve.

When `k` is the residue field of `A`, every functional `v` on `𝔪 ⧸ 𝔪 ^ 2` comes from a
`k`-algebra homomorphism `A → k[ε]`. If `A` is moreover formally smooth over `k`, this first-order
curve lifts to a formal one, because `k⟦X⟧` is complete for the ideal `(X ^ 2)`; so every tangent
vector is the derivative of a formal curve. This fails for singular `A`: elements of `𝔪` that are
nilpotent are killed by every derivative of a formal curve.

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
instance isLocalHom_powerSeries {R A : Type*} [CommRing R] [Nontrivial R] [CommRing A]
    [IsLocalRing A] [Algebra R A] (φ : A →ₐ[R] R⟦X⟧) : IsLocalHom φ := by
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

/-- If `k` is the residue field of `A`, reduction modulo `𝔪` is an augmentation `ρ : A → k` with
kernel `𝔪`. -/
private theorem exists_augmentation (hk : Function.Surjective (algebraMap k (ResidueField A))) :
    ∃ ρ : A →ₐ[k] k, ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A := by
  let e : k ≃ₐ[k] ResidueField A := .ofBijective (Algebra.ofId k (ResidueField A))
    ⟨(algebraMap k (ResidueField A)).injective, hk⟩
  refine ⟨e.symm.toAlgHom.comp (IsScalarTower.toAlgHom k A (ResidueField A)), fun a ↦ ?_⟩
  rw [← residue_eq_zero_iff, ← ResidueField.algebraMap_eq]
  simp

/-- **Tangent vectors are first-order curves.** Let `A` be a local algebra over a field `k` with
residue field `k`. Every functional `v` on `𝔪 ⧸ 𝔪 ^ 2` is the `ε`-part, on `𝔪`, of a `k`-algebra
homomorphism `A → k[ε]`. -/
theorem IsLocalRing.exists_algHom_dualNumber_eq_inr
    (hk : Function.Surjective (algebraMap k (ResidueField A)))
    (v : Module.Dual k (CotangentSpace A)) :
    ∃ φ : A →ₐ[k] DualNumber k, ∀ a : maximalIdeal A,
      φ a = TrivSqZeroExt.inr (v ((maximalIdeal A).toCotangent a)) := by
  obtain ⟨ρ, hρ⟩ := exists_augmentation hk
  -- `d a = v [a - ρ a]` is a derivation over `ρ` extending `v`.
  let e : (RingHom.ker (ρ : A →+* k)).Cotangent →ₗ[k] CotangentSpace A :=
    Ideal.mapCotangent _ _ (AlgHom.id k A) fun a ha ↦ (hρ a).mp ha
  let d : A →ₗ[k] k := v ∘ₗ e ∘ₗ ρ.kerCotangentMap
  have hmul (a b : A) : d (a * b) = ρ a * d b + ρ b * d a := by
    simp only [d, LinearMap.comp_apply, AlgHom.kerCotangentMap_mul, map_add, map_smul, smul_eq_mul]
  have h1 : d 1 = 0 := by simpa using hmul 1 1
  have hd (a : maximalIdeal A) : d a = v ((maximalIdeal A).toCotangent a) :=
    congrArg (v ∘ₗ e) (ρ.kerCotangentMap_coe ⟨a, (hρ a).mpr a.property⟩)
  refine ⟨.ofLinearMap ((TrivSqZeroExt.inlAlgHom k k k).toLinearMap ∘ₗ ρ.toLinearMap +
    TrivSqZeroExt.inrHom k k ∘ₗ d) ?_ fun a b ↦ ?_, fun a ↦ ?_⟩
  · ext <;> simp [h1]
  · ext <;> simp [hmul, mul_comm (d a)]
  · ext <;> simp [(hρ a).mpr a.property, hd]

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
