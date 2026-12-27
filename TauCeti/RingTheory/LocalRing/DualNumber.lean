/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DualNumber
public import TauCeti.RingTheory.Ideal.Cotangent.LocalRing
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.LocalRing.Retraction

/-!
# The derivative of a homomorphism to the dual numbers

Let `A` be a local algebra over a field `k` and `φ : A → k[ε]` a homomorphism of `k`-algebras. It
takes the maximal ideal `𝔪` of `A` into the ideal of `ε`, so the `ε`-part of `φ` is a `k`-linear
functional on `𝔪 ⧸ 𝔪 ^ 2`, the derivative of `φ`. It vanishes exactly when `φ` has no `ε`-part. If
the residue field of `A` is `k`, every functional on `𝔪 ⧸ 𝔪 ^ 2` is such a derivative
(`IsLocalRing.exists_algHom_dualNumber_eq_inr`).

## Main declarations

* `AlgHom.dualNumberDerivative`: the derivative of a homomorphism `A → k[ε]`.
* `AlgHom.dualNumberDerivative_comp`: the chain rule.
* `AlgHom.dualNumberDerivative_eq_zero_iff`: the derivative vanishes exactly when all `ε`-parts do.
-/

public section

open IsLocalRing

open scoped DualNumber

namespace AlgHom

variable {k A B : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]
  [CommRing B] [IsLocalRing B] [Algebra k B]

/-- A homomorphism to the dual numbers takes the maximal ideal to multiples of `ε`. -/
theorem fst_apply_eq_zero_of_mem_maximalIdeal (φ : A →ₐ[k] k[ε]) {a : A}
    (ha : a ∈ maximalIdeal A) : (φ a).fst = 0 := by
  let s : A →ₐ[k] k := (TrivSqZeroExt.fstHom k k k).comp φ
  rw [← ker_eq_maximalIdeal (s : A →+* k) s.augmentation_surjective] at ha
  simpa only [s, RingHom.mem_ker, RingHom.coe_coe, AlgHom.comp_apply,
    TrivSqZeroExt.fstHom_apply] using ha

/-- The derivative of a homomorphism `φ : A → k[ε]` of `k`-algebras, for a local ring `A` with
maximal ideal `𝔪`: the functional on `𝔪 ⧸ 𝔪 ^ 2` taking the class of `a` to the `ε`-part of
`φ a`. -/
noncomputable def dualNumberDerivative (φ : A →ₐ[k] k[ε]) : Module.Dual k (CotangentSpace A) :=
  Ideal.Cotangent.lift
    ((TrivSqZeroExt.sndHom k k ∘ₗ φ.toLinearMap) ∘ₗ
      ((maximalIdeal A).subtype.restrictScalars k)) fun a b ↦ by
        simp [φ.fst_apply_eq_zero_of_mem_maximalIdeal a.property,
          φ.fst_apply_eq_zero_of_mem_maximalIdeal b.property]

/-- The derivative of `φ` takes the class of `a` to the `ε`-part of `φ a`. -/
@[simp]
theorem dualNumberDerivative_toCotangent (φ : A →ₐ[k] k[ε]) (a : maximalIdeal A) :
    φ.dualNumberDerivative ((maximalIdeal A).toCotangent a) = (φ a).snd := by
  simp [dualNumberDerivative]

/-- **Chain rule.** The derivative of `φ ∘ ψ` is the derivative of `φ` composed with the map
induced by `ψ` on cotangent spaces. -/
theorem dualNumberDerivative_comp (φ : A →ₐ[k] k[ε]) (ψ : B →ₐ[k] A) [IsLocalHom ψ] :
    (φ.comp ψ).dualNumberDerivative = ψ.cotangentSpaceMap.dualMap φ.dualNumberDerivative := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨b, rfl⟩ := (maximalIdeal B).toCotangent_surjective v
  simp

/-- The derivative of `φ` vanishes exactly when every value of `φ` has `ε`-part zero: an element
of `A` differs from a scalar by an element of the maximal ideal. -/
theorem dualNumberDerivative_eq_zero_iff {φ : A →ₐ[k] k[ε]} :
    φ.dualNumberDerivative = 0 ↔ ∀ a, (φ a).snd = 0 := by
  refine ⟨fun h a ↦ ?_, fun h ↦ LinearMap.ext fun v ↦ ?_⟩
  · let s : A →ₐ[k] k := (TrivSqZeroExt.fstHom k k k).comp φ
    have ha : a - algebraMap k A (φ a).fst ∈ maximalIdeal A := by
      rw [← ker_eq_maximalIdeal (s : A →+* k) s.augmentation_surjective]
      simp [s, RingHom.mem_ker, TrivSqZeroExt.algebraMap_eq_inl]
    simpa [TrivSqZeroExt.algebraMap_eq_inl] using
      (φ.dualNumberDerivative_toCotangent ⟨_, ha⟩).symm.trans (congr($h _))
  · obtain ⟨a, rfl⟩ := (maximalIdeal A).toCotangent_surjective v
    rw [dualNumberDerivative_toCotangent, h, LinearMap.zero_apply]

end AlgHom
