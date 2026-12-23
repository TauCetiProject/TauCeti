/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.IntegralClosure.CharacterDescent

/-!
# Extending homomorphisms along integral maps

Let `φ : A →+* C` be an integral ring homomorphism and `ψ : A →+* L` a ring homomorphism into an
algebraically closed field `L` whose kernel contains `ker φ`. Then `ψ` extends along `φ` to a ring
homomorphism `χ : C →+* L` satisfying `χ.comp φ = ψ`. The same holds for `k`-algebra
homomorphisms over any commutative semiring `k`, generalizing the `L = k` case of rational points.

A homomorphism to an integrally closed ring `V` need not extend along an integral map. It does,
and uniquely, along an integral map `φ : A →+* C` which becomes an isomorphism after inverting an
element `a : A` whose image in `V` is not a zero divisor: the extension to the total ring of
fractions of `V` obtained by inverting `a` takes integral values.

The proof for algebraically closed fields combines lying over
(`Ideal.exists_ideal_over_prime_of_isIntegral`) for the prime ideal `ker ψ` with
`IsAlgClosed.lift` on the resulting algebraic extension `C ⧸ q` of the domain `A ⧸ ker ψ`.

## Main results

* `RingHom.exists_ringHom_comp_eq_of_isIntegral`: extends `ψ : A →+* L` along an integral
  `φ : A →+* C` with `ker φ ≤ ker ψ`.
* `AlgHom.exists_algHom_comp_eq_of_isIntegral`: the `k`-algebra version of
  `RingHom.exists_ringHom_comp_eq_of_isIntegral`.
* `RingHom.existsUnique_ringHom_comp_eq_of_isIntegral_of_bijective_awayMap`: extends
  `ψ : A →+* V`, for an integrally closed ring `V`, uniquely along an integral `φ : A →+* C` which
  is bijective after inverting an element `a` such that `ψ a` is not a zero divisor.
* `AlgHom.existsUnique_algHom_comp_eq_of_isIntegral_of_bijective_awayMap`: its `k`-algebra version.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Chapter 5,
  Theorem 5.10 (lying over).

## Provenance

`RingHom.exists_ringHom_comp_eq_of_isIntegral` and
`AlgHom.exists_algHom_comp_eq_of_isIntegral` are adapted from `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/PointClass/NoetherNormalization.lean`
(`New.Variety.CutsOutLocus.exists_algHom_comp_eq_of_integral`).
-/

public section

namespace RingHom

/-- **Extending a ring homomorphism along an integral map.** Let `φ : A →+* C` be an integral ring
homomorphism and `ψ : A →+* L` a ring homomorphism into an algebraically closed field `L` with
`ker φ ≤ ker ψ`. Then `ψ` extends along `φ` to a ring homomorphism `χ : C →+* L` satisfying
`χ.comp φ = ψ`. -/
theorem exists_ringHom_comp_eq_of_isIntegral {A C L : Type*} [CommRing A] [CommRing C] [Field L]
    [IsAlgClosed L] (φ : A →+* C) (ψ : A →+* L) (hφ : φ.IsIntegral)
    (hker : RingHom.ker φ ≤ RingHom.ker ψ) :
    ∃ χ : C →+* L, χ.comp φ = ψ := by
  algebraize [φ, RingHom.kerLift ψ]
  have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  obtain ⟨q, -, hq_prime, hq⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (S := C) (RingHom.ker ψ) ⊥ hker
  have : q.LiesOver (RingHom.ker ψ) := ⟨hq.symm⟩
  have : Algebra.IsAlgebraic (A ⧸ RingHom.ker ψ) (C ⧸ q) :=
    (Algebra.IsIntegral.tower_top A).isAlgebraic
  have : Module.IsTorsionFree (A ⧸ RingHom.ker ψ) L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (RingHom.kerLift_injective ψ)
  have : Module.IsTorsionFree (A ⧸ RingHom.ker ψ) (C ⧸ q) :=
    FaithfulSMul.to_isTorsionFree (A ⧸ RingHom.ker ψ) (C ⧸ q)
  let χ : C ⧸ q →ₐ[A ⧸ RingHom.ker ψ] L := IsAlgClosed.lift
  refine ⟨χ.toRingHom.comp (Ideal.Quotient.mk q), RingHom.ext fun a ↦ ?_⟩
  have hcomm := χ.commutes (Ideal.Quotient.mk (RingHom.ker ψ) a)
  rw [RingHom.algebraMap_toAlgebra, RingHom.kerLift_mk] at hcomm
  simpa [Ideal.Quotient.algebraMap_quotient_map_quotient,
    IsScalarTower.algebraMap_apply A C (C ⧸ q), Ideal.Quotient.algebraMap_eq,
    RingHom.algebraMap_toAlgebra] using hcomm

open scoped TensorProduct in
/-- **Extending a ring homomorphism to an integrally closed ring.** Let `φ : A →+* C` be an
integral ring homomorphism which becomes bijective after inverting `a : A`. Then every ring
homomorphism `ψ : A →+* V` to an integrally closed ring `V` in which `ψ a` is not a zero divisor
extends uniquely along `φ`. -/
theorem existsUnique_ringHom_comp_eq_of_isIntegral_of_bijective_awayMap {A C V : Type*} [CommRing A]
    [CommRing C] [CommRing V] [IsIntegrallyClosed V] (φ : A →+* C)
    (hφ : φ.IsIntegral) {a : A} (ha : Function.Bijective (Localization.awayMap φ a))
    (ψ : A →+* V) (hψ : ψ a ∈ nonZeroDivisors V) :
    ∃! χ : C →+* V, χ.comp φ = ψ := by
  let K := FractionRing V
  have hu : IsUnit ((algebraMap V K).comp ψ a) :=
    IsLocalization.map_units K (⟨ψ a, hψ⟩ : nonZeroDivisors V)
  -- Invert `a` to extend `ψ` to a homomorphism `θ : C →+* K`.
  let e := RingEquiv.ofBijective _ ha
  let θ : C →+* K := (Localization.awayLift _ a hu).comp
    ((e.symm : _ →+* Localization.Away a).comp (algebraMap C (Localization.Away (φ a))))
  have hθ (x : A) : θ (φ x) = algebraMap V K (ψ x) := by
    have hx : e.symm (algebraMap C _ (φ x)) = algebraMap A _ x :=
      e.symm_apply_eq.mpr (by simp [e, IsLocalization.Away.map])
    simp [θ, hx]
  -- The values of `θ` are integral over `V`, so that `θ` factors through `V`.
  algebraize [φ, ψ]
  let θ' : C →ₐ[A] K := { θ with commutes' := hθ }
  let F : V ⊗[A] C →ₐ[V] K :=
    Algebra.TensorProduct.lift (Algebra.ofId V K) θ' fun _ _ ↦ Commute.all _ _
  let χ : C →+* V := (F.codRestrictOfIsIntegrallyClosedIn : V ⊗[A] C →+* V).comp
    (Algebra.TensorProduct.includeRight : C →ₐ[A] V ⊗[A] C)
  have hχ (c : C) : algebraMap V K (χ c) = θ c := by simp [χ, F, θ']
  refine ⟨χ, RingHom.ext fun x ↦ IsFractionRing.injective V K ?_, fun χ' hχ' ↦
    RingHom.ext fun c ↦ ?_⟩
  · rw [RingHom.comp_apply, hχ, hθ]
  · -- Some `φ a ^ n * c` lies in the image of `φ`, and `ψ a` is not a zero divisor.
    obtain ⟨x, n, hx⟩ := Localization.awayMap_surjective_iff.mp ha.2 c
    have hχφ (y : A) : χ (φ y) = ψ y :=
      IsFractionRing.injective V K (by rw [hχ, hθ])
    have hχ'φ (y : A) : χ' (φ y) = ψ y := congr($hχ' y)
    refine (mul_cancel_left_mem_nonZeroDivisors (pow_mem hψ n)).mp ?_
    have h₁ := congr(χ' $hx)
    have h₂ := congr(χ $hx)
    simp only [map_mul, map_pow, hχφ, hχ'φ] at h₁ h₂
    exact h₁.symm.trans h₂

end RingHom

namespace AlgHom

/-- **Extending an algebra homomorphism along an integral map.** Let `φ : A →ₐ[k] C` be an integral
`k`-algebra homomorphism and `ψ : A →ₐ[k] L` a `k`-algebra homomorphism into an algebraically
closed field `L` with `ker φ ≤ ker ψ`. Then `ψ` extends along `φ` to a `k`-algebra homomorphism
`χ : C →ₐ[k] L` satisfying `χ.comp φ = ψ`. -/
theorem exists_algHom_comp_eq_of_isIntegral {k A C L : Type*} [CommSemiring k] [CommRing A]
    [Algebra k A] [CommRing C] [Algebra k C] [Field L] [IsAlgClosed L] [Algebra k L]
    (φ : A →ₐ[k] C) (ψ : A →ₐ[k] L) (hφ : φ.toRingHom.IsIntegral)
    (hker : RingHom.ker (φ : A →+* C) ≤ RingHom.ker (ψ : A →+* L)) :
    ∃ χ : C →ₐ[k] L, χ.comp φ = ψ := by
  obtain ⟨χ, hχ⟩ := φ.toRingHom.exists_ringHom_comp_eq_of_isIntegral ψ.toRingHom hφ hker
  refine ⟨{ χ with commutes' := fun r ↦ ?_ }, AlgHom.ext fun a ↦ RingHom.congr_fun hχ a⟩
  calc χ (algebraMap k C r) = χ (φ (algebraMap k A r)) := congrArg χ (φ.commutes r).symm
    _ = ψ (algebraMap k A r) := RingHom.congr_fun hχ (algebraMap k A r)
    _ = algebraMap k L r := ψ.commutes r

/-- **Extending an algebra homomorphism to an integrally closed ring.** Let `φ : A →ₐ[k] C` be
an integral homomorphism which becomes bijective after inverting `a : A`. Then every algebra
homomorphism `ψ : A →ₐ[k] V` to an integrally closed ring `V` in which `ψ a` is not a zero divisor
extends uniquely along `φ`. -/
theorem existsUnique_algHom_comp_eq_of_isIntegral_of_bijective_awayMap {k A C V : Type*}
    [CommSemiring k] [CommRing A] [Algebra k A] [CommRing C] [Algebra k C] [CommRing V]
    [IsIntegrallyClosed V] [Algebra k V] (φ : A →ₐ[k] C)
    (hφ : (φ : A →+* C).IsIntegral) {a : A}
    (ha : Function.Bijective (Localization.awayMap (φ : A →+* C) a))
    (ψ : A →ₐ[k] V) (hψ : ψ a ∈ nonZeroDivisors V) :
    ∃! χ : C →ₐ[k] V, χ.comp φ = ψ := by
  obtain ⟨χ, hχ, huniq⟩ :=
    (φ : A →+* C).existsUnique_ringHom_comp_eq_of_isIntegral_of_bijective_awayMap hφ ha
      (ψ : A →+* V) hψ
  have hχφ (x : A) : χ (φ x) = ψ x := congr($hχ x)
  refine ⟨{ χ with commutes' := fun r ↦ ?_ }, AlgHom.ext hχφ, fun χ' hχ' ↦ ?_⟩
  · calc χ (algebraMap k C r) = χ (φ (algebraMap k A r)) := congrArg χ (φ.commutes r).symm
      _ = algebraMap k V r := by rw [hχφ, ψ.commutes]
  · exact AlgHom.toRingHom_injective <| huniq _ <|
      RingHom.ext fun x ↦ congr($hχ' x)

end AlgHom
