/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Extending homomorphisms along integral maps

Let `φ : A →+* C` be an integral ring homomorphism and `ψ : A →+* L` a ring homomorphism into an
algebraically closed field `L` whose kernel contains `ker φ`. Then `ψ` extends along `φ` to a ring
homomorphism `χ : C →+* L` satisfying `χ.comp φ = ψ`. The same holds for `k`-algebra
homomorphisms over any commutative semiring `k`, generalizing the `L = k` case of rational points.

The proof combines lying over (`Ideal.exists_ideal_over_prime_of_isIntegral`) for the prime ideal
`ker ψ` with `IsAlgClosed.lift` on the resulting algebraic extension `C ⧸ q` of the domain
`A ⧸ ker ψ`.

## Main results

* `RingHom.exists_ringHom_comp_eq_of_isIntegral`: extends `ψ : A →+* L` along an integral
  `φ : A →+* C` with `ker φ ≤ ker ψ`.
* `AlgHom.exists_algHom_comp_eq_of_isIntegral`: the `k`-algebra version of
  `RingHom.exists_ringHom_comp_eq_of_isIntegral`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Chapter 5,
  Theorem 5.10 (lying over).

## Provenance

The general `RingHom` and `AlgHom` statements are adapted from `grh-lean`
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

end AlgHom
