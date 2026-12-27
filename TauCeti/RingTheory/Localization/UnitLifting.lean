/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Algebras over a domain as quotients of domains along which units lift

Let `A` be an algebra over a domain `K`. The polynomial ring `K[X_a : a ∈ A]` maps onto `A`, and
for nontrivial `A` it stays a domain after inverting the polynomials whose value in `A` is a unit.
The resulting map onto `A` is surjective on units too. The zero algebra is the image of `K` itself.
So a functor of commutative algebras whose values lift along
surjections along which units lift has its universal elements defined over a domain.

## Main declarations

* `TauCeti.exists_isDomain_algHom_surjective_units`: every algebra over a domain is the image of a
  domain along an algebra homomorphism along which units lift.
-/

public section

namespace TauCeti

universe u v

/-- **Every algebra over a domain is the image of a domain, along a homomorphism along which units
lift.** -/
theorem exists_isDomain_algHom_surjective_units (K : Type u) [CommRing K] [IsDomain K]
    (A : Type v) [CommRing A] [Algebra K A] :
    ∃ (D : Type max u v) (_ : CommRing D) (_ : Algebra K D) (f : D →ₐ[K] A), IsDomain D ∧
      Function.Surjective f ∧ Function.Surjective (Units.map (f : D →* A)) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact ⟨ULift.{v} K, inferInstance, inferInstance,
      (Algebra.ofId K A).comp (ULift.algEquiv (R := K)).toAlgHom, ULift.ringEquiv.isDomain,
      fun a ↦ ⟨0, Subsingleton.elim _ _⟩, fun a ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  -- The polynomial ring on the elements of `A`, localized at the preimage of the units of `A`.
  let e : MvPolynomial A K →ₐ[K] A := MvPolynomial.aeval id
  let M : Submonoid (MvPolynomial A K) := (IsUnit.submonoid A).comap e
  have hM : M ≤ nonZeroDivisors (MvPolynomial A K) := fun x hx ↦
    mem_nonZeroDivisors_of_ne_zero fun h ↦
      by simp [M, h, IsUnit.mem_submonoid_iff] at hx
  let f : Localization M →ₐ[K] A := IsLocalization.liftAlgHom (M := M) (f := e) fun y ↦ y.property
  have hf (p : MvPolynomial A K) : f (algebraMap _ (Localization M) p) = e p :=
    IsLocalization.lift_eq _ p
  have hX (a : A) : e (MvPolynomial.X a) = a := MvPolynomial.aeval_X _ a
  refine ⟨Localization M, inferInstance, inferInstance, f,
    IsLocalization.isDomain_localization hM,
    fun a ↦ ⟨algebraMap _ _ (MvPolynomial.X a), by rw [hf, hX]⟩, fun u ↦ ?_⟩
  have hu : (MvPolynomial.X (u : A) : MvPolynomial A K) ∈ M := by
    simp [M, IsUnit.mem_submonoid_iff, hX]
  exact ⟨(IsLocalization.map_units (Localization M) ⟨_, hu⟩).unit,
    Units.ext ((hf _).trans (hX _))⟩

end TauCeti
