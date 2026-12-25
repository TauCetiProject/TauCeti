/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.Invariant.Etale
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.Ideal.Inertia
import TauCeti.RingTheory.IsGaloisGroup.IntegralClosure

/-!
# The stabilizer criterion for étaleness over a normal domain

Let `A` be a Noetherian normal domain with fraction field `K`, let `M / K` be a finite Galois
extension with group `G`, and let `H` be a subgroup of `G`. Let `C` and `B` be the integral
closures of `A` in the fixed field `M ^ H` and in `M`. Let `c` be a geometric point of `Spec B`,
that is, a ring homomorphism from `B` to an algebraically closed field `Ω`. The map
`Spec C → Spec A` is étale at the image of `c` exactly when the stabilizer of `c` in `G` is
contained in `H` (`TauCeti.IsIntegralClosure.isEtaleAt_iff_forall_mem_of_eq_ker`).

The stabilizer of `c` consists of the `σ` with `c ∘ σ = c`. It is the inertia group of the prime
`ker c` (`RingHom.mem_inertia_ker_iff`), which can be smaller than the decomposition group, the
stabilizer of the prime `ker c`. For instance, if `C / A` is an unramified extension of discrete
valuation rings with nontrivial residue extension, then the decomposition group is not contained
in `H`, although `C` is étale over `A`.

The point `c` may be any homomorphism to a domain, and it need not lie over a closed point. The
excellence of `A` assumed in the reference is not needed: it serves to make `B` and `C` finite
over `A`, which holds for Noetherian normal `A` because `M / K` is separable.

## Main results

* `TauCeti.IsIntegralClosure.isEtaleAt_under_iff_inertia_le`: `C` is étale over `A` at the prime
  below `Q` exactly when the inertia group of `Q` is contained in `H`.
* `TauCeti.IsIntegralClosure.isEtaleAt_iff_forall_mem_of_eq_ker`: the criterion for geometric
  points.
* `TauCeti.IsIntegralClosure.etale_iff_forall_isMaximal_inertia_le`: `C` is étale over `A` exactly
  when `H` contains the inertia groups of all maximal ideals of `B`.

## References

* G. Böckle, M. Harris, C. Khare, J. A. Thorne, *`\hat G`-local systems on smooth projective curves
  are potentially automorphic*, Acta Math. 223 (2019), 1–111, Lemma 3.12.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé V, §2.
-/

public section

open IntermediateField

namespace TauCeti.IsIntegralClosure

variable {A K M B : Type*} [CommRing A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Field K]
  [Algebra A K] [IsFractionRing A K] [Field M] [Algebra K M] [FiniteDimensional K M]
  [IsGalois K M] [Algebra A M] [IsScalarTower A K M] [CommRing B] [Algebra A B] [Algebra B M]
  [IsScalarTower A B M] [IsIntegralClosure B A M]
  [MulSemiringAction Gal(M/K) B] [SMulDistribClass Gal(M/K) B M]
  (H : Subgroup Gal(M/K)) [Algebra A (fixedField H)] [IsScalarTower A K (fixedField H)]
  (C : Type*) [CommRing C] [Algebra A C] [Algebra C (fixedField H)]
  [IsScalarTower A C (fixedField H)] [IsIntegralClosure C A (fixedField H)]
  [Algebra C B] [Algebra C M]
  [IsScalarTower C (fixedField H) M] [IsScalarTower C B M]

include K M in
variable (A B) in
/-- The hypotheses on invariant rings used below hold for integral closures. -/
private theorem isGaloisGroup_and_finite :
    IsScalarTower A C B ∧ IsDomain B ∧ FaithfulSMul A B ∧ IsGaloisGroup Gal(M/K) A B ∧
      FaithfulSMul C B ∧ IsGaloisGroup H C B ∧ Module.Finite A C := by
  have : IsDomain A := (IsFractionRing.injective A K).isDomain _
  have : FaithfulSMul A M := .trans A K M
  have : IsScalarTower A C B := .of_algebraMap_eq fun a ↦
    _root_.IsIntegralClosure.algebraMap_injective B A M <| by
      rw [← IsScalarTower.algebraMap_apply A B M, ← IsScalarTower.algebraMap_apply C B M,
        IsScalarTower.algebraMap_apply C (fixedField H) M,
        ← IsScalarTower.algebraMap_apply A C (fixedField H),
        IsScalarTower.algebraMap_apply A K (fixedField H),
        ← IsScalarTower.algebraMap_apply K (fixedField H) M, ← IsScalarTower.algebraMap_apply A K M]
  obtain ⟨_, _⟩ := isGaloisGroup_fixedField_and_faithfulSMul (A := A) (B := B) H C
  exact ⟨inferInstance, (_root_.IsIntegralClosure.algebraMap_injective B A M).isDomain _,
    .tower_bot A B M, .of_isIntegralClosure Gal(M/K) A B K M, inferInstance, inferInstance,
    _root_.IsIntegralClosure.finite A K (fixedField H) C⟩

include K M in
/-- **The stabilizer criterion for étaleness, for primes.** Let `A` be a Noetherian normal domain,
let `M / K` be a finite Galois extension of its fraction field, and let `C` and `B` be the integral
closures of `A` in `M ^ H` and in `M`. For a prime `Q` of `B`, the ring `C` is étale over `A` at
`Q ∩ C` exactly when the inertia group of `Q` in `Gal(M/K)` is contained in `H`. -/
theorem isEtaleAt_under_iff_inertia_le (Q : Ideal B) [Q.IsPrime] :
    Algebra.IsEtaleAt A (Q.under C) ↔ Q.inertia Gal(M/K) ≤ H := by
  obtain ⟨_, _, _, _, _, _, _⟩ := isGaloisGroup_and_finite (K := K) A B H C
  have : FaithfulSMul Gal(M/K) B := IsGaloisGroup.faithful A
  exact Ideal.isEtaleAt_under_iff_inertia_le H Q

include K M in
/-- **The stabilizer criterion for étaleness.** Let `A` be a Noetherian normal domain, let `M / K`
be a finite Galois extension of its fraction field, let `C` and `B` be the integral closures of
`A` in `M ^ H` and in `M`, and let `c : B → Ω` be a homomorphism to a domain, for instance a
geometric point. Then `C` is étale over `A` at the image `q` of `c` in `Spec C` exactly when every
`σ` in `Gal(M/K)` with `c ∘ σ = c` lies in `H`. -/
theorem isEtaleAt_iff_forall_mem_of_eq_ker {Ω : Type*} [Ring Ω] [IsDomain Ω] (c : B →+* Ω)
    {q : Ideal C} [q.IsPrime] (hq : q = RingHom.ker (c.comp (algebraMap C B))) :
    Algebra.IsEtaleAt A q ↔ ∀ σ : Gal(M/K), (∀ x, c (σ • x) = c x) → σ ∈ H := by
  have := RingHom.ker_isPrime c
  obtain rfl : q = (RingHom.ker c).under C := by rw [hq, ← RingHom.comap_ker]
  rw [isEtaleAt_under_iff_inertia_le (K := K) H C, IsMemLE.le_iff_mem_imp_mem]
  simp only [RingHom.mem_inertia_ker_iff]

include K M in
variable (B) in
/-- **The stabilizer criterion for étale integral closures.** Let `A` be a Noetherian normal
domain, let `M / K` be a finite Galois extension of its fraction field, and let `C` and `B` be the
integral closures of `A` in `M ^ H` and in `M`. Then `C` is étale over `A` exactly when `H`
contains the inertia groups in `Gal(M/K)` of all maximal ideals of `B`. -/
theorem etale_iff_forall_isMaximal_inertia_le :
    Algebra.Etale A C ↔ ∀ Q : Ideal B, Q.IsMaximal → Q.inertia Gal(M/K) ≤ H := by
  obtain ⟨_, _, _, _, _, _, _⟩ := isGaloisGroup_and_finite (K := K) A B H C
  have : FaithfulSMul Gal(M/K) B := IsGaloisGroup.faithful A
  rw [← Algebra.IsInvariant.formallyEtale_iff_forall_isMaximal_inertia_le (R := A) (S := C) H]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦
    { finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }⟩

end TauCeti.IsIntegralClosure
