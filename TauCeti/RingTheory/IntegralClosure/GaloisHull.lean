/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Invariant.Defs
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import TauCeti.RingTheory.Invariant.Basic

/-!
# Extending homomorphisms along integral maps and finite Galois hulls

This file provides two basic tools for working with integral extensions mapped into an
algebraically closed field `L`:

1. Extending a homomorphism `ψ : A →+* L` (or `ψ : A →ₐ[k] L`) along an integral homomorphism
   `φ : A →+* C` (or `φ : A →ₐ[k] C`) whose kernel is contained in `ker ψ`. Unlike
   `TauCeti.exists_algHom_comp_toAlgHom_eq`, the base ring `k` need not be an algebraically
   closed field.
2. Embedding any finite set `s` of elements of `L` integral over a Noetherian integrally closed
   domain `A` with perfect fraction field into a finite `A`-subalgebra `B` of `L` whose
   automorphism group `B ≃ₐ[A] B` is finite and has invariant ring `A`
   (`Algebra.IsInvariant A B (B ≃ₐ[A] B)`).

## Main results

* `TauCeti.exists_ringHom_comp_eq_of_isIntegral`: extends `ψ : A →+* L` along an integral
  `φ : A →+* C` with `ker φ ≤ ker ψ`.
* `TauCeti.exists_algHom_comp_eq_of_isIntegral`: the `k`-algebra version of
  `exists_ringHom_comp_eq_of_isIntegral`.
* `TauCeti.exists_algEquiv_comp_eq_of_comp_eq`: two `k`-algebra homomorphisms from a Galois
  invariant `A`-algebra `B` to a domain that agree on `A` differ by an `A`-automorphism of `B`.
* `TauCeti.exists_galois_hull`: a finite set of elements of an algebraically closed field `L`
  integral over a Noetherian integrally closed domain `A` with perfect fraction field lies in a
  finite `A`-subalgebra `B` of `L` with finite automorphism group `B ≃ₐ[A] B` and
  `Algebra.IsInvariant A B (B ≃ₐ[A] B)`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/Cohomology/PointClass/NoetherNormalization.lean`
(`New.Variety.CutsOutLocus.exists_algHom_comp_eq_of_integral`,
`New.Variety.CutsOutLocus.exists_algEquiv_of_comp_eq`, and
`New.Variety.CutsOutLocus.exists_galois_hull`).
-/

public section

namespace TauCeti

/-- Let `φ : A →+* C` be an integral ring homomorphism and `ψ : A →+* L` a ring homomorphism into
an algebraically closed field `L` with `ker φ ≤ ker ψ`. Then `ψ` extends along `φ` to a ring
homomorphism `χ : C →+* L` satisfying `χ.comp φ = ψ`. -/
theorem exists_ringHom_comp_eq_of_isIntegral {A C L : Type*} [CommRing A] [CommRing C] [Field L]
    [IsAlgClosed L] (φ : A →+* C) (ψ : A →+* L) (hφ : φ.IsIntegral)
    (hker : RingHom.ker φ ≤ RingHom.ker ψ) :
    ∃ χ : C →+* L, χ.comp φ = ψ := by
  algebraize [φ, (Ideal.Quotient.lift (RingHom.ker ψ) ψ fun _ h ↦ h)]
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
  exact ⟨χ.toRingHom.comp (Ideal.Quotient.mk q),
    RingHom.ext fun a ↦ χ.commutes (Ideal.Quotient.mk _ a)⟩

/-- Let `φ : A →ₐ[k] C` be an integral `k`-algebra homomorphism and `ψ : A →ₐ[k] L` a `k`-algebra
homomorphism into an algebraically closed field `L` with `ker φ ≤ ker ψ`. Then `ψ` extends along
`φ` to a `k`-algebra homomorphism `χ : C →ₐ[k] L` satisfying `χ.comp φ = ψ`. -/
theorem exists_algHom_comp_eq_of_isIntegral {k A C L : Type*} [CommSemiring k] [CommRing A]
    [Algebra k A] [CommRing C] [Algebra k C] [Field L] [IsAlgClosed L] [Algebra k L]
    (φ : A →ₐ[k] C) (ψ : A →ₐ[k] L) (hφ : φ.toRingHom.IsIntegral)
    (hker : RingHom.ker φ ≤ RingHom.ker ψ) :
    ∃ χ : C →ₐ[k] L, χ.comp φ = ψ := by
  obtain ⟨χ, hχ⟩ := exists_ringHom_comp_eq_of_isIntegral φ.toRingHom ψ.toRingHom hφ hker
  refine ⟨{ χ with commutes' := fun r ↦ ?_ }, AlgHom.ext fun a ↦ RingHom.congr_fun hχ a⟩
  calc χ (algebraMap k C r) = χ (φ (algebraMap k A r)) := congrArg χ (φ.commutes r).symm
    _ = ψ (algebraMap k A r) := RingHom.congr_fun hχ (algebraMap k A r)
    _ = algebraMap k L r := ψ.commutes r

/-- If `B` is an `A`-algebra with finite automorphism group `B ≃ₐ[A] B` and invariant ring `A`,
then any two `k`-algebra homomorphisms `χ, ψ : B →ₐ[k] K` into a domain `K` that agree on `A`
differ by an `A`-algebra automorphism of `B`. -/
theorem exists_algEquiv_comp_eq_of_comp_eq {k A B K : Type*} [CommSemiring k] [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Finite (B ≃ₐ[A] B)] [Algebra.IsInvariant A B (B ≃ₐ[A] B)] [CommRing K] [IsDomain K]
    [Algebra k K] {χ ψ : B →ₐ[k] K}
    (h : χ.comp (IsScalarTower.toAlgHom k A B) = ψ.comp (IsScalarTower.toAlgHom k A B)) :
    ∃ τ : B ≃ₐ[A] B, χ.comp (τ.toAlgHom.restrictScalars k) = ψ := by
  have h' : χ.toRingHom.comp (algebraMap A B) = ψ.toRingHom.comp (algebraMap A B) :=
    RingHom.ext fun a ↦ AlgHom.congr_fun h a
  obtain ⟨τ, hτ⟩ :=
    TauCeti.Algebra.IsInvariant.exists_comp_eq_of_comp_algebraMap_eq A (B ≃ₐ[A] B) χ.toRingHom
      ψ.toRingHom h'
  exact ⟨τ, AlgHom.ext fun b ↦ RingHom.congr_fun hτ b⟩

/-- **Existence of a finite Galois hull.** Let `A` be a Noetherian integrally closed domain whose
fraction field is perfect, and let `L` be an algebraically closed field containing `A` faithfully.
Any finite set `s` of elements of `L` that are integral over `A` is contained in a finite
`A`-subalgebra `B` of `L` whose automorphism group `B ≃ₐ[A] B` is finite and has invariant
ring `A`. -/
theorem exists_galois_hull {A L : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [PerfectField (FractionRing A)] [Field L] [IsAlgClosed L] [Algebra A L]
    [FaithfulSMul A L] {s : Set L} (hs : s.Finite) (hint : ∀ x ∈ s, IsIntegral A x) :
    ∃ B : Subalgebra A L, s ⊆ B ∧ Module.Finite A B ∧ Finite (B ≃ₐ[A] B) ∧
      Algebra.IsInvariant A B (B ≃ₐ[A] B) := by
  let K := FractionRing A
  let : Algebra K L := FractionRing.liftAlgebra A L
  let s' : Set (algebraicClosure K L) :=
    Set.range fun x : s ↦ (⟨x.val, (hint x.val x.property).tower_top⟩ : algebraicClosure K L)
  have : Finite s := hs.to_subtype
  have : Finite s' := (Set.finite_range _).to_subtype
  let N : IntermediateField K (algebraicClosure K L) :=
    (FiniteGaloisIntermediateField.adjoin K s').toIntermediateField
  let B₀ : Subalgebra A N := integralClosure A N
  have : IsFractionRing B₀ N := IsIntegralClosure.isFractionRing_of_finite_extension A K N B₀
  let ι : N →ₐ[A] L :=
    ((algebraicClosure K L).val.restrictScalars A).comp (N.val.restrictScalars A)
  have hι : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  let B : Subalgebra A L := (ι.comp B₀.val).range
  let e : B₀ ≃ₐ[A] B := AlgEquiv.ofInjective (ι.comp B₀.val) (hι.comp Subtype.val_injective)
  have : Module.Finite A B₀ := IsIntegralClosure.finite A K N B₀
  have hfin : Module.Finite A B := Module.Finite.equiv e.toLinearEquiv
  have : Finite (B₀ ≃ₐ[A] B₀) := Finite.of_equiv (N ≃ₐ[K] N) (galRestrict A K N B₀).toEquiv
  have hgal : Finite (B ≃ₐ[A] B) :=
    Finite.of_equiv (B₀ ≃ₐ[A] B₀)
      { toFun τ := e.symm.trans (τ.trans e)
        invFun σ := e.trans (σ.trans e.symm)
        left_inv τ := by ext x; simp
        right_inv σ := by ext x; simp }
  have hinv₀ : Algebra.IsInvariant A B₀ (B₀ ≃ₐ[A] B₀) :=
    Algebra.isInvariant_of_isGalois' A K N B₀
  have hinv : Algebra.IsInvariant A B (B ≃ₐ[A] B) := ⟨fun b hb ↦ by
    obtain ⟨a, ha⟩ := hinv₀.isInvariant (e.symm b) fun τ ↦ by
      have hfix := hb (e.symm.trans (τ.trans e))
      simpa using congrArg e.symm hfix
    exact ⟨a, by simpa using congrArg e ha⟩⟩
  refine ⟨B, fun x hx ↦ ?_, hfin, hgal, hinv⟩
  let xN : N := ⟨⟨x, (hint x hx).tower_top⟩,
    FiniteGaloisIntermediateField.subset_adjoin K s' ⟨⟨x, hx⟩, rfl⟩⟩
  have hxN : IsIntegral A xN := (isIntegral_algHom_iff ι hι).mp (hint x hx)
  exact ⟨⟨xN, hxN⟩, rfl⟩

end TauCeti
