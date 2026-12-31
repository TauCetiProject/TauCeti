/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.TotallySplit
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.Algebra.Algebra.Pi

/-!
# Maps from function algebras to connected rings

An algebra map from a finite product of algebras into a commutative ring with connected prime
spectrum factors through one of the projections, since the images of the idempotents of the factors
are zero or one. If all factors are the base semiring, then the map also factors through any
augmentation of that ring to the base.

This applies to the function algebras of finite constant groups: compatibility with the counit
then forces a morphism from a connected affine group to be trivial. More generally, this needs only
that `0` is the only idempotent on which the counit is zero, which
`IsIdempotentElem.eq_zero_of_algHom_apply_eq_zero` proves for every augmentation of a connected
ring.
-/

public section

/-- If the prime spectrum of an algebra is connected or empty, then `0` is the only idempotent on
which an augmentation to the base semiring is zero. -/
theorem IsIdempotentElem.eq_zero_of_algHom_apply_eq_zero {R A : Type*} [CommSemiring R]
    [CommRing A] [Algebra R A] [PreconnectedSpace (PrimeSpectrum A)] {e : A}
    (he : IsIdempotentElem e) (q : A →ₐ[R] R) (h0 : q e = 0) : e = 0 := by
  rcases he.eq_zero_or_eq_one_of_preconnectedSpace with h | rfl
  · exact h
  · rw [← map_one (algebraMap R A), ← map_one q, h0, map_zero]

namespace AlgHom

/-- **An algebra homomorphism from a finite product into a connected ring factors through a
projection.** Let `A i` be a finite family of `R`-algebras and `B` a commutative `R`-algebra with
connected prime spectrum. Then every `φ : (Π i, A i) →ₐ[R] B` is `ψ ∘ Pi.evalAlgHom R A i` for some
`i` and `ψ : A i →ₐ[R] B`. -/
theorem exists_eq_comp_piEvalAlgHom_of_connected {R ι : Type*} [CommSemiring R]
    [_root_.Finite ι] {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] {B : Type*}
    [CommRing B] [Algebra R B] [ConnectedSpace (PrimeSpectrum B)] (φ : (Π i, A i) →ₐ[R] B) :
    ∃ i, ∃ ψ : A i →ₐ[R] B, φ = ψ.comp (Pi.evalAlgHom R A i) := by
  have := TauCeti.nontrivial_of_connectedSpace_primeSpectrum (R := B)
  refine exists_eq_comp_piEvalAlgHom_of_mul_eq_zero (fun a b hab hadd ↦ ?_) φ
  refine (IsIdempotentElem.of_mul_add hab hadd).1.eq_zero_or_eq_one_of_preconnectedSpace.imp_right
    fun h ↦ ?_
  rwa [h, one_mul] at hab

/-- An algebra map from a finite function algebra to a ring with connected prime spectrum
factors through any augmentation to the base semiring. -/
theorem eq_algebraMap_comp_of_connected {R A ι : Type*} [CommSemiring R] [CommRing A]
    [Algebra R A] [_root_.Finite ι] [ConnectedSpace (PrimeSpectrum A)]
    (f : (ι → R) →ₐ[R] A) (q : A →ₐ[R] R) :
    f = (Algebra.ofId R A).comp (q.comp f) := by
  obtain ⟨i, ψ, rfl⟩ := f.exists_eq_comp_piEvalAlgHom_of_connected
  ext x
  simp [Subsingleton.elim ψ (Algebra.ofId R A)]

/-- An algebra map from a finite product presentation factors through any retraction of
the unit of a connected target. -/
theorem eq_algebraMap_comp_of_equiv_fun_of_connected {R S A ι : Type*}
    [CommSemiring R] [CommSemiring S] [CommRing A] [Algebra R S] [Algebra R A]
    [_root_.Finite ι] [ConnectedSpace (PrimeSpectrum A)] (f : S →ₐ[R] A) (q : A →ₐ[R] R)
    (e : S ≃ₐ[R] (ι → R)) : f = (Algebra.ofId R A).comp (q.comp f) := by
  ext s
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e.symm_apply_apply] using
    AlgHom.congr_fun ((f.comp e.symm.toAlgHom).eq_algebraMap_comp_of_connected q) (e s)

/-- Every map from a finite split algebra to an augmented connected algebra factors
through the base. -/
theorem eq_algebraMap_comp_of_finiteSplit_of_connected {R S A : Type*}
    [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
    [Algebra.IsFiniteSplit R S] [ConnectedSpace (PrimeSpectrum A)]
    (f : S →ₐ[R] A) (q : A →ₐ[R] R) : f = (Algebra.ofId R A).comp (q.comp f) := by
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun R S
  exact f.eq_algebraMap_comp_of_equiv_fun_of_connected q e

end AlgHom
