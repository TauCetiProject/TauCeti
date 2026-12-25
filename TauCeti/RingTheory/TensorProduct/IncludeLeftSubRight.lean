/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.Conductor
import TauCeti.RingTheory.Ideal.Radical

/-!
# Elements equalized by the two maps to the tensor square

Let `B` be an algebra over a commutative ring `A`. An element `b` of `B` is equalized by the two
maps `B ⇉ B ⊗[A] B` if `b ⊗ 1 = 1 ⊗ b`. The image of `A` consists of such elements, and
`Algebra.IsEffective A B` says that there are no others. Mathlib proves this for faithfully flat
`A`-algebras. This file gives a criterion for one equalized element to come from `A` without any
flatness.

Over a field every algebra is effective. After base change to the residue field of a prime `P` of
`A`, an equalized element therefore comes from this field: it takes the same value `a / s` at all
primes of `B` over `P`. If `b` is integral over `A`, this passes from the residue fields to `A`
itself as soon as `A` is seminormal in `A[b]`, that is, contains every element of `A[b]` whose
square and cube it contains. The conductor of `A` in `A[b]` is then a radical ideal, and at a
minimal prime `P` over it `s * b - a` lies in the conductor after multiplication by an element
outside `P`.

## Main results

* `Algebra.IsEffective.of_linearMap`: an algebra with a linear map to the base ring that sends `1`
  to `1` is effective.
* `Algebra.IsEffective.of_field`: every algebra over a field is effective.
* `Algebra.IsEffective.exists_tmul_one_eq_one_tmul`: an equalized element of `B` comes from `T`
  after a base change `T` of `A` over which `T ⊗[A] B` is effective.
* `Algebra.TensorProduct.exists_residueField_map_eq_algebraMap`: an equalized element takes the same
  value at all primes of `B` over a given prime of `A`.
* `Algebra.TensorProduct.mem_range_algebraMap_of_tmul_one_eq_one_tmul`: the criterion above.

## References

* C. Traverso, *Seminormality and Picard group*, Ann. Scuola Norm. Sup. Pisa 24 (1970).
* R. G. Swan, *On seminormality*, J. Algebra 67 (1980).
-/

public section

open scoped TensorProduct

namespace Algebra

namespace IsEffective

/-- An `R`-algebra `S` with an `R`-linear map `S →ₗ[R] R` sending `1` to `1` is effective. For an
algebra homomorphism `S →ₐ[R] R` this is `Algebra.IsEffective.of_section`. -/
theorem of_linearMap {R S : Type*} [CommSemiring R] [Ring S] [Algebra R S] (g : S →ₗ[R] R)
    (hg : g 1 = 1) : IsEffective R S := fun s ↦ by
  refine ⟨fun hs ↦ ⟨g s, ?_⟩, TensorProduct.includeLeftSubRight_zero_of_mem_range⟩
  rw [TensorProduct.includeLeftSubRight_apply, sub_eq_zero] at hs
  simpa [hg, algebraMap_eq_smul_one] using congrArg (TensorProduct.lid R S ∘ g.rTensor S) hs

/-- Every algebra over a field is effective. -/
theorem of_field (K S : Type*) [Field K] [Ring S] [Algebra K S] : IsEffective K S := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact fun s ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim _ _⟩
  · obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := S))
    exact of_linearMap g hg

/-- If `s ⊗ 1 = 1 ⊗ s` in `S ⊗[R] S`, then `1 ⊗ s` comes from `T` in every base change `T ⊗[R] S`
that is effective over `T`. -/
theorem exists_tmul_one_eq_one_tmul {R S T : Type*} [CommSemiring R] [Ring S] [Algebra R S]
    [CommRing T] [Algebra R T] (h : IsEffective T (T ⊗[R] S)) {s : S}
    (hs : s ⊗ₜ[R] (1 : S) = 1 ⊗ₜ s) : ∃ t : T, t ⊗ₜ[R] (1 : S) = 1 ⊗ₜ s := by
  refine (h (1 ⊗ₜ s)).1 ?_
  rw [← TensorProduct.distribBaseChange_includeLeftSubRight_apply, LinearMap.lTensor_tmul,
    TensorProduct.includeLeftSubRight_apply, hs, sub_self, TensorProduct.tmul_zero, map_zero]

end IsEffective

namespace TensorProduct

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {b : B}

/-- Let `b ⊗ 1 = 1 ⊗ b` in `B ⊗[A] B` and let `P` be a prime of `A`. Then `b` takes the same value
`k` in the residue field of `P` at all primes of `B` over `P`. -/
theorem exists_residueField_map_eq_algebraMap (hb : b ⊗ₜ[A] (1 : B) = 1 ⊗ₜ b) (P : Ideal A)
    [P.IsPrime] :
    ∃ k : P.ResidueField, ∀ (Q : Ideal B) [Q.IsPrime] [Q.LiesOver P],
      Ideal.ResidueField.mapₐ P Q (Algebra.ofId A B) (Q.over_def P) k =
        algebraMap B Q.ResidueField b := by
  obtain ⟨k, hk⟩ := (IsEffective.of_field P.ResidueField
    (P.ResidueField ⊗[A] B)).exists_tmul_one_eq_one_tmul hb
  refine ⟨k, fun Q _ _ ↦ ?_⟩
  simpa using congrArg (productMap (Ideal.ResidueField.mapₐ P Q (Algebra.ofId A B) (Q.over_def P))
    (IsScalarTower.toAlgHom A B Q.ResidueField)) hk

/-- **Descent of an integral equalized element.** Let `b` in `B` be integral over `A` with
`b ⊗ 1 = 1 ⊗ b` in `B ⊗[A] B`, and let `Spec B → Spec A[b]` be surjective. If `A[b]` has no element
outside the image of `A` whose square and cube come from `A`, then `b` comes from `A`. -/
theorem mem_range_algebraMap_of_tmul_one_eq_one_tmul (hint : IsIntegral A b)
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap (Algebra.adjoin A {b}) B)))
    (H : ∀ x ∈ Algebra.adjoin A {b}, x ^ 2 ∈ (algebraMap A B).range →
      x ^ 3 ∈ (algebraMap A B).range → x ∈ (algebraMap A B).range)
    (hb : b ⊗ₜ[A] (1 : B) = 1 ⊗ₜ b) : b ∈ (algebraMap A B).range := by
  let C := Algebra.adjoin A {b}
  have hC (c : C) : (c : B) ⊗ₜ[A] (1 : B) = 1 ⊗ₜ (c : B) :=
    Algebra.adjoin_le (S := AlgHom.equalizer (includeLeft : B →ₐ[A] B ⊗[A] B) includeRight)
      (Set.singleton_subset_iff.2 hb) c.property
  have hmem (c : C) : c ∈ (algebraMap A C).range ↔ (c : B) ∈ (algebraMap A B).range := by
    simp [Subtype.ext_iff]
  -- The conductor `J` of `A` in `A[b]` is a radical ideal, and so is its contraction to `A`.
  let J := (algebraMap A C).range.conductor
  have hJ : J.IsRadical := Subring.isRadical_conductor fun x h₂ h₃ ↦
    (hmem x).2 (H x x.property ((hmem (x ^ 2)).1 h₂) ((hmem (x ^ 3)).1 h₃))
  have : Module.Finite A C := ⟨(Submodule.fg_top _).2 hint.fg_adjoin_singleton⟩
  suffices h : TauCeti.Algebra.conductor A C = ⊤ by
    obtain ⟨a, ha⟩ := TauCeti.Algebra.conductor_eq_top_iff.1 h
      ⟨b, Algebra.self_mem_adjoin_singleton A b⟩
    exact (hmem _).1 ⟨a, ha⟩
  by_contra hne
  -- Otherwise let `P` be a minimal prime over this contraction. As `A[b]` is finite over `A`, there
  -- is `c` in `A[b]` that does not come from `A` after multiplication by any element outside `P`.
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hne
  have := hP.1.1
  obtain ⟨c, hc⟩ := TauCeti.Algebra.conductor_le_iff_exists_notMem_range.1 hP.1.2
  -- Let `a / s` be the common value of `c` at the primes over `P`.
  obtain ⟨k, hk⟩ := exists_residueField_map_eq_algebraMap (hC c) P
  obtain ⟨z, rfl⟩ : ∃ z, algebraMap (Localization.AtPrime P) P.ResidueField z = k :=
    IsLocalRing.residue_surjective k
  obtain ⟨⟨a, s, hs⟩, hz⟩ := IsLocalization.surj P.primeCompl z
  have has (Q : Ideal B) [Q.IsPrime] [Q.LiesOver P] :
      algebraMap A B s * c - algebraMap A B a ∈ Q := by
    have h := congrArg (Ideal.ResidueField.mapₐ P Q (Algebra.ofId A B) (Q.over_def P)) <|
      congrArg (algebraMap _ P.ResidueField) hz
    simp only [map_mul, hk Q, ← IsScalarTower.algebraMap_apply, AlgHom.commutes] at h
    rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, map_mul, mul_comm,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, h, sub_self]
  -- Then `s * c - a` lies in all these primes, hence in `J` after multiplication by some `t`.
  obtain ⟨t, ht, htJ⟩ := (hJ.exists_notMem_algebraMap_mul_mem_iff (p := P)
    (y := algebraMap A C s * c - algebraMap A C a)).2 fun Q hQ hJQ hQP ↦ by
      obtain ⟨Q', hQ'⟩ := hsurj ⟨Q, hQ⟩
      obtain rfl : Q'.asIdeal.comap (algebraMap C B) = Q := congrArg PrimeSpectrum.asIdeal hQ'
      have hPQ : P ≤ (Q'.asIdeal.comap (algebraMap C B)).comap (algebraMap A C) :=
        hP.2 ⟨inferInstance, TauCeti.Algebra.comap_conductor_range (A := A) (B := C) ▸
          Ideal.comap_mono hJQ⟩ hQP
      have : Q'.asIdeal.LiesOver P := ⟨(hPQ.antisymm hQP).trans (Ideal.comap_comap _ _)⟩
      simpa [← IsScalarTower.algebraMap_apply] using has Q'.asIdeal
  refine hc (t * s) (this.mul_notMem ht hs) ?_
  convert add_mem (Subring.conductor_subset htJ) (RingHom.mem_range_self _ (t * a)) using 1
  simp only [map_mul]
  ring

end TensorProduct

end Algebra
