/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Spectrum.Prime.Jacobson

/-!
# Zariski density from capturing families of tests

Emerton and Paškūnas prove Zariski density of classes of points in local deformation rings by
*capture*. A family of representations `Vᵢ` of a compact group `H` captures a module `M` when the
only element of `M` killed by every equivariant map `M → Vᵢ*` is `0`: the common kernel of the
tests is zero. This file develops the algebra of that argument for an arbitrary family of linear
maps `T i ⊆ (M →ₗ[A] W i)` whose kernels have zero intersection.

First, a scalar or a linear map into `M` killed after composition with every test is zero
(Emerton–Paškūnas, Lemma 2.7). Second, the density criterion (Emerton–Paškūnas, Lemma 2.10,
Proposition 2.11 and Remark 2.13). Let `R → S` be a map of commutative rings and `M` an
`S`-module. For each `i` let `Iᵢ ⊆ S` be an ideal whose elements kill the `i`-th tests, for example
the annihilator of the corresponding testing module. Suppose each `Bᵢ = S ⧸ Iᵢ` is reduced, an
element `ϖ ∈ R` is a non-zero-divisor on it and `Bᵢ[1/ϖ]` is a Jacobson ring, and that the image in
`Spec R` of every closed point of every `Spec Bᵢ[1/ϖ]` lies in a set `P`. Then the vanishing ideal
of `P` is contained in the annihilator of `M` in `R`. If `P ⊆ V(Ann_R M)`, the closure of `P` is
`V(Ann_R M)`; if `R` acts faithfully, the vanishing ideal of `P` is zero and `P` is Zariski dense
in `Spec R`.

In the application `R` is a framed local Galois deformation ring, `S` a patched ring and `M` a
patched module, and density is meant in the whole of `Spec R`, special fibre included.

## Main results

* `TauCeti.smul_eq_zero_of_iInf_ker_eq_bot`, `TauCeti.eq_zero_of_comp_eq_zero_of_iInf_ker_eq_bot`:
  a scalar or a linear map killed by every test is zero.
* `TauCeti.vanishingIdeal_le_annihilator_of_iInf_ker_eq_bot`: the vanishing ideal of `P` lies in
  `Ann_R M`.
* `TauCeti.closure_eq_zeroLocus_annihilator_of_iInf_ker_eq_bot`: the closure of `P` is
  `V(Ann_R M)` when `P ⊆ V(Ann_R M)`.
* `TauCeti.vanishingIdeal_eq_bot_of_iInf_ker_eq_bot`, `TauCeti.dense_of_iInf_ker_eq_bot`: when `R`
  acts faithfully on `M`, the vanishing ideal of `P` is zero and `P` is Zariski dense.

## References

* [M. Emerton, V. Paškūnas, *On the density of supercuspidal points of fixed regular weight in
  local deformation rings and global Hecke algebras*][emerton-paskunas2020], §2.
* [G. Böckle, A. Iyengar, V. Paškūnas, *On local Galois deformation rings*][bip2023], proof of
  Theorem 6.1.
-/

public section

open PrimeSpectrum

namespace TauCeti

variable {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M]
  {ι : Type*} {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module A (W i)]
  {T : ∀ i, Set (M →ₗ[A] W i)}

/-- If the tests `T` have zero common kernel, an element killed by every test is zero. -/
theorem eq_zero_of_iInf_ker_eq_bot (hT : ⨅ i, ⨅ f ∈ T i, LinearMap.ker f = ⊥) {m : M}
    (hm : ∀ i, ∀ f ∈ T i, f m = 0) : m = 0 := by
  rw [← Submodule.mem_bot A, ← hT]
  simpa only [Submodule.mem_iInf, LinearMap.mem_ker] using hm

/-- If the tests `T` have zero common kernel, a linear map into `M` whose composite with every
test vanishes is zero. -/
theorem eq_zero_of_comp_eq_zero_of_iInf_ker_eq_bot (hT : ⨅ i, ⨅ f ∈ T i, LinearMap.ker f = ⊥)
    {N : Type*} [AddCommMonoid N] [Module A N] {φ : N →ₗ[A] M}
    (hφ : ∀ i, ∀ f ∈ T i, f ∘ₗ φ = 0) : φ = 0 :=
  LinearMap.ext fun n ↦ eq_zero_of_iInf_ker_eq_bot hT fun i f hf ↦ by
    simpa using congr($(hφ i f hf) n)

/-- If the tests `T` have zero common kernel, a scalar `s` such that every test kills `s • m` for
all `m` acts on `M` as zero. -/
theorem smul_eq_zero_of_iInf_ker_eq_bot {S : Type*} [SMul S M]
    (hT : ⨅ i, ⨅ f ∈ T i, LinearMap.ker f = ⊥) {s : S}
    (hs : ∀ i, ∀ f ∈ T i, ∀ m, f (s • m) = 0) (m : M) : s • m = 0 :=
  eq_zero_of_iInf_ker_eq_bot hT fun i f hf ↦ hs i f hf m

/-- If the tests `T` have zero common kernel, a scalar `s` such that every test kills `s • m` for
all `m` annihilates `M`. -/
theorem mem_annihilator_of_iInf_ker_eq_bot {S : Type*} [CommSemiring S] [Module S M]
    (hT : ⨅ i, ⨅ f ∈ T i, LinearMap.ker f = ⊥) {s : S}
    (hs : ∀ i, ∀ f ∈ T i, ∀ m, f (s • m) = 0) : s ∈ Module.annihilator S M :=
  Module.mem_annihilator.mpr (smul_eq_zero_of_iInf_ker_eq_bot hT hs)

section Density

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module S M] [Module R M]
  [IsScalarTower R S M] {I : ι → Ideal S} {ϖ : R} {P : Set (PrimeSpectrum R)}
  [∀ i, IsReduced (S ⧸ I i)] [∀ i, IsJacobsonRing (Localization.Away (algebraMap R (S ⧸ I i) ϖ))]

/-- **Density from testing.** Let `M` be an `S`-module, for an `R`-algebra `S`, with tests `T`
having zero common kernel, and let `I i` be ideals of `S` whose elements `s` satisfy
`f (s • m) = 0` for every `f ∈ T i`. Suppose each `S ⧸ I i` is reduced, `ϖ ∈ R` is a
non-zero-divisor on it and `(S ⧸ I i)[1/ϖ]` is a Jacobson ring, and that the image in `Spec R` of
every closed point of `Spec (S ⧸ I i)[1/ϖ]` lies in `P`. Then an element of `R` vanishing on `P`
annihilates `M`. -/
theorem vanishingIdeal_le_annihilator_of_iInf_ker_eq_bot
    (hT : ⨅ i, ⨅ f ∈ T i, LinearMap.ker f = ⊥) (hI : ∀ i, ∀ s ∈ I i, ∀ f ∈ T i, ∀ m, f (s • m) = 0)
    (hϖ : ∀ i, algebraMap R (S ⧸ I i) ϖ ∈ nonZeroDivisors (S ⧸ I i))
    (hP : ∀ i, Set.range (comap (algebraMap R (Localization.Away (algebraMap R (S ⧸ I i) ϖ))) ∘
      MaximalSpectrum.toPrimeSpectrum) ⊆ P) :
    vanishingIdeal P ≤ Module.annihilator R M := by
  intro a ha
  rw [← Module.comap_annihilator (R := S)]
  refine mem_annihilator_of_iInf_ker_eq_bot hT fun i ↦ hI i _ ?_
  -- The closed points of the generic fibre of `S ⧸ I i` detect its elements.
  have hinj : Function.Injective
      (algebraMap (S ⧸ I i) (Localization.Away (algebraMap R (S ⧸ I i) ϖ))) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr (hϖ i))
  have := vanishingIdeal_anti_mono (hP i) ha
  rwa [vanishingIdeal_range_comap_comp_toPrimeSpectrum_eq_ker hinj, RingHom.mem_ker,
    ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem] at this

/-- **Density from testing, supported form.** Under the hypotheses of
`vanishingIdeal_le_annihilator_of_iInf_ker_eq_bot`, if moreover `P ⊆ V(Ann_R M)`, then the
closure of `P` in `Spec R` is exactly `V(Ann_R M)`. -/
theorem closure_eq_zeroLocus_annihilator_of_iInf_ker_eq_bot
    (hT : ⨅ i, ⨅ f ∈ T i, LinearMap.ker f = ⊥) (hI : ∀ i, ∀ s ∈ I i, ∀ f ∈ T i, ∀ m, f (s • m) = 0)
    (hϖ : ∀ i, algebraMap R (S ⧸ I i) ϖ ∈ nonZeroDivisors (S ⧸ I i))
    (hP : ∀ i, Set.range (comap (algebraMap R (Localization.Away (algebraMap R (S ⧸ I i) ϖ))) ∘
      MaximalSpectrum.toPrimeSpectrum) ⊆ P)
    (hPM : P ⊆ zeroLocus (Module.annihilator R M)) :
    closure P = zeroLocus (Module.annihilator R M) := by
  rw [← zeroLocus_vanishingIdeal_eq_closure, le_antisymm
    (vanishingIdeal_le_annihilator_of_iInf_ker_eq_bot hT hI hϖ hP)
    ((subset_zeroLocus_iff_le_vanishingIdeal _ _).mp hPM)]

/-- **Density from testing, faithful form.** Under the hypotheses of
`vanishingIdeal_le_annihilator_of_iInf_ker_eq_bot`, if `R` acts faithfully on `M`, then the only
element of `R` vanishing on `P` is `0`. -/
theorem vanishingIdeal_eq_bot_of_iInf_ker_eq_bot [FaithfulSMul R M]
    (hT : ⨅ i, ⨅ f ∈ T i, LinearMap.ker f = ⊥) (hI : ∀ i, ∀ s ∈ I i, ∀ f ∈ T i, ∀ m, f (s • m) = 0)
    (hϖ : ∀ i, algebraMap R (S ⧸ I i) ϖ ∈ nonZeroDivisors (S ⧸ I i))
    (hP : ∀ i, Set.range (comap (algebraMap R (Localization.Away (algebraMap R (S ⧸ I i) ϖ))) ∘
      MaximalSpectrum.toPrimeSpectrum) ⊆ P) :
    vanishingIdeal P = ⊥ :=
  le_bot_iff.mp fun a ha ↦ (FaithfulSMul.eq_of_smul_eq_smul fun m : M ↦ by
    rw [Module.mem_annihilator.mp (vanishingIdeal_le_annihilator_of_iInf_ker_eq_bot hT hI hϖ hP ha)
      m, zero_smul] : a = 0)

/-- **Density from testing, faithful form.** Under the hypotheses of
`vanishingIdeal_le_annihilator_of_iInf_ker_eq_bot`, if `R` acts faithfully on `M`, then `P` is
Zariski dense in `Spec R`. -/
theorem dense_of_iInf_ker_eq_bot [FaithfulSMul R M]
    (hT : ⨅ i, ⨅ f ∈ T i, LinearMap.ker f = ⊥) (hI : ∀ i, ∀ s ∈ I i, ∀ f ∈ T i, ∀ m, f (s • m) = 0)
    (hϖ : ∀ i, algebraMap R (S ⧸ I i) ϖ ∈ nonZeroDivisors (S ⧸ I i))
    (hP : ∀ i, Set.range (comap (algebraMap R (Localization.Away (algebraMap R (S ⧸ I i) ϖ))) ∘
      MaximalSpectrum.toPrimeSpectrum) ⊆ P) :
    Dense P := by
  rw [dense_iff_closure_eq, ← zeroLocus_vanishingIdeal_eq_closure,
    vanishingIdeal_eq_bot_of_iInf_ker_eq_bot hT hI hϖ hP, Submodule.bot_coe,
    zeroLocus_singleton_zero]

end Density

end TauCeti
