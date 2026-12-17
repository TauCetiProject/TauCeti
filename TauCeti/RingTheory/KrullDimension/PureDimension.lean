/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Support
public import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.Finiteness.Action
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.TorsionFree
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Pure dimension of spectra and of supports

Let `T` be an integral algebra over a commutative ring `A`, and suppose that every minimal prime
of `T` lies over a minimal prime of `A`. This holds if `T` is flat over `A`
(`Ideal.under_mem_minimalPrimes`), and if `T` is torsion-free over `A` and `A` is reduced with
finitely many minimal primes (`Ideal.under_mem_minimalPrimes_of_isTorsionFree`). Then every
irreducible component `V(q)` of `Spec T` maps onto the irreducible component `V(q ∩ A)` of
`Spec A`, since the map is closed, and has the same dimension, since `T ⧸ q` is integral over
`A ⧸ (q ∩ A)`. So `Spec T` is pure of dimension `d` if `Spec A` is.

The main application is to a commutative `A`-algebra `T` acting on a finite torsion-free
`A`-module `M`, with no finiteness condition on `T` itself. The quotient of `T` by the annihilator
of `M` embeds in the endomorphisms of `M` over `A`, so it is torsion-free, and integral by the
Cayley–Hamilton theorem. Its spectrum is the support of `M` in `Spec T`. So the support is pure of
the dimension of `Spec A`, and each of its irreducible components maps onto an irreducible
component of `Spec A`, hence onto all of `Spec A` if `A` is a domain.

## Main results

* `PrimeSpectrum.image_comap_mem_irreducibleComponents_of_isIntegral` and
  `TauCeti.IsPureDimensional.of_isIntegral`: for an integral algebra whose minimal primes lie over
  minimal primes, irreducible components map onto irreducible components, and pure dimension
  passes from the base to the algebra.
* `TauCeti.isPureDimensional_primeSpectrum_iff_of_isIntegral`: it also descends to the base if the
  algebra is faithful.
* `TauCeti.IsPureDimensional.of_isIntegral_of_isTorsionFree`: pure dimension passes to torsion-free
  integral algebras over a reduced ring with finitely many minimal primes.
* `Module.under_mem_minimalPrimes_of_mem_minimalPrimes_annihilator`: the minimal primes over the
  annihilator of a torsion-free module lie over minimal primes of the base.
* `Module.isPureDimensional_support` and `Module.image_comap_mem_irreducibleComponents`: the support
  of a finite torsion-free module is pure of the dimension of the base, and its irreducible
  components map onto irreducible components of the base.
* `Module.isPureDimensional_support_of_isDomain` and
  `Module.image_comap_eq_univ_of_mem_irreducibleComponents`: the same over a domain, where every
  component maps onto the whole spectrum of the base.

## References

* K. Buzzard, *Eigenvarieties*, in *L-functions and Galois representations* (2007), Lemma 5.8
* G. Chenevier, *Familles p-adiques de formes automorphes pour GL_n*, J. reine angew. Math. 570
  (2004), Lemme 6.2.10
-/

public section

open PrimeSpectrum

section Algebra

variable {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]

/-- Let `T` be an integral `A`-algebra whose minimal primes lie over minimal primes of `A`. Then
every irreducible component of `Spec T` maps onto an irreducible component of `Spec A`. -/
theorem PrimeSpectrum.image_comap_mem_irreducibleComponents_of_isIntegral [Algebra.IsIntegral A T]
    (h : ∀ q ∈ minimalPrimes T, q.under A ∈ minimalPrimes A) {Z : Set (PrimeSpectrum T)}
    (hZ : Z ∈ irreducibleComponents (PrimeSpectrum T)) :
    comap (algebraMap A T) '' Z ∈ irreducibleComponents (PrimeSpectrum A) := by
  have hclosed := isClosedMap_comap_of_isIntegral (algebraMap A T)
    (algebraMap_isIntegral_iff.mpr inferInstance) Z (isClosed_of_mem_irreducibleComponents Z hZ)
  rw [← zeroLocus_minimalPrimes] at hZ ⊢
  obtain ⟨q, hq, rfl⟩ := hZ
  refine ⟨q.under A, h q hq, ?_⟩
  rw [← hclosed.closure_eq]
  exact (closure_image_comap_zeroLocus _ q).symm

namespace TauCeti

/-- The spectrum of a domain, and more generally an irreducible spectrum, is pure of dimension `d`
exactly when the ring has Krull dimension `d`. -/
theorem isPureDimensional_primeSpectrum_iff_ringKrullDim_eq {R : Type*} [CommRing R]
    [IrreducibleSpace (PrimeSpectrum R)] {d : ℕ} :
    IsPureDimensional d (PrimeSpectrum R) ↔ ringKrullDim R = d := by
  rw [isPureDimensional_iff_topologicalKrullDim_eq, topologicalKrullDim_eq_ringKrullDim]

/-- **Pure dimension along an integral algebra.** Let `T` be an integral `A`-algebra whose minimal
primes lie over minimal primes of `A`. If `Spec A` is pure of dimension `d`, then so is
`Spec T`. -/
theorem IsPureDimensional.of_isIntegral [Algebra.IsIntegral A T] {d : ℕ}
    (hA : IsPureDimensional d (PrimeSpectrum A))
    (h : ∀ q ∈ minimalPrimes T, q.under A ∈ minimalPrimes A) :
    IsPureDimensional d (PrimeSpectrum T) :=
  isPureDimensional_primeSpectrum_iff.mpr fun q hq ↦ by
    rw [ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := A ⧸ q.under A),
      isPureDimensional_primeSpectrum_iff.mp hA _ (h q hq)]

/-- **Pure dimension of torsion-free integral algebras.** Let `A` be a reduced ring with finitely
many minimal primes, for instance a reduced Noetherian ring, and let `T` be a torsion-free integral
`A`-algebra, for instance a torsion-free finite one. If `Spec A` is pure of dimension `d`, then so
is `Spec T`. -/
theorem IsPureDimensional.of_isIntegral_of_isTorsionFree [IsReduced A] [Algebra.IsIntegral A T]
    [Module.IsTorsionFree A T] {d : ℕ} (hA : IsPureDimensional d (PrimeSpectrum A))
    (hfin : (minimalPrimes A).Finite) : IsPureDimensional d (PrimeSpectrum T) :=
  hA.of_isIntegral fun _ ↦ Ideal.under_mem_minimalPrimes_of_isTorsionFree hfin

/-- Let `T` be a faithful integral `A`-algebra whose minimal primes lie over minimal primes of `A`.
Then `Spec T` is pure of dimension `d` if and only if `Spec A` is. -/
theorem isPureDimensional_primeSpectrum_iff_of_isIntegral [Algebra.IsIntegral A T]
    [FaithfulSMul A T] {d : ℕ} (h : ∀ q ∈ minimalPrimes T, q.under A ∈ minimalPrimes A) :
    IsPureDimensional d (PrimeSpectrum T) ↔ IsPureDimensional d (PrimeSpectrum A) := by
  refine ⟨fun hT ↦ isPureDimensional_primeSpectrum_iff.mpr fun p hp ↦ ?_, fun hA ↦
    hA.of_isIntegral h⟩
  obtain ⟨q, hq, rfl⟩ := Ideal.exists_minimalPrimes_comap_eq (I := (⊥ : Ideal T)) (algebraMap A T) p
    (by rwa [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective A T)])
  exact (ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := A ⧸ q.under A) (S := T ⧸ q)).symm.trans
    (isPureDimensional_primeSpectrum_iff.mp hT q hq)

end TauCeti

end Algebra

open TauCeti

namespace Module

variable {A T M : Type*} [CommRing A] [CommRing T] [Algebra A T]
  [AddCommGroup M] [Module A M] [Module T M] [IsScalarTower A T M]

/-- Let `A` be a reduced ring with finitely many minimal primes, and let an `A`-algebra `T` act on
a torsion-free `A`-module `M`. Then every minimal prime over the annihilator of `M` in `T` lies
over a minimal prime of `A`. -/
theorem under_mem_minimalPrimes_of_mem_minimalPrimes_annihilator [IsReduced A]
    (hfin : (minimalPrimes A).Finite) [IsTorsionFree A M] {q : Ideal T}
    (hq : q ∈ (annihilator T M).minimalPrimes) : q.under A ∈ minimalPrimes A := by
  have := isTorsionFree_quotient_annihilator A T M
  rw [Ideal.minimalPrimes_eq_comap] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  exact Ideal.under_mem_minimalPrimes_of_isTorsionFree (T := T ⧸ annihilator T M) hfin hp

variable (A T M) in
/-- The support of a module finite over `A` is the spectrum of the quotient of `T` by its
annihilator. -/
private noncomputable def quotientAnnihilatorHomeomorphSupport [Module.Finite A M] :
    PrimeSpectrum (T ⧸ annihilator T M) ≃ₜ support T M :=
  have : Module.Finite T M := .of_restrictScalars_finite A T M
  (quotientHomeomorphZeroLocus _).trans (.setCongr support_eq_zeroLocus.symm)

/-- The homeomorphism is compatible with the maps to the spectrum of `A`. -/
private theorem comap_quotientAnnihilatorHomeomorphSupport [Module.Finite A M]
    (x : PrimeSpectrum (T ⧸ annihilator T M)) :
    comap (algebraMap A T) (quotientAnnihilatorHomeomorphSupport A T M x) =
      comap (algebraMap A _) x := by
  rw [quotientAnnihilatorHomeomorphSupport, Homeomorph.trans_apply, Homeomorph.setCongr_apply,
    quotientHomeomorphZeroLocus_apply_coe, IsScalarTower.algebraMap_eq A T (T ⧸ annihilator T M),
    comap_comp_apply, Ideal.Quotient.algebraMap_eq]

/-- **The support of a finite torsion-free module is pure-dimensional.** Let `A` be a reduced ring
with finitely many minimal primes, for instance a reduced Noetherian ring, and let an `A`-algebra
`T` act on a finite torsion-free `A`-module `M`. If `Spec A` is pure of dimension `d`, then so is
the support of `M` in `Spec T`. -/
theorem isPureDimensional_support [IsReduced A] (hfin : (minimalPrimes A).Finite)
    [Module.Finite A M] [IsTorsionFree A M] {d : ℕ} (hA : IsPureDimensional d (PrimeSpectrum A)) :
    IsPureDimensional d (support T M) := by
  have := isTorsionFree_quotient_annihilator A T M
  have := isIntegral_quotient_annihilator A T M
  exact (hA.of_isIntegral_of_isTorsionFree (T := T ⧸ annihilator T M) hfin).homeomorph
    (quotientAnnihilatorHomeomorphSupport A T M)

/-- **Components of the support map onto components.** Let `A` be a reduced ring with finitely many
minimal primes, and let an `A`-algebra `T` act on a finite torsion-free `A`-module `M`. Then every
irreducible component of the support of `M` in `Spec T` maps onto an irreducible component of
`Spec A`. -/
theorem image_comap_mem_irreducibleComponents [IsReduced A]
    (hfin : (minimalPrimes A).Finite) [Module.Finite A M] [IsTorsionFree A M]
    {Z : Set (support T M)} (hZ : Z ∈ irreducibleComponents (support T M)) :
    (fun p : support T M ↦ comap (algebraMap A T) p) '' Z ∈
      irreducibleComponents (PrimeSpectrum A) := by
  have := isTorsionFree_quotient_annihilator A T M
  have := isIntegral_quotient_annihilator A T M
  let e := quotientAnnihilatorHomeomorphSupport A T M
  have h := image_comap_mem_irreducibleComponents_of_isIntegral (A := A)
    (T := T ⧸ annihilator T M) (fun _ ↦ Ideal.under_mem_minimalPrimes_of_isTorsionFree hfin)
    (preimage_mem_irreducibleComponents hZ e.isOpenEmbedding (by simpa using hZ.1.nonempty))
  rw [← Set.image_congr fun x _ ↦ comap_quotientAnnihilatorHomeomorphSupport x] at h
  rwa [← Set.image_preimage_eq Z e.surjective, Set.image_image]

section IsDomain

variable [IsDomain A]

/-- Let `A` be a domain of Krull dimension `d`, and let an `A`-algebra `T` act on a finite
torsion-free `A`-module `M`. Then the support of `M` in `Spec T` is pure of dimension `d`. -/
theorem isPureDimensional_support_of_isDomain [Module.Finite A M] [IsTorsionFree A M] {d : ℕ}
    (hd : ringKrullDim A = d) : IsPureDimensional d (support T M) :=
  isPureDimensional_support (minimalPrimes A).toFinite
    (isPureDimensional_primeSpectrum_iff_ringKrullDim_eq.mpr hd)

/-- Let an algebra `T` over a domain `A` act on a finite torsion-free `A`-module `M`. Then every
irreducible component of the support of `M` in `Spec T` maps onto `Spec A`. -/
theorem image_comap_eq_univ_of_mem_irreducibleComponents [Module.Finite A M]
    [IsTorsionFree A M] {Z : Set (support T M)}
    (hZ : Z ∈ irreducibleComponents (support T M)) :
    (fun p : support T M ↦ comap (algebraMap A T) p) '' Z = Set.univ := by
  simpa [irreducibleComponents_eq_singleton] using
    image_comap_mem_irreducibleComponents (minimalPrimes A).toFinite hZ

end IsDomain

end Module
