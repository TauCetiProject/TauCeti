/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import TauCeti.RingTheory.Ideal.MinimalPrime.Pi

/-!
# Faithful actions detected on irreducible components

Let `R → S` be a map of commutative rings and `M` an `S`-module, on which `R` acts through `S`.
Since `Ann_R M` is the contraction of `Ann_S M`, an element of `R` killing `M` lies in every prime
`q ∩ R` with `Ann_S M ⊆ q`. So if every irreducible component of `Spec R` lies under a point of
the closed subset `V(Ann_S M)` of `Spec S`, in the sense that every minimal prime `𝔭` of `R`
contains `q ∩ R` for such a prime `q`, then `Ann_R M` lies in the intersection of the minimal
primes, the nilradical of `R`. When `R` is reduced, `Ann_R M = 0`. Nothing is claimed about
`Ann_S M`: components of `Spec S` meeting no such `q` may lie outside `V(Ann_S M)`.

The second half of the file finds these primes `q` from points of `V(Ann_S M)`. Suppose that
* every prime minimal over `Ann_S M` contracts to a minimal prime of `R`; this holds when
  `V(Ann_S M)` is a union of irreducible components of `Spec S` and every minimal prime of `S`
  contracts to a minimal prime of `R`;
* for an element `ϖ ∈ R`, the localization `R[1/ϖ]` is isomorphic to a finite product of domains,
  so that by `RingEquiv.eq_of_mem_minimalPrimes_of_le_of_isLocalization` a prime of `R` not
  containing `ϖ` contains exactly one minimal prime of `R`.

Then a prime `y ⊇ Ann_S M` with `ϖ ∉ y`, lying over a point of the component `V(𝔭)` of `Spec R`,
lies on an irreducible component `V(q)` of `V(Ann_S M)` with `q ∩ R = 𝔭`. The whole of
`V(Ann_S M)` need not lie in one component: the argument selects a component through `y`.

In the application, `R` is a framed local Galois deformation ring over the integers of a `p`-adic
field with uniformizer `ϖ`, `S` the patched ring and `M` the patched module of Caraiani, Emerton,
Gee, Geraghty, Paškūnas and Shin. The closed set `V(Ann_S M)` is a union of components of
`Spec S` by a theorem of Emerton and Paškūnas. When `S` is a completed tensor product of `R` with an
equidimensional ring, the dimension formula for a minimal prime `q` of `S` gives
`dim (R ⧸ (q ∩ R)) = dim R`, which makes `q ∩ R` minimal by
`Module.mem_minimalPrimes_annihilator_of_ringKrullDim_quotient_eq` applied to `M = R`. A nonzero
algebraic test of a fixed-determinant specialisation of `M` supplies the characteristic-zero point
`y` on each component of `Spec R`.
The conclusion is the faithfulness of the local deformation ring on the patched module.

## Main results

* `TauCeti.annihilator_le_nilradical_of_forall_mem_minimalPrimes`: if every minimal prime of `R`
  contains `q ∩ R` for an ideal `q ⊇ Ann_S M`, then `Ann_R M` lies in the nilradical of `R`.
* `TauCeti.annihilator_eq_bot_of_forall_mem_minimalPrimes`: the same for reduced `R` gives
  `Ann_R M = 0`.
* `TauCeti.exists_mem_minimalPrimes_le_and_comap_eq`: a point of `V(I)` not containing `ϖ` lies
  on an irreducible component of `V(I)` that contracts to the given component of `Spec R`.
* `TauCeti.annihilator_eq_bot_of_forall_mem_minimalPrimes_exists_le`: if `R` is reduced and every
  component of `Spec R` lies under a prime `y ⊇ Ann_S M` not containing `ϖ`, then
  `Ann_R M = 0`.

## References

* G. Böckle, A. Iyengar and V. Paškūnas, *On local Galois deformation rings* (2023), Theorem 6.8
  and its proof.
* M. Emerton and V. Paškūnas, *On the density of supercuspidal points of fixed regular weight in
  local deformation rings and global Hecke algebras* (2020), Theorem 6.3.
* A. Caraiani, M. Emerton, T. Gee, D. Geraghty, V. Paškūnas and S. W. Shin, *Patching and the
  p-adic local Langlands correspondence* (2016).
-/

public section

namespace TauCeti

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [AddCommMonoid M]
  [Module R M] [Module S M] [IsScalarTower R S M]

/-- If every minimal prime of `R` contains the contraction of an ideal of `S` containing
`Ann_S M`, then every element of `R` killing `M` is nilpotent. -/
theorem annihilator_le_nilradical_of_forall_mem_minimalPrimes
    (h : ∀ p ∈ minimalPrimes R, ∃ q : Ideal S,
      Module.annihilator S M ≤ q ∧ q.comap (algebraMap R S) ≤ p) :
    Module.annihilator R M ≤ nilradical R := by
  intro a ha
  suffices a ∈ sInf (minimalPrimes R) by rwa [minimalPrimes, Ideal.sInf_minimalPrimes] at this
  refine Submodule.mem_sInf.2 fun p hp ↦ ?_
  obtain ⟨q, hMq, hqp⟩ := h p hp
  rw [← Module.comap_annihilator (R := S)] at ha
  exact hqp (hMq ha)

/-- If `R` is reduced and every minimal prime of `R` contains the contraction of an ideal of `S`
containing `Ann_S M`, then no nonzero element of `R` kills `M`. -/
theorem annihilator_eq_bot_of_forall_mem_minimalPrimes [IsReduced R]
    (h : ∀ p ∈ minimalPrimes R, ∃ q : Ideal S,
      Module.annihilator S M ≤ q ∧ q.comap (algebraMap R S) ≤ p) :
    Module.annihilator R M = ⊥ :=
  le_bot_iff.1 <| (annihilator_le_nilradical_of_forall_mem_minimalPrimes h).trans
    (nilradical_eq_zero R).le

variable (ϖ : R) {A : Type*} [CommRing A] [Algebra R A] [IsLocalization.Away ϖ A]
  {ι : Type*} [Finite ι] {D : ι → Type*} [∀ i, CommRing (D i)] [∀ i, IsDomain (D i)]

omit [Module R M] [IsScalarTower R S M] in
/-- Suppose every prime minimal over an ideal `I` of `S` contracts to a minimal prime of `R`, and
`R[1/ϖ]` is a finite product of domains. Then a prime `y ⊇ I` with `ϖ ∉ y`, lying over a point
of the component `V(p)` of `Spec R`, contains a prime `q` minimal over `I` with `q ∩ R = p`. -/
theorem exists_mem_minimalPrimes_le_and_comap_eq (e : A ≃+* Π i, D i) {I : Ideal S}
    (hI : ∀ q ∈ I.minimalPrimes, q.comap (algebraMap R S) ∈ minimalPrimes R)
    {p : Ideal R} (hp : p ∈ minimalPrimes R) {y : Ideal S} [y.IsPrime]
    (hIy : I ≤ y) (hϖy : algebraMap R S ϖ ∉ y) (hpy : p ≤ y.comap (algebraMap R S)) :
    ∃ q ∈ I.minimalPrimes, q ≤ y ∧ q.comap (algebraMap R S) = p := by
  obtain ⟨q, hq, hqy⟩ := Ideal.exists_minimalPrimes_le hIy
  refine ⟨q, hq, hqy, ?_⟩
  have hdisj : Disjoint (Submonoid.powers ϖ : Set R) (y.comap (algebraMap R S)) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime ϖ).2 hϖy
  exact e.eq_of_mem_minimalPrimes_of_le_of_isLocalization (Submonoid.powers ϖ) hdisj
    (hI q hq) hp (Ideal.comap_mono hqy) hpy

/-- Faithfulness from points of `V(Ann_S M)`. Suppose `R` is reduced, every prime minimal over
`Ann_S M` contracts to a minimal prime of `R`, and `R[1/ϖ]` is a finite product of domains. If
every irreducible component of `Spec R` lies under a prime `y ⊇ Ann_S M` of `S` not containing
`ϖ`, then no nonzero element of `R` kills `M`. -/
theorem annihilator_eq_bot_of_forall_mem_minimalPrimes_exists_le [IsReduced R]
    (e : A ≃+* Π i, D i)
    (hM : ∀ q ∈ (Module.annihilator S M).minimalPrimes,
      q.comap (algebraMap R S) ∈ minimalPrimes R)
    (hpt : ∀ p ∈ minimalPrimes R, ∃ y : Ideal S, y.IsPrime ∧ Module.annihilator S M ≤ y ∧
      algebraMap R S ϖ ∉ y ∧ p ≤ y.comap (algebraMap R S)) :
    Module.annihilator R M = ⊥ := by
  refine annihilator_eq_bot_of_forall_mem_minimalPrimes (S := S) fun p hp ↦ ?_
  obtain ⟨y, hy, hMy, hϖy, hpy⟩ := hpt p hp
  obtain ⟨q, hq, -, hqp⟩ := exists_mem_minimalPrimes_le_and_comap_eq ϖ e hM hp hMy hϖy hpy
  exact ⟨q, Ideal.IsMinimalPrime.le hq, hqp.le⟩

end TauCeti
