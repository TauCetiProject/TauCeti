/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.DedekindDomain.PID
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.Ideal
import TauCeti.RingTheory.DedekindDomain.PseudoBasis
import TauCeti.RingTheory.Localization.AsSubring

/-!
# Semilocalizations of Dedekind domains

Given a Dedekind domain `R` and a finite set `S` of height-one prime ideals of `R`, inverting
the nonzero elements of `R` that lie in no prime of `S` yields a semilocal Dedekind domain
with finitely many prime ideals, hence a principal ideal domain (`IsPrincipalIdealRing`).
This file also collects semilocal span and intersection lemmas for full lattices.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.semilocalSubmonoid`: the submonoid of nonzero elements of
  `R` outside every prime ideal in a finite set `S`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.isPrincipalIdealRing_of_isLocalization_semilocalSubmonoid`:
  localizing a Dedekind domain at `semilocalSubmonoid S` gives a principal ideal domain.
* `Submodule.span_subalgebra_eq_span_range`: an `A`-span of a pseudo-basis lattice equals the
  `A`-span of the rescaled `K`-basis.
* `Submodule.mem_of_mem_span_semilocal`: intersection criterion `M ∩ A • N ≤ N` for the
  semilocalization `A` outside the primes dividing a multiplier `c` sending `M` into `N`.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021,
  §9.3.
-/

public section

open Module Submodule
open scoped nonZeroDivisors

namespace IsDedekindDomain.HeightOneSpectrum

section Semilocal

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- The submonoid of nonzero elements of a Dedekind domain `R` lying outside every prime in a
finite set `S` of height-one primes. -/
def semilocalSubmonoid (S : Finset (HeightOneSpectrum R)) : Submonoid R :=
  R⁰ ⊓ ⨅ v ∈ S, v.asIdeal.primeCompl

omit [IsDedekindDomain R] in
theorem semilocalSubmonoid_le_nonZeroDivisors (S : Finset (HeightOneSpectrum R)) :
    semilocalSubmonoid S ≤ R⁰ :=
  inf_le_left

omit [IsDedekindDomain R] in
@[simp]
theorem mem_semilocalSubmonoid_iff {S : Finset (HeightOneSpectrum R)} {r : R} :
    r ∈ semilocalSubmonoid S ↔ r ∈ R⁰ ∧ ∀ v ∈ S, r ∉ v.asIdeal := by
  simp [semilocalSubmonoid, Submonoid.mem_iInf, Ideal.primeCompl]

/-- Localizing a Dedekind domain at a finite set of height-one primes produces a principal ideal
domain. -/
theorem isPrincipalIdealRing_of_isLocalization_semilocalSubmonoid
    (S : Finset (HeightOneSpectrum R)) (A : Type*) [CommRing A] [IsDomain A] [Algebra R A]
    [IsLocalization (semilocalSubmonoid S) A] : IsPrincipalIdealRing A := by
  have : IsDedekindDomain A :=
    IsLocalization.isDedekindDomain R (semilocalSubmonoid_le_nonZeroDivisors S) A
  refine IsPrincipalIdealRing.of_finite_primes ?_
  have hfin : ({⊥} ∪ Set.image (Ideal.map (algebraMap R A) ∘ asIdeal) (S : Set _)).Finite :=
    (Set.finite_singleton ⊥).union (S.finite_toSet.image _)
  refine hfin.subset fun P (hP : P.IsPrime) ↦ ?_
  let p := (IsLocalization.orderIsoOfPrime (semilocalSubmonoid S) A ⟨P, hP⟩).val
  have hp : p.IsPrime ∧ Disjoint (semilocalSubmonoid S : Set R) p :=
    (IsLocalization.orderIsoOfPrime (semilocalSubmonoid S) A ⟨P, hP⟩).property
  have hPmap : P = p.map (algebraMap R A) :=
    (IsLocalization.map_under (semilocalSubmonoid S) A P).symm
  rcases eq_or_ne p ⊥ with hp0 | hp0
  · exact Or.inl (by simp [hPmap, hp0])
  · right
    rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, _⟩
    · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
      exfalso
      refine hp.2.notMem_of_mem_right hy ?_
      simp [mem_nonZeroDivisors_iff_ne_zero.mpr hy0]
    · have hsub : (p : Set R) ⊆ ⋃ v ∈ S, ((v : HeightOneSpectrum R).asIdeal : Set R) := by
        intro x hx
        rcases eq_or_ne x 0 with rfl | hx0
        · exact Set.mem_biUnion (Finset.mem_coe.mpr ‹_›) v₀.asIdeal.zero_mem
        · by_contra hnot
          refine hp.2.notMem_of_mem_right hx ?_
          rw [SetLike.mem_coe, mem_semilocalSubmonoid_iff]
          exact ⟨mem_nonZeroDivisors_iff_ne_zero.mpr hx0, fun v hv hxv ↦
            hnot (Set.mem_biUnion hv hxv)⟩
      obtain ⟨v, hvS, hpv⟩ :=
        (Ideal.subset_union_prime (f := fun v : HeightOneSpectrum R ↦ v.asIdeal) v₀ v₀
          fun v _ _ _ ↦ v.isPrime).1 hsub
      have : p.IsPrime := hp.1
      have hp_eq : p = v.asIdeal :=
        (Ring.DimensionLeOne.prime_le_prime_iff_eq (P := p) (Q := v.asIdeal) hp0).mp hpv
      exact ⟨v, hvS, by simp [hPmap, hp_eq]⟩

end Semilocal

end IsDedekindDomain.HeightOneSpectrum

namespace Submodule

section SemilocalSpan

open IsDedekindDomain

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module R V]
  [Module K V] [IsScalarTower R K V]

omit [IsScalarTower R K V] in
/-- If `M` has pseudo-basis `(b, 𝔞)` and `span A (𝔞 i : Set K) = span A {a i}`, then the
`A`-span of `M` is generated by `(fun i ↦ a i • b i)`. -/
theorem span_subalgebra_eq_span_range {n : ℕ} (A : Subalgebra R K) (M : Submodule R V)
    (b : Basis (Fin n) K V) (𝔞 : Fin n → FractionalIdeal R⁰ K)
    (hM : ∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ 𝔞 i) (a : Fin n → K)
    (hspan : ∀ i, Submodule.span A (𝔞 i : Set K) = Submodule.span A {a i}) :
    Submodule.span A (M : Set V) = Submodule.span A (Set.range fun i ↦ a i • b i) := by
  apply le_antisymm
  · refine span_le.mpr fun x hx ↦ ?_
    rw [← b.sum_repr x]
    refine sum_mem fun i _ ↦ ?_
    have hi : b.repr x i ∈ Submodule.span A {a i} := hspan i ▸ subset_span ((hM x).mp hx i)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hi
    rw [← hc, smul_assoc]
    exact Submodule.smul_mem _ c (subset_span ⟨i, rfl⟩)
  · refine span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    let L : Submodule A K :=
      { carrier := {t : K | t • b i ∈ Submodule.span A (M : Set V)}
        add_mem' := fun hx hy ↦ by simpa [add_smul] using add_mem hx hy
        zero_mem' := by simp
        smul_mem' := fun c t ht ↦ by
          rw [Set.mem_ofPred_eq] at ht ⊢
          rw [smul_assoc]
          exact Submodule.smul_mem _ c ht }
    have hai : a i ∈ Submodule.span A (𝔞 i : Set K) :=
      (hspan i).symm ▸ subset_span (Set.mem_singleton (a i))
    exact (Submodule.span_le (p := L)).mpr (fun t ht ↦
      subset_span ((hM _).mpr (b.repr_smul_self_mem (fun j ↦ (𝔞 j : Submodule R K)) ht))) hai

/-- Over a Dedekind domain `R`, if `c` maps `M` into `N` and `S` contains all primes dividing
`(c)`, then `M ∩ A • N ≤ N` where `A` localizes outside `S`. -/
theorem mem_of_mem_span_semilocal [IsDedekindDomain R] [IsFractionRing R K]
    (M N : Submodule R V) {c : R} (hc : ∀ m ∈ M, c • m ∈ N)
    (S : Finset (HeightOneSpectrum R))
    (hS : ∀ v : HeightOneSpectrum R, c ∈ v.asIdeal → v ∈ S) {x : V} (hxM : x ∈ M)
    (hxN : x ∈ Submodule.span
      (Localization.subalgebra.ofField K (HeightOneSpectrum.semilocalSubmonoid S)
        (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S))
      (N : Set V)) : x ∈ N := by
  let T := HeightOneSpectrum.semilocalSubmonoid S
  let A := Localization.subalgebra.ofField K T
    (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S)
  obtain ⟨s, hs⟩ := multiple_mem_span_of_mem_localization_span T A (N : Set V) x hxN
  rw [Submodule.span_eq] at hs
  have hcop : Ideal.span {(s : R)} ⊔ Ideal.span {c} = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    have hP0 : P ≠ ⊥ := by
      intro hbot
      have hs0 : (s : R) = 0 := Ideal.mem_bot.mp (hbot ▸ le_sup_left.trans hle
        (Ideal.mem_span_singleton_self (s : R)))
      exact nonZeroDivisors.ne_zero
        (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S s.property) hs0
    let v : HeightOneSpectrum R := ⟨P, hP.isPrime, hP0⟩
    have hcv : c ∈ v.asIdeal := le_sup_right.trans hle (Ideal.mem_span_singleton_self c)
    have hsv : (s : R) ∈ v.asIdeal := le_sup_left.trans hle (Ideal.mem_span_singleton_self (s : R))
    exact ((HeightOneSpectrum.mem_semilocalSubmonoid_iff.mp s.property).2 v (hS v hcv)) hsv
  have h1 : (1 : R) ∈ Ideal.span {(s : R)} ⊔ Ideal.span {c} := hcop ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at h1
  obtain ⟨u, hu, w, hw, huw⟩ := h1
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hu
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hw
  have hx_eq : x = a • ((s : R) • x) + b • (c • x) := by
    rw [smul_smul, smul_smul, ← add_smul, ha, hb, huw, one_smul]
  rw [hx_eq]
  exact N.add_mem (N.smul_mem a hs) (N.smul_mem b (hc x hxM))

end SemilocalSpan

end Submodule
