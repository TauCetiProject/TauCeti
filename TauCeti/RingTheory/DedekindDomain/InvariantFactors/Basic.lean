/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.Algebra.Module.Lattice
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.InvariantFactors.Local
import TauCeti.RingTheory.DedekindDomain.InvariantFactors.Semilocal
import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime
import TauCeti.RingTheory.DedekindDomain.PseudoBasis
import TauCeti.RingTheory.Localization.AsSubring

/-!
# Simultaneous pseudo-bases and invariant factors over a Dedekind domain

Given two full `R`-lattices `N ≤ M` in a finite-dimensional `K`-vector space `V` over the
fraction field `K` of a Dedekind domain `R`, there exist a `K`-basis `b` of `V`, nonzero
fractional ideals `𝔞 i`, and nonzero integral ideals `𝔡 0 ∣ 𝔡 1 ∣ ⋯ ∣ 𝔡 (n - 1)` such that
`M = ⊕ i, 𝔞 i • b i` and `N = ⊕ i, 𝔡 i • 𝔞 i • b i` (`Submodule.exists_pseudoBasis_pair_of_le`).
Without the inclusion `N ≤ M`, any two full lattices `(M, N)` admit a simultaneous pseudo-basis
`M = ⊕ i, 𝔞 i • b i`, `N = ⊕ i, 𝔟 i • b i` whose fractional invariant factors `𝔟 i * (𝔞 i)⁻¹`
are antitone (`Submodule.exists_pseudoBasis_pair`). Uniqueness of the invariant factors and the
quotient decomposition `M ⧸ N ≃ₗ[R] ∏ i, (R ⧸ 𝔡 i)` appear in
`TauCeti.RingTheory.DedekindDomain.InvariantFactors.Uniqueness`.

## Main results

* `Submodule.exists_pseudoBasis_pair_of_le`: simultaneous pseudo-basis and integral invariant
  factors `𝔡 0 ∣ 𝔡 1 ∣ ⋯ ∣ 𝔡 (n - 1)` for full lattices `N ≤ M`.
* `Submodule.exists_pseudoBasis_pair`: simultaneous pseudo-basis for an arbitrary pair `(M, N)` of
  full lattices, with antitone fractional invariant factors `𝔟 i * (𝔞 i)⁻¹`.

## Implementation notes

When `R` is not a field, choosing `c ≠ 0` with `c • M ≤ N` and inverting all nonzero elements of
`R` outside the finitely many height-one primes dividing `(c)` yields a principal ideal domain `A`.
Applying `Submodule.exists_basis_dvd_of_isPrincipalIdealRing` over `A` and splitting off the last
basis vector (corresponding to the largest divisor `d (Fin.last n)`) via
`Submodule.exists_apply_eq_one_forall_smul_mem` preserves both `M` and `N` on the complementary
line, reducing the rank by one. The divisibility chain at each prime is checked by localizing to
a discrete valuation ring and reducing to
`Submodule.associated_of_span_eq_of_isDiscreteValuationRing`.

## References

* H. Cohen, *Advanced Topics in Computational Number Theory*, Graduate Texts in Mathematics 193,
  Springer, 2000, Section 1.7 (Smith normal form and invariant factors over Dedekind domains).
* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021, §9.3.
-/

public section

open IsDedekindDomain Module Submodule
open scoped nonZeroDivisors

namespace Submodule

section SimultaneousPseudoBasis

variable {R K V : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

omit [IsDedekindDomain R] in
/-- Extending `A`-spans of `M'` and `N'` inside `V' = ker f` to `(e j.castSucc)` and
`d j.castSucc • (e j.castSucc)`. -/
private theorem span_ker_semilocal_eq {n : ℕ} (M N : Submodule R V)
    (S : Finset (HeightOneSpectrum R))
    (e : Basis (Fin (n + 1))
      (Localization.subalgebra.ofField K (HeightOneSpectrum.semilocalSubmonoid S)
        (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S))
      (Submodule.span
        (Localization.subalgebra.ofField K (HeightOneSpectrum.semilocalSubmonoid S)
          (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S))
        (M : Set V)))
    (eK : Basis (Fin (n + 1)) K V) (heK : ∀ i, eK i = (e i : V))
    (d : Fin (n + 1) →
      Localization.subalgebra.ofField K (HeightOneSpectrum.semilocalSubmonoid S)
        (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S))
    (hd0 : ∀ i, d i ≠ 0)
    (hspan_M : Submodule.span
      (Localization.subalgebra.ofField K (HeightOneSpectrum.semilocalSubmonoid S)
        (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S))
      (M : Set V) =
      Submodule.span
        (Localization.subalgebra.ofField K (HeightOneSpectrum.semilocalSubmonoid S)
          (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S))
        (Set.range fun i ↦ (e i : V)))
    (hspan_N : Submodule.span
      (Localization.subalgebra.ofField K (HeightOneSpectrum.semilocalSubmonoid S)
        (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S))
      (N : Set V) =
      Submodule.span
        (Localization.subalgebra.ofField K (HeightOneSpectrum.semilocalSubmonoid S)
          (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S))
        (Set.range fun i ↦ d i • (e i : V))) :
    let f := eK.coord (Fin.last n)
    let V' := LinearMap.ker f
    let M' : Submodule R V' := M.comap (V'.subtype.restrictScalars R)
    let N' : Submodule R V' := N.comap (V'.subtype.restrictScalars R)
    let T := HeightOneSpectrum.semilocalSubmonoid S
    let A := Localization.subalgebra.ofField K T
      (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S)
    ∃ (b' : Basis (Fin n) K V'), (∀ j, (b' j : V) = (e j.castSucc : V)) ∧
      Submodule.span A (M' : Set V') = Submodule.span A (Set.range b') ∧
      Submodule.span A (N' : Set V') =
        Submodule.span A (Set.range fun j ↦ d j.castSucc • b' j) := by
  intro f V' M' N' T A
  have hf_e (i : Fin (n + 1)) : f (e i : V) = if i = Fin.last n then 1 else 0 := by
    simp only [f, ← heK, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  have he'_ker (j : Fin n) : (e j.castSucc : V) ∈ V' := by
    rw [LinearMap.mem_ker, hf_e, ite_eq_right]
    intro h
    exact absurd h (Fin.castSucc_ne_last j)
  let e'V : Fin n → V' := fun j ↦ ⟨(e j.castSucc : V), he'_ker j⟩
  have hli_e' : LinearIndependent K e'V := by
    refine LinearIndependent.of_comp V'.subtype ?_
    simpa [e'V, Function.comp_def, ← heK] using
      eK.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective n)
  have hsp_e' : ⊤ ≤ Submodule.span K (Set.range e'V) := by
    intro x _
    have hx_sum : x = ∑ j : Fin n, eK.repr (x : V) j.castSucc • e'V j := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      conv_lhs => rw [← eK.sum_repr (x : V), Fin.sum_univ_castSucc]
      have hlast : eK.repr (x : V) (Fin.last n) = 0 := LinearMap.mem_ker.mp x.property
      simp [hlast, e'V, heK]
    rw [hx_sum]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)
  let b' : Basis (Fin n) K V' := Basis.mk hli_e' hsp_e'
  have hb' (j : Fin n) : (b' j : V) = (e j.castSucc : V) := by
    simp [b', Basis.mk_apply, e'V]
  refine ⟨b', hb', ?_, ?_⟩
  · apply le_antisymm
    · refine span_le.mpr fun x hx ↦ ?_
      have hxA : (x : V) ∈ Submodule.span A (Set.range fun i ↦ (e i : V)) :=
        hspan_M ▸ subset_span hx
      obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hxA
      have hlast : coeff (Fin.last n) = 0 := by
        have hf0 := congrArg f hcoeff
        rw [LinearMap.mem_ker.mp x.property, map_sum] at hf0
        have hsum : (∑ i : Fin (n + 1), f (coeff i • (e i : V))) = (coeff (Fin.last n) : K) := by
          have hfi (i : Fin (n + 1)) :
              f (coeff i • (e i : V)) = if i = Fin.last n then (coeff i : K) else 0 := by
            rw [Subalgebra.smul_def, map_smul, hf_e, smul_eq_mul]
            split_ifs with hi <;> simp
          simp only [hfi, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsum] at hf0
        exact Subtype.ext hf0
      have hx_eq : x = ∑ j : Fin n, coeff j.castSucc • b' j := by
        apply Subtype.ext
        rw [Submodule.coe_sum, ← hcoeff, Fin.sum_univ_castSucc, hlast, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change coeff j.castSucc • (e j.castSucc : V) = coeff j.castSucc • (b' j : V)
        rw [hb']
      rw [hx_eq]
      exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)
    · refine span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have hmem : (b' j : V) ∈ Submodule.span A (M : Set V) := by
        rw [hspan_M]
        exact subset_span ⟨j.castSucc, (hb' j).symm⟩
      obtain ⟨s, hs⟩ := multiple_mem_span_of_mem_localization_span T A (M : Set V) (b' j : V) hmem
      rw [Submodule.span_eq] at hs
      have hsM' : (s : R) • b' j ∈ M' := hs
      have hu : IsUnit (algebraMap R A (s : R)) := IsLocalization.map_units A s
      let u : Aˣ := hu.unit
      have hsm : ((u⁻¹ : Aˣ) : A) • ((s : R) • b' j) = b' j := by
        rw [← IsScalarTower.algebraMap_smul A (s : R), smul_smul, ← IsUnit.unit_spec hu,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      exact hsm ▸ Submodule.smul_mem (Submodule.span A (M' : Set V')) ((u⁻¹ : Aˣ) : A)
        (subset_span hsM')
  · apply le_antisymm
    · refine span_le.mpr fun x hx ↦ ?_
      have hxA : (x : V) ∈ Submodule.span A (Set.range fun i ↦ d i • (e i : V)) :=
        hspan_N ▸ subset_span hx
      obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hxA
      have hlast : coeff (Fin.last n) = 0 := by
        have hf0 := congrArg f hcoeff
        rw [LinearMap.mem_ker.mp x.property, map_sum] at hf0
        have hsum : (∑ i : Fin (n + 1), f (coeff i • (d i • (e i : V)))) =
            ((coeff (Fin.last n) * d (Fin.last n) : A) : K) := by
          have hfi (i : Fin (n + 1)) :
              f (coeff i • (d i • (e i : V))) =
                if i = Fin.last n then ((coeff i * d i : A) : K) else 0 := by
            rw [smul_smul, Subalgebra.smul_def, map_smul, hf_e, smul_eq_mul]
            split_ifs with hi <;> simp [Subalgebra.coe_mul]
          simp [hfi]
        rw [hsum] at hf0
        have hmul0 : coeff (Fin.last n) * d (Fin.last n) = 0 := Subtype.ext hf0
        exact (mul_eq_zero.mp hmul0).resolve_right (hd0 (Fin.last n))
      have hx_eq : x = ∑ j : Fin n, coeff j.castSucc • (d j.castSucc • b' j) := by
        apply Subtype.ext
        rw [Submodule.coe_sum, ← hcoeff, Fin.sum_univ_castSucc, hlast, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change coeff j.castSucc • d j.castSucc • (e j.castSucc : V) =
          coeff j.castSucc • d j.castSucc • (b' j : V)
        rw [hb']
      rw [hx_eq]
      exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)
    · refine span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have hmem : (d j.castSucc • b' j : V) ∈ Submodule.span A (N : Set V) := by
        rw [hspan_N]
        refine subset_span ⟨j.castSucc, ?_⟩
        change d j.castSucc • (e j.castSucc : V) = d j.castSucc • (b' j : V)
        rw [hb']
      obtain ⟨s, hs⟩ := multiple_mem_span_of_mem_localization_span T A (N : Set V)
        (d j.castSucc • b' j : V) hmem
      rw [Submodule.span_eq] at hs
      have hsN' : (s : R) • (d j.castSucc • b' j) ∈ N' := hs
      have hu : IsUnit (algebraMap R A (s : R)) := IsLocalization.map_units A s
      let u : Aˣ := hu.unit
      have hsm : ((u⁻¹ : Aˣ) : A) • ((s : R) • (d j.castSucc • b' j)) = d j.castSucc • b' j := by
        rw [← IsScalarTower.algebraMap_smul A (s : R), smul_smul, ← IsUnit.unit_spec hu,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      dsimp only
      exact hsm ▸ Submodule.smul_mem (Submodule.span A (N' : Set V')) ((u⁻¹ : Aˣ) : A)
        (subset_span hsN')

/-- Checking the last divisibility `𝔡' i ∣ 𝔡_last` in the inductive construction of a
simultaneous pseudo-basis by testing multiplicities at every height-one prime `w`. -/
private theorem dvd_last_of_snoc_atPrime {n : ℕ} (M N : Submodule R V)
    {c : R} (hc0 : c ≠ 0) (hc : ∀ m ∈ M, c • m ∈ N) (S : Finset (HeightOneSpectrum R))
    (hS : ∀ v : HeightOneSpectrum R, c ∈ v.asIdeal → v ∈ S)
    (e : Basis (Fin (n + 1))
      (Localization.subalgebra.ofField K (HeightOneSpectrum.semilocalSubmonoid S)
        (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S))
      (Submodule.span
        (Localization.subalgebra.ofField K (HeightOneSpectrum.semilocalSubmonoid S)
          (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S))
        (M : Set V)))
    (eK : Basis (Fin (n + 1)) K V) (heK : ∀ i, eK i = (e i : V))
    (d : Fin (n + 1) →
      Localization.subalgebra.ofField K (HeightOneSpectrum.semilocalSubmonoid S)
        (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S))
    (hd0 : ∀ i, d i ≠ 0) (hdchain : ∀ ⦃i j : Fin (n + 1)⦄, i ≤ j → d i ∣ d j)
    (hspan_M : Submodule.span
      (Localization.subalgebra.ofField K (HeightOneSpectrum.semilocalSubmonoid S)
        (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S))
      (M : Set V) =
      Submodule.span
        (Localization.subalgebra.ofField K (HeightOneSpectrum.semilocalSubmonoid S)
          (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S))
        (Set.range fun i ↦ (e i : V)))
    (hspan_N : Submodule.span
      (Localization.subalgebra.ofField K (HeightOneSpectrum.semilocalSubmonoid S)
        (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S))
      (N : Set V) =
      Submodule.span
        (Localization.subalgebra.ofField K (HeightOneSpectrum.semilocalSubmonoid S)
          (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S))
        (Set.range fun i ↦ d i • (e i : V)))
    (b' : Basis (Fin n) K (LinearMap.ker (eK.coord (Fin.last n))))
    (𝔞' : Fin n → FractionalIdeal R⁰ K) (𝔡' : Fin n → Ideal R)
    (h𝔞'0 : ∀ i, 𝔞' i ≠ 0) (h𝔡'0 : ∀ i, 𝔡' i ≠ ⊥)
    (h𝔡'chain : ∀ ⦃i j : Fin n⦄, i ≤ j → 𝔡' i ∣ 𝔡' j)
    (hM' : ∀ x : LinearMap.ker (eK.coord (Fin.last n)),
      (x : V) ∈ M ↔ ∀ i, b'.repr x i ∈ 𝔞' i)
    (hN' : ∀ x : LinearMap.ker (eK.coord (Fin.last n)),
      (x : V) ∈ N ↔ ∀ i, b'.repr x i ∈ (𝔡' i : FractionalIdeal R⁰ K) * 𝔞' i)
    {I_M' I_N' : FractionalIdeal R⁰ K} (hIM'0 : I_M' ≠ 0) (hIN'0 : I_N' ≠ 0)
    (hIM'_coe : (I_M' : Submodule R K) = M.map ((eK.coord (Fin.last n)).restrictScalars R))
    (hIN'_coe : (I_N' : Submodule R K) = N.map ((eK.coord (Fin.last n)).restrictScalars R))
    {𝔡_last : Ideal R} (h𝔡_last0 : 𝔡_last ≠ ⊥)
    (h𝔡_last : (𝔡_last : FractionalIdeal R⁰ K) = I_N' * I_M'⁻¹) :
    ∀ i : Fin n, 𝔡' i ∣ 𝔡_last := by
  classical
  let f := eK.coord (Fin.last n)
  let T := HeightOneSpectrum.semilocalSubmonoid S
  let A := Localization.subalgebra.ofField K T
    (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S)
  have hf_e (j : Fin (n + 1)) : f (e j : V) = if j = Fin.last n then 1 else 0 := by
    simp only [f, ← heK, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  intro i
  rw [Ideal.dvd_iff_forall_count_le K (h𝔡'0 i) h𝔡_last0]
  intro w
  by_cases hw : w ∈ S
  · let O := Localization.subalgebra.ofField K w.asIdeal.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K w.asIdeal)
    have : IsDiscreteValuationRing O :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R w.ne_bot O
    have : IsFractionRing O K := Localization.subalgebra.isFractionRing_ofField K _ _
    have hAO : A ≤ O := fun z hz ↦ by
      rw [Localization.subalgebra.mem_ofField_iff] at hz ⊢
      obtain ⟨r, s, hsT, rfl⟩ := hz
      exact ⟨r, s, (HeightOneSpectrum.mem_semilocalSubmonoid_iff.mp hsT).2 w hw, rfl⟩
    let toO : A →+* O := Subalgebra.inclusion hAO
    have hspan_O_of_A (J : Set K) {t : K} (ht : Submodule.span A J = Submodule.span A {t}) :
        Submodule.span O J = Submodule.span O {t} := by
      apply le_antisymm
      · refine span_le.mpr fun z hz ↦ ?_
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (ht ▸ subset_span hz)
        exact Submodule.mem_span_singleton.mpr ⟨toO a, by simpa [toO, Algebra.smul_def] using ha⟩
      · refine span_le.mpr ?_
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst z
        have ht_mem : t ∈ Submodule.span A J := ht.symm ▸ subset_span (Set.mem_singleton t)
        obtain ⟨s, hsJ, hst⟩ := Submodule.mem_span_finite_of_mem_span ht_mem
        obtain ⟨coeff, _, hcoeff⟩ := Submodule.mem_span_finset.mp hst
        refine span_mono hsJ ?_
        rw [← hcoeff]
        exact sum_mem fun x hx ↦ Submodule.smul_mem _ (toO (coeff x)) (subset_span hx)
    have hIM_A : Submodule.span A (I_M' : Set K) = Submodule.span A {1} := by
      apply le_antisymm
      · refine span_le.mpr fun z hz ↦ ?_
        have hz' : z ∈ M.map ((eK.coord (Fin.last n)).restrictScalars R) := by
          rwa [← hIM'_coe]
        obtain ⟨m, hmM, rfl⟩ := Submodule.mem_map.mp hz'
        obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp
          (hspan_M ▸ subset_span hmM)
        rw [← hcoeff, map_sum]
        have hsum : (∑ j : Fin (n + 1), f (coeff j • (e j : V))) =
            (coeff (Fin.last n) : A) • (1 : K) := by
          have hfi (j : Fin (n + 1)) :
              f (coeff j • (e j : V)) = if j = Fin.last n then (coeff j : K) else 0 := by
            rw [Subalgebra.smul_def, map_smul, hf_e, smul_eq_mul]
            split_ifs with hj <;> simp
          simp only [hfi, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Algebra.smul_def,
            mul_one]
          rfl
        exact hsum ▸ Submodule.mem_span_singleton.mpr ⟨coeff (Fin.last n), rfl⟩
      · refine span_le.mpr ?_
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst z
        have hf_map : Submodule.map (f.restrictScalars A) (Submodule.span A (M : Set V)) ≤
            Submodule.span A (I_M' : Set K) := by
          rw [Submodule.map_span, Submodule.span_le]
          rintro _ ⟨m, hm, rfl⟩
          refine subset_span ?_
          change f m ∈ (I_M' : Submodule R K)
          rw [hIM'_coe]
          exact Submodule.mem_map_of_mem hm
        have hf1 : f (e (Fin.last n) : V) = 1 := by simp [hf_e]
        exact hf1 ▸ hf_map (Submodule.mem_map_of_mem (e (Fin.last n)).property)
    have hIN_A : Submodule.span A (I_N' : Set K) = Submodule.span A {(d (Fin.last n) : K)} := by
      apply le_antisymm
      · refine span_le.mpr fun z hz ↦ ?_
        have hz' : z ∈ N.map ((eK.coord (Fin.last n)).restrictScalars R) := by
          rwa [← hIN'_coe]
        obtain ⟨m, hmN, rfl⟩ := Submodule.mem_map.mp hz'
        obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp
          (hspan_N ▸ subset_span hmN)
        rw [← hcoeff, map_sum]
        have hsum : (∑ j : Fin (n + 1), f (coeff j • (d j • (e j : V)))) =
            coeff (Fin.last n) • (d (Fin.last n) : K) := by
          have hf_d (j : Fin (n + 1)) :
              f (coeff j • (d j • (e j : V))) =
                if j = Fin.last n then (coeff j : K) * (d j : K) else 0 := by
            rw [smul_smul, Subalgebra.smul_def, map_smul, hf_e, smul_eq_mul]
            split_ifs with hj <;> simp [Subalgebra.coe_mul]
          simp only [hf_d, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Algebra.smul_def]
          rfl
        exact hsum ▸ Submodule.mem_span_singleton.mpr ⟨coeff (Fin.last n), rfl⟩
      · refine span_le.mpr ?_
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst z
        have hmem_N : d (Fin.last n) • (e (Fin.last n) : V) ∈ Submodule.span A (N : Set V) :=
          hspan_N ▸ subset_span ⟨Fin.last n, rfl⟩
        have hf_map : Submodule.map (f.restrictScalars A) (Submodule.span A (N : Set V)) ≤
            Submodule.span A (I_N' : Set K) := by
          rw [Submodule.map_span, Submodule.span_le]
          rintro _ ⟨m, hm, rfl⟩
          refine subset_span ?_
          change f m ∈ (I_N' : Submodule R K)
          rw [hIN'_coe]
          exact Submodule.mem_map_of_mem hm
        have hfd : f (d (Fin.last n) • (e (Fin.last n) : V)) = (d (Fin.last n) : K) := by
          simp [Subalgebra.smul_def, hf_e]
        exact hfd ▸ hf_map (Submodule.mem_map_of_mem hmem_N)
    have hdlastK0 : (d (Fin.last n) : K) ≠ 0 := fun h0 ↦
      hd0 (Fin.last n) (Subtype.ext (by simpa using h0))
    have hcnt_last : FractionalIdeal.count K w (𝔡_last : FractionalIdeal R⁰ K) =
        FractionalIdeal.count K w (FractionalIdeal.spanSingleton R⁰ (d (Fin.last n) : K)) := by
      rw [h𝔡_last, FractionalIdeal.count_mul K w hIN'0 (inv_ne_zero hIM'0),
        FractionalIdeal.count_inv,
        w.count_eq_count_spanSingleton_of_span_atPrime_eq hIM'0 one_ne_zero
          (hspan_O_of_A _ hIM_A),
        w.count_eq_count_spanSingleton_of_span_atPrime_eq hIN'0 hdlastK0
          (hspan_O_of_A _ hIN_A)]
      simp [FractionalIdeal.count_one]
    -- Compare `(M', N')` inside `V' = ker f` over `O`.
    let V' := LinearMap.ker f
    let M' : Submodule R V' := M.comap (V'.subtype.restrictScalars R)
    let N' : Submodule R V' := N.comap (V'.subtype.restrictScalars R)
    obtain ⟨b'_e, _, hM'_A, hN'_A⟩ :=
      span_ker_semilocal_eq M N S e eK heK d hd0 hspan_M hspan_N
    have hspan_VO_of_A (L : Submodule R V') (g : Fin n → V')
        (hLA : Submodule.span A (L : Set V') = Submodule.span A (Set.range g)) :
        Submodule.span O (L : Set V') = Submodule.span O (Set.range g) := by
      have hsmul (a : A) (x : V') : toO a • x = a • x := Subtype.ext rfl
      apply le_antisymm
      · refine span_le.mpr fun x hx ↦ ?_
        obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp
          (hLA ▸ subset_span hx)
        rw [← hcoeff]
        exact sum_mem fun j _ ↦ by
          rw [← hsmul (coeff j) (g j)]
          exact Submodule.smul_mem _ (toO (coeff j)) (subset_span ⟨j, rfl⟩)
      · refine span_le.mpr ?_
        rintro _ ⟨j, rfl⟩
        have hj_mem : g j ∈ Submodule.span A (L : Set V') := hLA.symm ▸ subset_span ⟨j, rfl⟩
        obtain ⟨s, hsL, hsg⟩ := Submodule.mem_span_finite_of_mem_span hj_mem
        obtain ⟨coeff, _, hcoeff⟩ := Submodule.mem_span_finset.mp hsg
        refine span_mono hsL ?_
        rw [← hcoeff]
        exact sum_mem fun x hx ↦ by
          rw [← hsmul (coeff x) x]
          exact Submodule.smul_mem _ (toO (coeff x)) (subset_span hx)
    have hM'_O1 : Submodule.span O (M' : Set V') = Submodule.span O (Set.range b'_e) :=
      hspan_VO_of_A M' b'_e hM'_A
    have hN'_O1 : Submodule.span O (N' : Set V') =
        Submodule.span O (Set.range fun j ↦ toO (d j.castSucc) • b'_e j) := by
      have h : (Set.range fun j ↦ d j.castSucc • b'_e j) =
          (Set.range fun j ↦ toO (d j.castSucc) • b'_e j) :=
        congrArg Set.range (funext fun _ ↦ Subtype.ext rfl)
      exact hspan_VO_of_A N' _ (h ▸ hN'_A)
    choose a' ha'0 hspan_a' using fun j ↦ w.exists_span_atPrime_eq_span_singleton (𝔞' j) (h𝔞'0 j)
    choose d'_O hd'_O0 hspan_d' using fun j ↦
      w.exists_span_coeIdeal_atPrime_eq_span_singleton K (𝔡' j) (h𝔡'0 j)
    let u' : Fin n → Kˣ := fun j ↦ Units.mk0 (a' j) (ha'0 j)
    let b'' := b'.unitsSMul u'
    have hb'' (j : Fin n) : b'' j = a' j • b' j := by
      dsimp only [b'', u']
      rw [Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0]
    have hM'_O2 : Submodule.span O (M' : Set V') = Submodule.span O (Set.range b'') := by
      have h := span_subalgebra_eq_span_range O M' b' 𝔞' hM' a' hspan_a'
      simpa [← hb''] using h
    have hN'_O2 : Submodule.span O (N' : Set V') =
        Submodule.span O (Set.range fun j ↦ d'_O j • b'' j) := by
      have hmul (j : Fin n) :
          Submodule.span O
              (((𝔡' j : FractionalIdeal R⁰ K) * 𝔞' j : FractionalIdeal R⁰ K) : Set K) =
            Submodule.span O {algebraMap O K (d'_O j) * a' j} :=
        FractionalIdeal.span_mul_eq_span_singleton O (𝔡' j : FractionalIdeal R⁰ K) (𝔞' j)
          (hspan_d' j) (hspan_a' j)
      have h := span_subalgebra_eq_span_range O N' b'
        (fun j ↦ (𝔡' j : FractionalIdeal R⁰ K) * 𝔞' j) hN'
        (fun j ↦ algebraMap O K (d'_O j) * a' j) hmul
      have hrange : (Set.range fun j ↦ (algebraMap O K (d'_O j) * a' j) • b' j) =
          Set.range fun j ↦ d'_O j • b'' j := by
        refine congrArg Set.range (funext fun j ↦ ?_)
        rw [hb'', Subalgebra.smul_def, smul_smul]
        rfl
      exact hrange ▸ h
    have htoO0 (j : Fin n) : toO (d j.castSucc) ≠ 0 := fun h0 ↦
      hd0 j.castSucc (Subtype.ext (by simpa [toO] using congrArg (algebraMap O K) h0))
    have htoO_chain : ∀ ⦃j k : Fin n⦄, j ≤ k → toO (d j.castSucc) ∣ toO (d k.castSucc) :=
      fun j k hjk ↦ map_dvd toO (hdchain (Fin.castSucc_le_castSucc_iff.mpr hjk))
    have hd'_O_chain : ∀ ⦃j k : Fin n⦄, j ≤ k → d'_O j ∣ d'_O k := fun j k hjk ↦ by
      have hle : (𝔡' k : FractionalIdeal R⁰ K) ≤ (𝔡' j : FractionalIdeal R⁰ K) :=
        (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr (Ideal.dvd_iff_le.mp (h𝔡'chain hjk))
      have hk_mem : algebraMap O K (d'_O k) ∈ Submodule.span O {algebraMap O K (d'_O j)} := by
        rw [← hspan_d' j]
        exact span_mono hle (hspan_d' k ▸ subset_span (Set.mem_singleton _))
      obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hk_mem
      exact ⟨q, IsFractionRing.injective O K (by rw [← hq, Algebra.smul_def, map_mul, mul_comm])⟩
    have hassoc := associated_of_span_eq_of_isDiscreteValuationRing b'' b'_e d'_O
      (fun j ↦ toO (d j.castSucc)) hd'_O0 htoO0 hd'_O_chain htoO_chain
      (hM'_O2.symm.trans hM'_O1) (hN'_O2.symm.trans hN'_O1)
    have hdvd_O : d'_O i ∣ toO (d (Fin.last n)) :=
      (hassoc i).dvd.trans (map_dvd toO (hdchain (Fin.le_last i.castSucc)))
    obtain ⟨q, hq⟩ := hdvd_O
    have hcnt_i : FractionalIdeal.count K w (𝔡' i : FractionalIdeal R⁰ K) =
        FractionalIdeal.count K w (FractionalIdeal.spanSingleton R⁰ (algebraMap O K (d'_O i))) :=
      w.count_eq_count_spanSingleton_of_span_atPrime_eq
        (FractionalIdeal.coeIdeal_ne_zero.mpr (h𝔡'0 i))
        ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr (hd'_O0 i)) (hspan_d' i)
    rw [hcnt_i, hcnt_last, FractionalIdeal.count_spanSingleton_eq_neg_log_valuation,
      FractionalIdeal.count_spanSingleton_eq_neg_log_valuation]
    have hint : (w.valuation K).Integers O := w.integers_valuation_of_isLocalizationAtPrime O
    have hval_le :
        w.valuation K (d (Fin.last n) : K) ≤ w.valuation K (algebraMap O K (d'_O i)) := by
      have hqK : (d (Fin.last n) : K) = algebraMap O K (d'_O i) * algebraMap O K q := by
        have h := congrArg (algebraMap O K) hq
        simpa [toO, map_mul] using h
      rw [hqK, map_mul]
      exact mul_le_of_le_one_right' (hint.map_le_one q)
    have hlog := (WithZero.log_le_log ((Valuation.ne_zero_iff (w.valuation K)).mpr hdlastK0)
      ((Valuation.ne_zero_iff (w.valuation K)).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr (hd'_O0 i)))).mpr hval_le
    omega
  · have hcw : c ∉ w.asIdeal := fun hcw ↦ hw (hS w hcw)
    have hcle : FractionalIdeal.spanSingleton R⁰ (algebraMap R K c) ≤
        (𝔡' i : FractionalIdeal R⁰ K) := by
      have hmul : FractionalIdeal.spanSingleton R⁰ (algebraMap R K c) * 𝔞' i ≤
          (𝔡' i : FractionalIdeal R⁰ K) * 𝔞' i := by
        rw [FractionalIdeal.spanSingleton_mul_le_iff]
        intro t ht
        have htM : (t • b' i : V) ∈ M := (hM' (t • b' i)).mpr fun j ↦ by
          rw [map_smul, b'.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
            Finsupp.single_apply]
          split_ifs with h
          · exact h ▸ ht
          · exact (𝔞' j).zero_mem
        have htN : c • (t • (b' i : V)) ∈ N := hc _ htM
        have hct_eq : c • (t • (b' i : V)) =
            (((algebraMap R K c * t) • b' i : LinearMap.ker f) : V) := by
          rw [← algebraMap_smul K c, smul_smul]; rfl
        have htN' : ((algebraMap R K c * t) • b' i : LinearMap.ker f) ∈
            N.comap ((LinearMap.ker f).subtype.restrictScalars R) := by
          change (((algebraMap R K c * t) • b' i : LinearMap.ker f) : V) ∈ N
          simpa [hct_eq] using htN
        have hrep := (hN' ((algebraMap R K c * t) • b' i)).mp htN' i
        simpa [map_smul, b'.repr_self] using hrep
      have ha_inv := mul_le_mul_left hmul (𝔞' i)⁻¹
      simpa [mul_assoc, mul_inv_cancel₀ (h𝔞'0 i)] using ha_inv
    have hcK : algebraMap R K c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hc0
    have hcnt0 : FractionalIdeal.count K w (𝔡' i : FractionalIdeal R⁰ K) ≤ 0 := by
      calc FractionalIdeal.count K w (𝔡' i : FractionalIdeal R⁰ K)
          ≤ FractionalIdeal.count K w (FractionalIdeal.spanSingleton R⁰ (algebraMap R K c)) :=
            FractionalIdeal.count_mono K w (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hcK) hcle
        _ = 0 := FractionalIdeal.count_spanSingleton_algebraMap_eq_zero_of_notMem K w hcw
    have hnn : 0 ≤ FractionalIdeal.count K w (𝔡' i : FractionalIdeal R⁰ K) :=
      FractionalIdeal.count_coeIdeal_nonneg K w (𝔡' i)
    have hnn_last : 0 ≤ FractionalIdeal.count K w (𝔡_last : FractionalIdeal R⁰ K) :=
      FractionalIdeal.count_coeIdeal_nonneg K w 𝔡_last
    omega

omit [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V] in
/-- Induction on `k = Module.finrank K V` for `Submodule.exists_pseudoBasis_pair_of_le`. -/
private theorem exists_pseudoBasis_pair_of_le_aux :
    ∀ (k : ℕ) {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
      (M N : Submodule R V), N ≤ M → M.FG → N.FG → Submodule.span K (N : Set V) = ⊤ →
      Module.finrank K V = k →
      ∃ (b : Basis (Fin k) K V) (𝔞 : Fin k → FractionalIdeal R⁰ K) (𝔡 : Fin k → Ideal R),
        (∀ i, 𝔞 i ≠ 0) ∧ (∀ i, 𝔡 i ≠ ⊥) ∧ (∀ ⦃i j⦄, i ≤ j → 𝔡 i ∣ 𝔡 j) ∧
        (∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ 𝔞 i) ∧
        (∀ x, x ∈ N ↔ ∀ i, b.repr x i ∈ (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i) := by
  intro k
  induction k with
  | zero =>
    intro V _ _ _ _ M N _ _ hN hspan hk
    have : FiniteDimensional K V := Module.finite_def.mpr
      ⟨hN.choose, by rw [← Submodule.span_span_of_tower R, hN.choose_spec, hspan]⟩
    have hsub : Subsingleton V := (finrank_zero_iff_forall_zero.mp hk) |> fun h ↦ ⟨fun x y ↦ by
      rw [← sub_eq_zero, h (x - y)]⟩
    exact ⟨Basis.empty V, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun x ↦ ⟨fun _ i ↦ i.elim0, fun _ ↦ Subsingleton.elim x 0 ▸ M.zero_mem⟩,
      fun x ↦ ⟨fun _ i ↦ i.elim0, fun _ ↦ Subsingleton.elim x 0 ▸ N.zero_mem⟩⟩
  | succ n ih =>
    intro V _ _ _ _ M N hNM hM hN hspan hk
    classical
    have hspanM : Submodule.span K (M : Set V) = ⊤ :=
      top_le_iff.mp (hspan.symm.le.trans (span_mono hNM))
    by_cases hR : IsField R
    · -- When `R` is a field, `algebraMap R K` is surjective, so `N = M = ⊤`.
      have hsurj : Function.Surjective (algebraMap R K) := fun z ↦ by
        obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq R⁰ z
        have hs0 : (s : R) ≠ 0 := nonZeroDivisors.ne_zero s.property
        obtain ⟨t, ht⟩ := hR.mul_inv_cancel hs0
        refine ⟨a * t, ?_⟩
        rw [IsFractionRing.mk'_eq_div, map_mul, div_eq_mul_inv]
        congr 1
        exact (inv_eq_of_mul_eq_one_right (by rw [← map_mul, ht, map_one])).symm
      have hNtop : N = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hxK : x ∈ Submodule.span K (N : Set V) := hspan ▸ Submodule.mem_top
        let L : Submodule K V :=
          { carrier := (N : Set V)
            add_mem' := N.add_mem
            zero_mem' := N.zero_mem
            smul_mem' := fun k y hy ↦ by
              obtain ⟨r, rfl⟩ := hsurj k
              rw [algebraMap_smul]
              exact N.smul_mem r hy }
        exact (Submodule.span_le (p := L)).mpr (fun _ h ↦ h) hxK
      have hMtop : M = ⊤ := eq_top_iff.mpr (fun x _ ↦ hNM (hNtop ▸ Submodule.mem_top))
      obtain ⟨b, J, hJ, hb⟩ := M.exists_pseudoBasis (ι := Fin (n + 1)) hM hspanM (by simp [hk])
      refine ⟨b, fun i ↦ (J i : FractionalIdeal R⁰ K), fun _ ↦ ⊤,
        fun i ↦ FractionalIdeal.coeIdeal_ne_zero.mpr (hJ i), fun _ ↦ top_ne_bot,
        fun _ _ _ ↦ dvd_rfl, fun x ↦ ?_, fun x ↦ ?_⟩
      · simpa [FractionalIdeal.mem_coeSubmodule] using hb x
      · simp only [FractionalIdeal.coeIdeal_top, one_mul, hNtop, Submodule.mem_top, true_iff]
        have hxM : x ∈ M := hMtop ▸ Submodule.mem_top
        intro i
        simpa [FractionalIdeal.mem_coeSubmodule] using (hb x).mp hxM i
    · -- General case: localize outside the finitely many primes dividing a multiplier `c` of `M`
      -- into `N`.
      obtain ⟨c, hc0, hcM⟩ := Submodule.IsLattice.exists_ne_zero_forall_smul_mem K N hspan hM
      have hfin : {v : HeightOneSpectrum R | v.asIdeal ∣ Ideal.span {c}}.Finite :=
        Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr hc0)
      let S : Finset (HeightOneSpectrum R) := hfin.toFinset
      have hS : ∀ v : HeightOneSpectrum R, c ∈ v.asIdeal → v ∈ S := fun v hv ↦
        hfin.mem_toFinset.mpr (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hv))
      let T := HeightOneSpectrum.semilocalSubmonoid S
      let A := Localization.subalgebra.ofField K T
        (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S)
      have : IsLocalization T A := Localization.subalgebra.isLocalization_ofField K T _
      have : IsFractionRing A K := Localization.subalgebra.isFractionRing_ofField K T _
      have : IsPrincipalIdealRing A :=
        HeightOneSpectrum.isPrincipalIdealRing_of_isLocalization_semilocalSubmonoid S A
      let M_A : Submodule A V := Submodule.span A (M : Set V)
      let N_A : Submodule A V := Submodule.span A (N : Set V)
      have hNM_A : N_A ≤ M_A := Submodule.span_mono hNM
      have hMA_fg : M_A.FG := by
        obtain ⟨s, hs⟩ := hM
        exact ⟨s, by rw [← Submodule.span_span_of_tower R, hs]⟩
      have hMA_span : Submodule.span K (M_A : Set V) = ⊤ :=
        top_le_iff.mp (hspanM.symm.le.trans (Submodule.span_mono subset_span))
      have hNA_span : Submodule.span K (N_A : Set V) = ⊤ :=
        top_le_iff.mp (hspan.symm.le.trans (Submodule.span_mono subset_span))
      have : Module.Finite A M_A := Module.Finite.of_fg hMA_fg
      have : Module.IsTorsionFree A M_A := Module.IsTorsionFree.of_smul_eq_zero fun a m h ↦ by
        have hm : (a : K) • (m : V) = 0 := by
          change algebraMap A K a • (m : V) = 0
          rw [algebraMap_smul]
          exact congrArg Subtype.val h
        rcases smul_eq_zero.mp hm with ha | hm0
        · exact Or.inl (Subtype.ext ha)
        · exact Or.inr (Subtype.ext hm0)
      have : Module.Free A M_A := Module.free_iff_isTorsionFree.mpr inferInstance
      have hrank_M : Module.finrank A M_A = n + 1 := by
        rw [Submodule.finrank_eq_finrank K M_A hMA_span, hk]
      have hrank_N : Module.finrank A (N_A.submoduleOf M_A) = Module.finrank A M_A := by
        have heq : N_A ≃ₗ[A] N_A.submoduleOf M_A := (Submodule.submoduleOfEquivOfLe hNM_A).symm
        rw [← heq.finrank_eq, Submodule.finrank_eq_finrank K N_A hNA_span, hk, hrank_M]
      let eIdx : Module.Free.ChooseBasisIndex A M_A ≃ Fin (n + 1) :=
        Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex, hrank_M])
      let bM_A : Basis (Fin (n + 1)) A M_A := (Module.Free.chooseBasis A M_A).reindex eIdx
      obtain ⟨e, d, eN, hd0, hdchain, hde⟩ :=
        Submodule.exists_basis_dvd_of_isPrincipalIdealRing (N_A.submoduleOf M_A) bM_A hrank_N
      have hspan_MA : M_A = Submodule.span A (Set.range fun i ↦ (e i : V)) := by
        have hrange : Set.range (fun i ↦ (e i : V)) = M_A.subtype '' Set.range e := by
          ext x; simp
        rw [hrange, ← Submodule.map_span, e.span_eq, Submodule.map_subtype_top]
      have hspan_NA : N_A = Submodule.span A (Set.range fun i ↦ d i • (e i : V)) := by
        have hsub_eq : (N_A.submoduleOf M_A).map M_A.subtype = N_A := by
          rw [Submodule.map_subtype_submoduleOf, inf_eq_left.mpr hNM_A]
        have hrange : Set.range (fun i ↦ d i • (e i : V)) =
            (M_A.subtype ∘ (N_A.submoduleOf M_A).subtype) '' Set.range eN := by
          ext x
          simp only [Set.mem_range, Set.mem_image, Function.comp_apply, Submodule.coe_subtype,
            exists_exists_eq_and]
          refine exists_congr fun i ↦ ?_
          simp only [hde i, Submodule.coe_smul, eq_comm]
        rw [hrange, Set.image_comp, ← Submodule.map_span, ← Submodule.map_span, eN.span_eq,
          Submodule.map_subtype_top, hsub_eq]
      have : M_A.IsFullLattice K :=
        { fg := hMA_fg
          linearIndepOn := fun _ _ ↦ (LinearIndependent.iff_fractionRing A K).mp
          span_eq_top := hMA_span }
      let eK : Basis (Fin (n + 1)) K V := e.extendOfIsFullLattice K
      have heK (i : Fin (n + 1)) : eK i = (e i : V) := Basis.extendOfIsFullLattice_apply K e i
      let f : V →ₗ[K] K := eK.coord (Fin.last n)
      have hf_e (i : Fin (n + 1)) : f (e i : V) = if i = Fin.last n then 1 else 0 := by
        simp only [f, ← heK, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
      let I_M := M.map (f.restrictScalars R)
      let I_N := N.map (f.restrictScalars R)
      have hIM_ne : I_M ≠ ⊥ := fun h0 ↦ by
        have hf0 : f = 0 := LinearMap.ext fun x ↦ by
          have hx : x ∈ Submodule.span K (M : Set V) := hspanM ▸ Submodule.mem_top
          have hker : Submodule.span K (M : Set V) ≤ LinearMap.ker f := by
            rw [Submodule.span_le]
            intro m hm
            have hm0 : f m ∈ (⊥ : Submodule R K) := h0 ▸ Submodule.mem_map_of_mem hm
            exact (Submodule.mem_bot R).mp hm0
          exact LinearMap.mem_ker.mp (hker hx)
        have h1 : (1 : K) = 0 := by
          simpa [f, Basis.coord_apply] using
            congrArg (fun φ : V →ₗ[K] K ↦ φ (eK (Fin.last n))) hf0
        exact one_ne_zero h1
      have hIN_ne : I_N ≠ ⊥ := fun h0 ↦ by
        have hf0 : f = 0 := LinearMap.ext fun x ↦ by
          have hx : x ∈ Submodule.span K (N : Set V) := hspan ▸ Submodule.mem_top
          have hker : Submodule.span K (N : Set V) ≤ LinearMap.ker f := by
            rw [Submodule.span_le]
            intro m hm
            have hm0 : f m ∈ (⊥ : Submodule R K) := h0 ▸ Submodule.mem_map_of_mem hm
            exact (Submodule.mem_bot R).mp hm0
          exact LinearMap.mem_ker.mp (hker hx)
        have h1 : (1 : K) = 0 := by
          simpa [f, Basis.coord_apply] using
            congrArg (fun φ : V →ₗ[K] K ↦ φ (eK (Fin.last n))) hf0
        exact one_ne_zero h1
      obtain ⟨v, hv1, hvM⟩ := M.exists_apply_eq_one_forall_smul_mem f (hM.map _) hIM_ne
      have hv_MA : v ∈ M_A := by
        have h1_IM : (1 : K) ∈ Submodule.span A (I_M : Set K) := by
          have hf_map : Submodule.map (f.restrictScalars A) M_A ≤
              Submodule.span A (I_M : Set K) := by
            rw [Submodule.map_span, Submodule.span_le]
            rintro _ ⟨m, hm, rfl⟩
            exact subset_span (Submodule.mem_map_of_mem hm)
          have hf1 : f (e (Fin.last n) : V) = 1 := by simp [hf_e]
          exact hf1 ▸ hf_map (Submodule.mem_map_of_mem (e (Fin.last n)).property)
        obtain ⟨s, hsI, hs1⟩ := Submodule.mem_span_finite_of_mem_span h1_IM
        obtain ⟨coeff, _, hcoeff⟩ := mem_span_finset.mp hs1
        have hv_eq : v = ∑ x ∈ s, coeff x • ((x : K) • v) := by
          simp_rw [← smul_assoc]
          rw [← Finset.sum_smul, hcoeff, one_smul]
        rw [hv_eq]
        exact sum_mem fun x hx ↦ Submodule.smul_mem _ (coeff x) (subset_span (hvM x (hsI hx)))
      have hvN : ∀ y ∈ I_N, y • v ∈ N := by
        intro y hy
        have hyM : y • v ∈ M := hvM y (Submodule.map_mono hNM hy)
        refine mem_of_mem_span_semilocal (K := K) hR M N hcM S hS hyM ?_
        obtain ⟨z, hzN, rfl⟩ := Submodule.mem_map.mp hy
        have hzNA : z ∈ Submodule.span A (Set.range fun i ↦ d i • (e i : V)) :=
          hspan_NA ▸ subset_span hzN
        obtain ⟨cz, hcz⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hzNA
        have hfz : f z = ((cz (Fin.last n) * d (Fin.last n) : A) : K) := by
          rw [← hcz, map_sum]
          have hfi (i : Fin (n + 1)) :
              f (cz i • (d i • (e i : V))) =
                if i = Fin.last n then ((cz i * d i : A) : K) else 0 := by
            rw [smul_smul, Subalgebra.smul_def, map_smul, hf_e, smul_eq_mul]
            split_ifs with hi <;> simp [Subalgebra.coe_mul]
          simp only [hfi, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hvMA : v ∈ Submodule.span A (Set.range fun i ↦ (e i : V)) := hspan_MA ▸ hv_MA
        obtain ⟨cv, hcv⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hvMA
        choose q hq using fun i : Fin (n + 1) ↦ hdchain (Fin.le_last i)
        have hprod : f z • v =
            ∑ i : Fin (n + 1), (cz (Fin.last n) * q i * cv i) • (d i • (e i : V)) := by
          rw [hfz, ← Subalgebra.smul_def, ← hcv, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, smul_smul, hq i]
          congr 1
          ring
        change f z • v ∈ N_A
        rw [hprod, hspan_NA]
        exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
      let V' := LinearMap.ker f
      let M' : Submodule R V' := M.comap (V'.subtype.restrictScalars R)
      let N' : Submodule R V' := N.comap (V'.subtype.restrictScalars R)
      have hNM' : N' ≤ M' := Submodule.comap_mono hNM
      have := isNoetherian_of_fg_of_noetherian M hM
      have hM' : M'.FG := Submodule.fg_of_fg_map_injective (V'.subtype.restrictScalars R)
        Subtype.val_injective (Submodule.FG.of_le_of_isNoetherian (Submodule.map_comap_le _ _))
      have := isNoetherian_of_fg_of_noetherian N hN
      have hN' : N'.FG := Submodule.fg_of_fg_map_injective (V'.subtype.restrictScalars R)
        Subtype.val_injective (Submodule.FG.of_le_of_isNoetherian (Submodule.map_comap_le _ _))
      have hspan' : Submodule.span K (N' : Set V') = ⊤ := by
        rw [eq_top_iff]
        intro x _
        obtain ⟨r, hr0, hrx⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem K N hspan (x : V)
        have hrx' : r • x ∈ N' := by
          change ((r • x : V') : V) ∈ N
          simpa using hrx
        have hrK0 : algebraMap R K r ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr0
        have hx_eq : x = (algebraMap R K r)⁻¹ • (r • x) := by
          rw [← algebraMap_smul K r x, smul_smul, inv_mul_cancel₀ hrK0, one_smul]
        rw [hx_eq]
        exact Submodule.smul_mem _ _ (subset_span hrx')
      have hk' : Module.finrank K V' = n := by
        have : FiniteDimensional K V :=
          Module.finite_def.mpr
            ⟨hM.choose, by rw [← Submodule.span_span_of_tower R, hM.choose_spec, hspanM]⟩
        have hrange : LinearMap.range f = ⊤ := eq_top_iff.mpr fun t _ ↦
          ⟨t • v, by rw [map_smul, hv1, smul_eq_mul, mul_one]⟩
        have hrank := LinearMap.finrank_range_add_finrank_ker f
        change Module.finrank K (LinearMap.range f) + Module.finrank K V' =
          Module.finrank K V at hrank
        rw [hrange, finrank_top, Module.finrank_self, hk] at hrank
        omega
      obtain ⟨b', 𝔞', 𝔡', h𝔞'0, h𝔡'0, h𝔡'chain, hM', hN'⟩ :=
        ih M' N' hNM' hM' hN' hspan' hk'
      let b : Basis (Fin (n + 1)) K V := Module.Basis.mkFinSnoc b' v
        (fun c x hx hc ↦ by
          have hfc := congrArg f hc
          simp only [map_add, map_smul, hv1, smul_eq_mul, mul_one, LinearMap.mem_ker.mp hx,
            add_zero, map_zero] at hfc
          exact hfc)
        (fun z ↦ ⟨-f z, by rw [LinearMap.mem_ker]; simp [hv1]⟩)
      have hb_castSucc (i : Fin n) : b i.castSucc = (b' i : V) := by
        simp [b, Module.Basis.coe_mkFinSnoc]
      have hb_last : b (Fin.last n) = v := by
        simp [b, Module.Basis.coe_mkFinSnoc]
      have hx_ker (x : V) : x - f x • v ∈ V' := by rw [LinearMap.mem_ker]; simp [hv1]
      have hdecomp (x : V) :
          x = (∑ i : Fin n, b'.repr ⟨x - f x • v, hx_ker x⟩ i • b i.castSucc) +
            f x • b (Fin.last n) := by
        let y : V' := ⟨x - f x • v, hx_ker x⟩
        rw [hb_last]
        have hy : (y : V) = ∑ i : Fin n, b'.repr y i • b i.castSucc := by
          conv_lhs => rw [← b'.sum_repr y, Submodule.coe_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Submodule.coe_smul, hb_castSucc]
        rw [← hy]
        dsimp [y]
        abel
      have hrepr_last (x : V) : b.repr x (Fin.last n) = f x := by
        conv_lhs =>
          rw [← b.coord_apply, hdecomp x, map_add, map_sum, (b.coord (Fin.last n)).map_smul]
        have hterm (i : Fin n) :
            b.coord (Fin.last n) (b'.repr ⟨x - f x • v, hx_ker x⟩ i • b i.castSucc) = 0 := by
          simp [b.coord_apply, Fin.castSucc_ne_last i]
        simp only [hterm, Finset.sum_const_zero, zero_add, b.coord_apply, b.repr_self,
          Finsupp.single_eq_same, smul_eq_mul, mul_one]
      have hrepr_castSucc (x : V) (j : Fin n) :
          b.repr x j.castSucc = b'.repr ⟨x - f x • v, hx_ker x⟩ j := by
        conv_lhs => rw [← b.coord_apply, hdecomp x, map_add, map_sum, (b.coord j.castSucc).map_smul]
        have hterm (i : Fin n) :
            b.coord j.castSucc (b'.repr ⟨x - f x • v, hx_ker x⟩ i • b i.castSucc) =
              if i = j then b'.repr ⟨x - f x • v, hx_ker x⟩ i else 0 := by
          rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]
          by_cases h : i = j <;> simp [h]
        have hlast : b.coord j.castSucc (b (Fin.last n)) = 0 := by
          simp [b.coord_apply]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hlast, smul_eq_mul,
          mul_zero, add_zero]
      let I_M' : FractionalIdeal R⁰ K := ⟨I_M, FractionalIdeal.isFractional_of_fg (hM.map _)⟩
      let I_N' : FractionalIdeal R⁰ K := ⟨I_N, FractionalIdeal.isFractional_of_fg (hN.map _)⟩
      have hIM'0 : I_M' ≠ 0 := fun h0 ↦ hIM_ne (by
        change (I_M' : Submodule R K) = ⊥
        rw [h0, FractionalIdeal.coeToSubmodule_zero])
      have hIN'0 : I_N' ≠ 0 := fun h0 ↦ hIN_ne (by
        change (I_N' : Submodule R K) = ⊥
        rw [h0, FractionalIdeal.coeToSubmodule_zero])
      have hIN_le_IM : I_N' ≤ I_M' := Submodule.map_mono hNM
      have hmul_le1 : I_N' * I_M'⁻¹ ≤ 1 := by
        calc I_N' * I_M'⁻¹ ≤ I_M' * I_M'⁻¹ := mul_le_mul_left hIN_le_IM I_M'⁻¹
          _ = 1 := mul_inv_cancel₀ hIM'0
      obtain ⟨𝔡_last, h𝔡_last⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hmul_le1
      have h𝔡_last0 : 𝔡_last ≠ ⊥ := fun h0 ↦ by
        have hmul0 : I_N' * I_M'⁻¹ = 0 := by
          rw [← h𝔡_last, h0, FractionalIdeal.coeIdeal_bot]
        rcases mul_eq_zero.mp hmul0 with h1 | h2
        · exact hIN'0 h1
        · exact (inv_ne_zero hIM'0) h2
      have h𝔡_last_mul : (𝔡_last : FractionalIdeal R⁰ K) * I_M' = I_N' := by
        rw [h𝔡_last, mul_assoc, inv_mul_cancel₀ hIM'0, mul_one]
      have hlast_dvd : ∀ i : Fin n, 𝔡' i ∣ 𝔡_last :=
        dvd_last_of_snoc_atPrime M N hc0 hcM S hS e eK heK d hd0 hdchain hspan_MA hspan_NA
          b' 𝔞' 𝔡' h𝔞'0 h𝔡'0 h𝔡'chain
          (fun x ↦ hM' x) (fun x ↦ hN' x) hIM'0 hIN'0 rfl rfl h𝔡_last0 h𝔡_last
      refine ⟨b, Fin.snoc 𝔞' I_M', Fin.snoc 𝔡' 𝔡_last,
        Fin.lastCases (by simpa using hIM'0) (fun i ↦ by simpa using h𝔞'0 i),
        Fin.lastCases (by simpa using h𝔡_last0) (fun i ↦ by simpa using h𝔡'0 i),
        ?_, fun x ↦ ?_, fun x ↦ ?_⟩
      · intro i j hij
        refine Fin.lastCases (fun hij' ↦ ?_) (fun i' hij' ↦ ?_) i hij
        · have hji : j = Fin.last n := le_antisymm (Fin.le_last j) hij'
          exact hji ▸ dvd_rfl
        · refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij'' ↦ ?_) j hij'
          · simpa using hlast_dvd i'
          · simpa using h𝔡'chain (Fin.castSucc_le_castSucc_iff.mp hij'')
      · rw [Fin.forall_fin_succ']
        simp only [Fin.snoc_last, Fin.snoc_castSucc, hrepr_last, hrepr_castSucc]
        constructor
        · intro hx
          refine ⟨fun j ↦ ?_, Submodule.mem_map_of_mem hx⟩
          have hyM : x - f x • v ∈ M := M.sub_mem hx (hvM (f x) (Submodule.mem_map_of_mem hx))
          exact (hM' ⟨x - f x • v, hx_ker x⟩).mp hyM j
        · rintro ⟨hcast, hlast⟩
          have hyM : x - f x • v ∈ M := (hM' ⟨x - f x • v, hx_ker x⟩).mpr hcast
          have hfv : f x • v ∈ M := hvM (f x) hlast
          simpa using M.add_mem hyM hfv
      · rw [Fin.forall_fin_succ']
        simp only [Fin.snoc_last, Fin.snoc_castSucc, hrepr_last, hrepr_castSucc, h𝔡_last_mul]
        constructor
        · intro hx
          refine ⟨fun j ↦ ?_, Submodule.mem_map_of_mem hx⟩
          have hyN : x - f x • v ∈ N := N.sub_mem hx (hvN (f x) (Submodule.mem_map_of_mem hx))
          exact (hN' ⟨x - f x • v, hx_ker x⟩).mp hyN j
        · rintro ⟨hcast, hlast⟩
          have hyN : x - f x • v ∈ N := (hN' ⟨x - f x • v, hx_ker x⟩).mpr hcast
          have hfv : f x • v ∈ N := hvN (f x) hlast
          simpa using N.add_mem hyN hfv

/-- **Simultaneous pseudo-basis (invariant factor form).** Given full `R`-lattices `N ≤ M` in a
`K`-vector space `V`, there exist a `K`-basis `b` of `V`, nonzero fractional ideals `𝔞 i`, and
nonzero integral ideals `𝔡 0 ∣ 𝔡 1 ∣ ⋯ ∣ 𝔡 (n - 1)` such that `M = ⊕ i, 𝔞 i • b i` and
`N = ⊕ i, 𝔡 i • 𝔞 i • b i`. -/
theorem exists_pseudoBasis_pair_of_le (M N : Submodule R V) (hNM : N ≤ M) (hM : M.FG)
    (hN : N.FG) (hspan : Submodule.span K (N : Set V) = ⊤) :
    ∃ (b : Basis (Fin (Module.finrank K V)) K V)
      (𝔞 : Fin (Module.finrank K V) → FractionalIdeal R⁰ K)
      (𝔡 : Fin (Module.finrank K V) → Ideal R),
      (∀ i, 𝔞 i ≠ 0) ∧ (∀ i, 𝔡 i ≠ ⊥) ∧ (∀ ⦃i j⦄, i ≤ j → 𝔡 i ∣ 𝔡 j) ∧
      (∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ 𝔞 i) ∧
      (∀ x, x ∈ N ↔ ∀ i, b.repr x i ∈ (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i) :=
  exists_pseudoBasis_pair_of_le_aux (Module.finrank K V) M N hNM hM hN hspan rfl

/-- **Simultaneous pseudo-basis for an arbitrary pair of full lattices.** Given full `R`-lattices
`M` and `N` in `V`, there exist a `K`-basis `b` of `V` and nonzero fractional ideals `𝔞 i`, `𝔟 i`
such that `M = ⊕ i, 𝔞 i • b i`, `N = ⊕ i, 𝔟 i • b i`, and the fractional invariant factors
`𝔟 i * (𝔞 i)⁻¹` are antitone (`𝔟 j * (𝔞 j)⁻¹ ≤ 𝔟 i * (𝔞 i)⁻¹` for `i ≤ j`). -/
theorem exists_pseudoBasis_pair (M N : Submodule R V) (hM : M.FG) (hN : N.FG)
    (hspanM : Submodule.span K (M : Set V) = ⊤)
    (hspanN : Submodule.span K (N : Set V) = ⊤) :
    ∃ (b : Basis (Fin (Module.finrank K V)) K V)
      (𝔞 𝔟 : Fin (Module.finrank K V) → FractionalIdeal R⁰ K),
      (∀ i, 𝔞 i ≠ 0) ∧ (∀ i, 𝔟 i ≠ 0) ∧
      (Antitone fun i ↦ 𝔟 i * (𝔞 i)⁻¹) ∧
      (∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ 𝔞 i) ∧
      (∀ x, x ∈ N ↔ ∀ i, b.repr x i ∈ 𝔟 i) := by
  obtain ⟨c, hc0, hc⟩ := Submodule.IsLattice.exists_ne_zero_forall_smul_mem K M hspanM hN
  let N' : Submodule R V := N.map (Algebra.lsmul R R V c)
  have hN'M : N' ≤ M := by
    rintro _ ⟨x, hx, rfl⟩
    exact hc x hx
  have hN'fg : N'.FG := hN.map _
  have hcK0 : algebraMap R K c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hc0
  have hspanN' : Submodule.span K (N' : Set V) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hxN : x ∈ Submodule.span K (N : Set V) := hspanN ▸ Submodule.mem_top
    let L : Submodule K V := Submodule.span K (N' : Set V)
    have hN_le : (N : Set V) ⊆ (L : Set V) := fun y hy ↦ by
      have hcy : c • y ∈ N' := ⟨y, hy, rfl⟩
      have hy_eq : y = (algebraMap R K c)⁻¹ • (algebraMap R K c • y) := by
        rw [smul_smul, inv_mul_cancel₀ hcK0, one_smul]
      rw [hy_eq, algebraMap_smul]
      exact L.smul_mem _ (subset_span hcy)
    exact (Submodule.span_le (p := L)).mpr hN_le hxN
  obtain ⟨b, 𝔞, 𝔡, h𝔞0, h𝔡0, h𝔡chain, hMb, hN'b⟩ :=
    exists_pseudoBasis_pair_of_le M N' hN'M hM hN'fg hspanN'
  let cI : FractionalIdeal R⁰ K := FractionalIdeal.spanSingleton R⁰ (algebraMap R K c)
  have hcI0 : cI ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hcK0
  let 𝔟 : Fin (Module.finrank K V) → FractionalIdeal R⁰ K :=
    fun i ↦ cI⁻¹ * ((𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i)
  refine ⟨b, 𝔞, 𝔟, h𝔞0, fun i ↦ ?_, fun i j hij ↦ ?_, hMb, fun x ↦ ?_⟩
  · exact mul_ne_zero (inv_ne_zero hcI0)
      (mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr (h𝔡0 i)) (h𝔞0 i))
  · have hinv (k : Fin (Module.finrank K V)) :
        𝔟 k * (𝔞 k)⁻¹ = cI⁻¹ * (𝔡 k : FractionalIdeal R⁰ K) := by
      simp [𝔟, mul_assoc, mul_inv_cancel₀ (h𝔞0 k)]
    dsimp only
    rw [hinv i, hinv j]
    exact mul_le_mul_right ((FractionalIdeal.coeIdeal_le_coeIdeal K).mpr (Ideal.dvd_iff_le.mp
      (h𝔡chain hij))) cI⁻¹
  · have hx_iff : x ∈ N ↔ c • x ∈ N' := by
      refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
      have hceq : algebraMap R K c • y = algebraMap R K c • x := by
        simpa [algebraMap_smul] using hyx
      have hyx' : y = x := smul_right_injective V hcK0 hceq
      exact hyx' ▸ hy
    rw [hx_iff, hN'b]
    refine forall_congr' fun i ↦ ?_
    have hcx : b.repr (c • x) i = algebraMap R K c * b.repr x i := by
      rw [← algebraMap_smul K c, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hcx]
    constructor
    · intro h
      have hmem := FractionalIdeal.mul_mem_mul
        (FractionalIdeal.mem_spanSingleton_self R⁰ (algebraMap R K c)⁻¹) h
      have hmul_eq : FractionalIdeal.spanSingleton R⁰ (algebraMap R K c)⁻¹ *
          ((𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i) = 𝔟 i := by
        dsimp only [𝔟, cI]
        rw [FractionalIdeal.spanSingleton_inv]
      rw [hmul_eq] at hmem
      simpa [← mul_assoc, inv_mul_cancel₀ hcK0] using hmem
    · intro h
      have hmem := FractionalIdeal.mul_mem_mul
        (FractionalIdeal.mem_spanSingleton_self R⁰ (algebraMap R K c)) h
      have hmul_eq : cI * 𝔟 i = (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i := by
        simp [𝔟, ← mul_assoc, mul_inv_cancel₀ hcI0]
      rwa [hmul_eq] at hmem

end SimultaneousPseudoBasis

end Submodule
