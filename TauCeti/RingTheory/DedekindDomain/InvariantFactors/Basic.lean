/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Diagonal
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.InvariantFactors.Local
import TauCeti.RingTheory.DedekindDomain.InvariantFactors.Semilocal
import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime
import TauCeti.RingTheory.DedekindDomain.PseudoBasis
import TauCeti.RingTheory.FractionalIdeal.Operations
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

Choosing `c ≠ 0` with `c • M ≤ N` and inverting all nonzero elements of `R` outside the finitely
many height-one primes dividing `(c)` yields a principal ideal domain `A`. Applying
`Submodule.exists_basis_dvd_of_isPrincipalIdealRing` over `A` and splitting off the last basis
vector (corresponding to the largest divisor `d (Fin.last n)`) via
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

universe uR uK uV

variable {R : Type uR} {K : Type uK} {V : Type uV} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [AddCommGroup V] [Module R V] [Module K V]
  [IsScalarTower R K V]

private noncomputable abbrev semilocalAlg (R K : Type*) [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) : Subalgebra R K :=
  Localization.subalgebra.ofField K (HeightOneSpectrum.semilocalSubmonoid S)
    (HeightOneSpectrum.semilocalSubmonoid_le_nonZeroDivisors S)

omit [IsDedekindDomain R] in
private theorem mem_span_of_multiple_mem {W : Type*} [AddCommGroup W] [Module R W]
    [Module K W] [IsScalarTower R K W] (S : Finset (HeightOneSpectrum R)) (L : Submodule R W)
    (s : HeightOneSpectrum.semilocalSubmonoid S) {x : W} (hs : (s : R) • x ∈ L) :
    x ∈ Submodule.span (semilocalAlg R K S) (L : Set W) := by
  let T := HeightOneSpectrum.semilocalSubmonoid S
  let A := semilocalAlg R K S
  have : IsLocalization T A := Localization.subalgebra.isLocalization_ofField K T _
  have hu : IsUnit (algebraMap R A (s : R)) := IsLocalization.map_units A s
  let u : Aˣ := hu.unit
  have hsm : ((u⁻¹ : Aˣ) : A) • ((s : R) • x) = x := by
    rw [← IsScalarTower.algebraMap_smul A (s : R), smul_smul, ← IsUnit.unit_spec hu,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  exact hsm ▸ Submodule.smul_mem (Submodule.span A (L : Set W)) ((u⁻¹ : Aˣ) : A) (subset_span hs)

omit [IsDedekindDomain R] [IsFractionRing R K] [Module R V] [IsScalarTower R K V] in
private theorem coord_last_sum_smul {n : ℕ} (A : Subalgebra R K) (eK : Basis (Fin (n + 1)) K V)
    (c coeff : Fin (n + 1) → A) :
    eK.coord (Fin.last n) (∑ i : Fin (n + 1), coeff i • (c i • eK i)) =
      ((coeff (Fin.last n) * c (Fin.last n) : A) : K) := by
  have hfi (i : Fin (n + 1)) :
      eK.coord (Fin.last n) (coeff i • (c i • eK i)) =
        if i = Fin.last n then ((coeff i * c i : A) : K) else 0 := by
    rw [smul_smul, Subalgebra.smul_def, map_smul, Basis.coord_apply, eK.repr_self,
      Finsupp.single_apply, smul_eq_mul]
    split_ifs with hi <;> simp [Subalgebra.coe_mul]
  simp [hfi]

omit [IsDedekindDomain R] in
private theorem span_ker_semilocal_eq_of_smul {n : ℕ} (L : Submodule R V)
    (S : Finset (HeightOneSpectrum R)) (eK : Basis (Fin (n + 1)) K V)
    (c : Fin (n + 1) → semilocalAlg R K S) (hc0 : ∀ i, c i ≠ 0)
    (b' : Basis (Fin n) K (LinearMap.ker (eK.coord (Fin.last n))))
    (hb' : ∀ j, (b' j : V) = eK j.castSucc)
    (hspan : Submodule.span (semilocalAlg R K S) (L : Set V) =
      Submodule.span (semilocalAlg R K S) (Set.range fun i ↦ c i • eK i)) :
    let V' := LinearMap.ker (eK.coord (Fin.last n))
    let L' : Submodule R V' := L.comap (V'.subtype.restrictScalars R)
    Submodule.span (semilocalAlg R K S) (L' : Set V') =
      Submodule.span (semilocalAlg R K S) (Set.range fun j ↦ c j.castSucc • b' j) := by
  intro V' L'
  let T := HeightOneSpectrum.semilocalSubmonoid S
  let A := semilocalAlg R K S
  apply le_antisymm
  · refine span_le.mpr fun x hx ↦ ?_
    have hxL : (x : V) ∈ L := Submodule.mem_comap.mp (SetLike.mem_coe.mp hx)
    obtain ⟨coeff, hcoeff⟩ :=
      (Submodule.mem_span_range_iff_exists_fun A).mp (hspan ▸ subset_span hxL)
    have hlast : coeff (Fin.last n) = 0 := by
      have hf0 := congrArg (eK.coord (Fin.last n)) hcoeff
      rw [coord_last_sum_smul, LinearMap.mem_ker.mp x.property] at hf0
      exact (mul_eq_zero.mp (Subtype.ext hf0)).resolve_right (hc0 (Fin.last n))
    have hx_eq : x = ∑ j : Fin n, coeff j.castSucc • (c j.castSucc • b' j) := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ← hcoeff, Fin.sum_univ_castSucc, hlast, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Subalgebra.smul_def, hb' j]
    rw [hx_eq]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)
  · refine span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have hmem : ((c j.castSucc • b' j : V') : V) ∈ Submodule.span A (L : Set V) := by
      rw [hspan]
      exact subset_span ⟨j.castSucc, by simp [Subalgebra.smul_def, hb' j]⟩
    obtain ⟨s, hs⟩ := multiple_mem_span_of_mem_localization_span T A (L : Set V) _ hmem
    rw [Submodule.span_eq] at hs
    exact mem_span_of_multiple_mem S L' s hs

omit [IsDedekindDomain R] in
/-- Extending `A`-spans of `M'` and `N'` inside `V' = ker f` to `b'` and `d j.castSucc • b' j`. -/
private theorem span_ker_semilocal_eq {n : ℕ} (M N : Submodule R V)
    (S : Finset (HeightOneSpectrum R))
    (eK : Basis (Fin (n + 1)) K V) (d : Fin (n + 1) → semilocalAlg R K S) (hd0 : ∀ i, d i ≠ 0)
    (hspan_M : Submodule.span (semilocalAlg R K S) (M : Set V) =
      Submodule.span (semilocalAlg R K S) (Set.range eK))
    (hspan_N : Submodule.span (semilocalAlg R K S) (N : Set V) =
      Submodule.span (semilocalAlg R K S) (Set.range fun i ↦ d i • eK i)) :
    let V' := LinearMap.ker (eK.coord (Fin.last n))
    let M' : Submodule R V' := M.comap (V'.subtype.restrictScalars R)
    let N' : Submodule R V' := N.comap (V'.subtype.restrictScalars R)
    let A := semilocalAlg R K S
    ∃ (b' : Basis (Fin n) K V'), (∀ j, (b' j : V) = eK j.castSucc) ∧
      Submodule.span A (M' : Set V') = Submodule.span A (Set.range b') ∧
      Submodule.span A (N' : Set V') =
        Submodule.span A (Set.range fun j ↦ d j.castSucc • b' j) := by
  intro V' M' N' A
  have he'_ker (j : Fin n) : eK j.castSucc ∈ V' := by
    rw [LinearMap.mem_ker, Basis.coord_apply, eK.repr_self, Finsupp.single_apply, ite_eq_right]
    exact fun h ↦ absurd h (Fin.castSucc_ne_last j)
  let e'V : Fin n → V' := fun j ↦ ⟨eK j.castSucc, he'_ker j⟩
  have hli_e' : LinearIndependent K e'V := by
    refine LinearIndependent.of_comp V'.subtype ?_
    simpa [e'V, Function.comp_def] using
      eK.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective n)
  have hsp_e' : ⊤ ≤ Submodule.span K (Set.range e'V) := fun x _ ↦ by
    have hx_sum : x = ∑ j : Fin n, eK.repr (x : V) j.castSucc • e'V j := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      conv_lhs => rw [← eK.sum_repr (x : V), Fin.sum_univ_castSucc]
      have hlast : eK.repr (x : V) (Fin.last n) = 0 := LinearMap.mem_ker.mp x.property
      simp [hlast, e'V]
    rw [hx_sum]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)
  let b' : Basis (Fin n) K V' := Basis.mk hli_e' hsp_e'
  have hb' (j : Fin n) : (b' j : V) = eK j.castSucc := by simp [b', Basis.mk_apply, e'V]
  have hspan_M1 : Submodule.span A (M : Set V) =
      Submodule.span A (Set.range fun i ↦ (1 : A) • eK i) := by simpa [one_smul] using hspan_M
  have hM' := span_ker_semilocal_eq_of_smul M S eK 1 (fun _ ↦ one_ne_zero) b' hb' hspan_M1
  have hN' := span_ker_semilocal_eq_of_smul N S eK d hd0 b' hb' hspan_N
  dsimp only [A, V', M', N'] at hM' hN' ⊢
  exact ⟨b', hb', by simpa [one_smul] using hM', hN'⟩

omit [IsDedekindDomain R] [IsFractionRing R K] in
private theorem span_map_coord_last_eq {n : ℕ} (L : Submodule R V) (A : Subalgebra R K)
    (eK : Basis (Fin (n + 1)) K V) (c : Fin (n + 1) → A) (I : FractionalIdeal R⁰ K)
    (hI_coe : (I : Submodule R K) = L.map ((eK.coord (Fin.last n)).restrictScalars R))
    (hspan : Submodule.span A (L : Set V) = Submodule.span A (Set.range fun i ↦ c i • eK i)) :
    Submodule.span A (I : Set K) = Submodule.span A {(c (Fin.last n) : K)} := by
  let f := eK.coord (Fin.last n)
  apply le_antisymm
  · refine span_le.mpr fun z hz ↦ ?_
    rw [SetLike.mem_coe, ← FractionalIdeal.mem_coeToSubmodule, hI_coe, Submodule.mem_map] at hz
    obtain ⟨m, hmL, rfl⟩ := hz
    obtain ⟨coeff, hcoeff⟩ :=
      (Submodule.mem_span_range_iff_exists_fun A).mp (hspan ▸ subset_span hmL)
    have hfz : f m = coeff (Fin.last n) • (c (Fin.last n) : K) := by
      rw [← hcoeff, coord_last_sum_smul]; rfl
    exact hfz ▸ Submodule.mem_span_singleton.mpr ⟨coeff (Fin.last n), rfl⟩
  · refine span_le.mpr ?_
    rintro _ rfl
    have hf_map : Submodule.map (f.restrictScalars A) (Submodule.span A (L : Set V)) ≤
        Submodule.span A (I : Set K) := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      refine subset_span (SetLike.mem_coe.mpr ?_)
      rw [← FractionalIdeal.mem_coeToSubmodule, hI_coe]
      exact Submodule.mem_map_of_mem hm
    have hfd : f (c (Fin.last n) • eK (Fin.last n)) = (c (Fin.last n) : K) := by
      simp [f, Subalgebra.smul_def]
    exact hfd ▸ hf_map (Submodule.mem_map_of_mem (hspan ▸ subset_span ⟨Fin.last n, rfl⟩))

omit [IsDedekindDomain R] [IsFractionRing R K] in
private theorem span_subalgebra_tower_eq {W : Type*} [AddCommGroup W] [Module K W]
    (A O : Subalgebra R K) (hAO : A ≤ O)
    (X Y : Set W) (h : Submodule.span A X = Submodule.span A Y) :
    Submodule.span O X = Submodule.span O Y := by
  let _ : Algebra A O := (Subalgebra.inclusion hAO).toAlgebra
  have : IsScalarTower A O W := ⟨fun a o x ↦ by
    rw [Algebra.smul_def, Subalgebra.smul_def, Subalgebra.smul_def, Subalgebra.smul_def]
    simp [RingHom.algebraMap_toAlgebra, mul_smul]⟩
  have hspan := congrArg (fun M : Submodule A W ↦ Submodule.span O (M : Set W)) h
  simpa only [Submodule.span_span_of_tower] using hspan

private theorem count_coord_last_eq_of_mem_semilocal {n : ℕ} (M N : Submodule R V)
    (S : Finset (HeightOneSpectrum R)) (eK : Basis (Fin (n + 1)) K V)
    (d : Fin (n + 1) → semilocalAlg R K S) (hdlast0 : (d (Fin.last n) : K) ≠ 0)
    (hspan_M : Submodule.span (semilocalAlg R K S) (M : Set V) =
      Submodule.span (semilocalAlg R K S) (Set.range eK))
    (hspan_N : Submodule.span (semilocalAlg R K S) (N : Set V) =
      Submodule.span (semilocalAlg R K S) (Set.range fun i ↦ d i • eK i))
    {I_M' I_N' : FractionalIdeal R⁰ K} (hIM'0 : I_M' ≠ 0) (hIN'0 : I_N' ≠ 0)
    (hIM'_coe : (I_M' : Submodule R K) = M.map ((eK.coord (Fin.last n)).restrictScalars R))
    (hIN'_coe : (I_N' : Submodule R K) = N.map ((eK.coord (Fin.last n)).restrictScalars R))
    {𝔡_last : Ideal R} (h𝔡_last : (𝔡_last : FractionalIdeal R⁰ K) = I_N' * I_M'⁻¹)
    {w : HeightOneSpectrum R} (hw : w ∈ S) :
    FractionalIdeal.count K w (𝔡_last : FractionalIdeal R⁰ K) =
      FractionalIdeal.count K w (FractionalIdeal.spanSingleton R⁰ (d (Fin.last n) : K)) := by
  let A := semilocalAlg R K S
  let O := Localization.subalgebra.ofField K w.asIdeal.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K w.asIdeal)
  have hAO : A ≤ O := fun z hz ↦ by
    rw [Localization.subalgebra.mem_ofField_iff] at hz ⊢
    obtain ⟨r, s, hsT, rfl⟩ := hz
    exact ⟨r, s, (HeightOneSpectrum.mem_semilocalSubmonoid_iff.mp hsT).2 w hw, rfl⟩
  have hIM_A := span_map_coord_last_eq M A eK 1 I_M' hIM'_coe (by simpa [one_smul] using hspan_M)
  have hIN_A := span_map_coord_last_eq N A eK d I_N' hIN'_coe hspan_N
  rw [h𝔡_last, FractionalIdeal.count_mul K w hIN'0 (inv_ne_zero hIM'0), FractionalIdeal.count_inv,
    w.count_eq_count_spanSingleton_of_span_atPrime_eq hIM'0 one_ne_zero
      (span_subalgebra_tower_eq A O hAO _ _ hIM_A),
    w.count_eq_count_spanSingleton_of_span_atPrime_eq hIN'0 hdlast0
      (span_subalgebra_tower_eq A O hAO _ _ hIN_A)]
  simp [FractionalIdeal.count_one]

private theorem dvd_last_of_snoc_atPrime_mem {n : ℕ} (M N : Submodule R V)
    (S : Finset (HeightOneSpectrum R)) (eK : Basis (Fin (n + 1)) K V)
    (d : Fin (n + 1) → semilocalAlg R K S) (hd0 : ∀ i, d i ≠ 0)
    (hdchain : ∀ ⦃i j : Fin (n + 1)⦄, i ≤ j → d i ∣ d j)
    (hspan_M : Submodule.span (semilocalAlg R K S) (M : Set V) =
      Submodule.span (semilocalAlg R K S) (Set.range eK))
    (hspan_N : Submodule.span (semilocalAlg R K S) (N : Set V) =
      Submodule.span (semilocalAlg R K S) (Set.range fun i ↦ d i • eK i))
    (b' : Basis (Fin n) K (LinearMap.ker (eK.coord (Fin.last n))))
    (𝔞' : Fin n → FractionalIdeal R⁰ K) (𝔡' : Fin n → Ideal R)
    (h𝔞'0 : ∀ i, 𝔞' i ≠ 0) (h𝔡'0 : ∀ i, 𝔡' i ≠ ⊥)
    (h𝔡'chain : ∀ ⦃i j : Fin n⦄, i ≤ j → 𝔡' i ∣ 𝔡' j)
    (hM' : ∀ x : LinearMap.ker (eK.coord (Fin.last n)), (x : V) ∈ M ↔ ∀ i, b'.repr x i ∈ 𝔞' i)
    (hN' : ∀ x : LinearMap.ker (eK.coord (Fin.last n)),
      (x : V) ∈ N ↔ ∀ i, b'.repr x i ∈ (𝔡' i : FractionalIdeal R⁰ K) * 𝔞' i)
    {I_M' I_N' : FractionalIdeal R⁰ K} (hIM'0 : I_M' ≠ 0) (hIN'0 : I_N' ≠ 0)
    (hIM'_coe : (I_M' : Submodule R K) = M.map ((eK.coord (Fin.last n)).restrictScalars R))
    (hIN'_coe : (I_N' : Submodule R K) = N.map ((eK.coord (Fin.last n)).restrictScalars R))
    {𝔡_last : Ideal R} (h𝔡_last : (𝔡_last : FractionalIdeal R⁰ K) = I_N' * I_M'⁻¹)
    {w : HeightOneSpectrum R} (hw : w ∈ S) (i : Fin n) :
    FractionalIdeal.count K w (𝔡' i : FractionalIdeal R⁰ K) ≤
      FractionalIdeal.count K w (𝔡_last : FractionalIdeal R⁰ K) := by
  let A := semilocalAlg R K S
  let O := Localization.subalgebra.ofField K w.asIdeal.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K w.asIdeal)
  have : IsDiscreteValuationRing O :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R w.ne_bot O
  have : IsFractionRing O K := Localization.subalgebra.isFractionRing_ofField K _ _
  have hAO : A ≤ O := fun z hz ↦ by
    rw [Localization.subalgebra.mem_ofField_iff] at hz ⊢
    obtain ⟨r, s, hsT, rfl⟩ := hz
    exact ⟨r, s, (HeightOneSpectrum.mem_semilocalSubmonoid_iff.mp hsT).2 w hw, rfl⟩
  let toO : A →+* O := Subalgebra.inclusion hAO
  have hdlastK0 : (d (Fin.last n) : K) ≠ 0 :=
    fun h0 ↦ hd0 (Fin.last n) (Subtype.ext (by simpa using h0))
  have hcnt_last := count_coord_last_eq_of_mem_semilocal M N S eK d hdlastK0
    hspan_M hspan_N hIM'0 hIN'0 hIM'_coe hIN'_coe h𝔡_last hw
  let V' := LinearMap.ker (eK.coord (Fin.last n))
  let M' : Submodule R V' := M.comap (V'.subtype.restrictScalars R)
  let N' : Submodule R V' := N.comap (V'.subtype.restrictScalars R)
  obtain ⟨b'_e, _, hM'_A, hN'_A⟩ := span_ker_semilocal_eq M N S eK d hd0 hspan_M hspan_N
  have hN'_O1 : Submodule.span O (N' : Set V') =
      Submodule.span O (Set.range fun j ↦ toO (d j.castSucc) • b'_e j) := by
    have h : (Set.range fun j ↦ d j.castSucc • b'_e j) =
        (Set.range fun j ↦ toO (d j.castSucc) • b'_e j) :=
      congrArg Set.range (funext fun _ ↦ Subtype.ext rfl)
    exact span_subalgebra_tower_eq A O hAO _ _ (h ▸ hN'_A)
  obtain ⟨b'', d'_O, hd'_O0, hd'_O_chain, hM'_O2, hN'_O2, hspan_d'⟩ :=
    exists_localSpan_eq_of_pseudoBasis_pair w M' N' b' 𝔞' 𝔡' h𝔞'0 h𝔡'0 h𝔡'chain hM' hN'
  have htoO0 (j : Fin n) : toO (d j.castSucc) ≠ 0 :=
    fun h0 ↦ hd0 j.castSucc (Subtype.ext (by simpa [toO] using congrArg (algebraMap O K) h0))
  have hassoc := associated_of_span_eq_of_isDiscreteValuationRing b'' b'_e d'_O
    (fun j ↦ toO (d j.castSucc)) hd'_O0 htoO0 hd'_O_chain
    (fun j k hjk ↦ map_dvd toO (hdchain (Fin.castSucc_le_castSucc_iff.mpr hjk)))
    (hM'_O2.symm.trans (span_subalgebra_tower_eq A O hAO _ _ hM'_A)) (hN'_O2.symm.trans hN'_O1)
  obtain ⟨q, hq⟩ := (hassoc i).dvd.trans (map_dvd toO (hdchain (Fin.le_last i.castSucc)))
  have hcnt_i := w.count_eq_count_spanSingleton_of_span_atPrime_eq
    (FractionalIdeal.coeIdeal_ne_zero.mpr (h𝔡'0 i))
    ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr (hd'_O0 i)) (hspan_d' i)
  rw [hcnt_i, hcnt_last, FractionalIdeal.count_spanSingleton_eq_neg_log_valuation,
    FractionalIdeal.count_spanSingleton_eq_neg_log_valuation]
  have hval_le : w.valuation K (d (Fin.last n) : K) ≤ w.valuation K (algebraMap O K (d'_O i)) := by
    have hqK : (d (Fin.last n) : K) = algebraMap O K (d'_O i) * algebraMap O K q := by
      simpa [toO, map_mul] using congrArg (algebraMap O K) hq
    rw [hqK, map_mul]
    exact mul_le_of_le_one_right' ((w.integers_valuation_of_isLocalizationAtPrime O).map_le_one q)
  have hlog := (WithZero.log_le_log ((Valuation.ne_zero_iff (w.valuation K)).mpr hdlastK0)
    ((Valuation.ne_zero_iff (w.valuation K)).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr (hd'_O0 i)))).mpr hval_le
  omega

private theorem dvd_last_of_snoc_atPrime_notMem {n : ℕ} (M N : Submodule R V)
    {c : R} (hc0 : c ≠ 0) (hc : ∀ m ∈ M, c • m ∈ N) (S : Finset (HeightOneSpectrum R))
    (hS : ∀ v : HeightOneSpectrum R, c ∈ v.asIdeal → v ∈ S)
    (eK : Basis (Fin (n + 1)) K V) (b' : Basis (Fin n) K (LinearMap.ker (eK.coord (Fin.last n))))
    (𝔞' : Fin n → FractionalIdeal R⁰ K) (𝔡' : Fin n → Ideal R)
    (h𝔞'0 : ∀ i, 𝔞' i ≠ 0)
    (hM' : ∀ x : LinearMap.ker (eK.coord (Fin.last n)), (x : V) ∈ M ↔ ∀ i, b'.repr x i ∈ 𝔞' i)
    (hN' : ∀ x : LinearMap.ker (eK.coord (Fin.last n)),
      (x : V) ∈ N ↔ ∀ i, b'.repr x i ∈ (𝔡' i : FractionalIdeal R⁰ K) * 𝔞' i)
    {𝔡_last : Ideal R} {w : HeightOneSpectrum R} (hw : w ∉ S) (i : Fin n) :
    FractionalIdeal.count K w (𝔡' i : FractionalIdeal R⁰ K) ≤
      FractionalIdeal.count K w (𝔡_last : FractionalIdeal R⁰ K) := by
  have hcw : c ∉ w.asIdeal := fun hcw ↦ hw (hS w hcw)
  have hcle : FractionalIdeal.spanSingleton R⁰ (algebraMap R K c) ≤
      (𝔡' i : FractionalIdeal R⁰ K) := by
    have hmul : FractionalIdeal.spanSingleton R⁰ (algebraMap R K c) * 𝔞' i ≤
        (𝔡' i : FractionalIdeal R⁰ K) * 𝔞' i := by
      rw [FractionalIdeal.spanSingleton_mul_le_iff]
      intro t ht
      have htM : (t • b' i : V) ∈ M := (hM' (t • b' i)).mpr
        (b'.repr_smul_self_mem (fun j ↦ (𝔞' j : Submodule R K)) ht)
      have hct_eq : c • (t • (b' i : V)) =
          (((algebraMap R K c * t) • b' i : LinearMap.ker (eK.coord (Fin.last n))) : V) := by
        rw [← algebraMap_smul K c, smul_smul]; rfl
      have hrep := (hN' ((algebraMap R K c * t) • b' i)).mp
        (hct_eq ▸ hc _ htM) i
      simpa [map_smul, b'.repr_self] using hrep
    have ha_inv := mul_le_mul_left hmul (𝔞' i)⁻¹
    simpa [mul_assoc, mul_inv_cancel₀ (h𝔞'0 i)] using ha_inv
  have hcK : algebraMap R K c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hc0
  have hcnt0 : FractionalIdeal.count K w (𝔡' i : FractionalIdeal R⁰ K) ≤ 0 :=
    (FractionalIdeal.count_mono K w (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hcK) hcle).trans
      (FractionalIdeal.count_spanSingleton_algebraMap_eq_zero_of_notMem K w hcw).le
  have hnn_last := FractionalIdeal.count_coeIdeal_nonneg K w 𝔡_last
  omega

/-- Checking the last divisibility `𝔡' i ∣ 𝔡_last` in the inductive construction of a
simultaneous pseudo-basis by testing multiplicities at every height-one prime `w`. -/
private theorem dvd_last_of_snoc_atPrime {n : ℕ} (M N : Submodule R V)
    {c : R} (hc0 : c ≠ 0) (hc : ∀ m ∈ M, c • m ∈ N) (S : Finset (HeightOneSpectrum R))
    (hS : ∀ v : HeightOneSpectrum R, c ∈ v.asIdeal → v ∈ S)
    (eK : Basis (Fin (n + 1)) K V) (d : Fin (n + 1) → semilocalAlg R K S) (hd0 : ∀ i, d i ≠ 0)
    (hdchain : ∀ ⦃i j : Fin (n + 1)⦄, i ≤ j → d i ∣ d j)
    (hspan_M : Submodule.span (semilocalAlg R K S) (M : Set V) =
      Submodule.span (semilocalAlg R K S) (Set.range eK))
    (hspan_N : Submodule.span (semilocalAlg R K S) (N : Set V) =
      Submodule.span (semilocalAlg R K S) (Set.range fun i ↦ d i • eK i))
    (b' : Basis (Fin n) K (LinearMap.ker (eK.coord (Fin.last n))))
    (𝔞' : Fin n → FractionalIdeal R⁰ K) (𝔡' : Fin n → Ideal R)
    (h𝔞'0 : ∀ i, 𝔞' i ≠ 0) (h𝔡'0 : ∀ i, 𝔡' i ≠ ⊥)
    (h𝔡'chain : ∀ ⦃i j : Fin n⦄, i ≤ j → 𝔡' i ∣ 𝔡' j)
    (hM' : ∀ x : LinearMap.ker (eK.coord (Fin.last n)), (x : V) ∈ M ↔ ∀ i, b'.repr x i ∈ 𝔞' i)
    (hN' : ∀ x : LinearMap.ker (eK.coord (Fin.last n)),
      (x : V) ∈ N ↔ ∀ i, b'.repr x i ∈ (𝔡' i : FractionalIdeal R⁰ K) * 𝔞' i)
    {I_M' I_N' : FractionalIdeal R⁰ K} (hIM'0 : I_M' ≠ 0) (hIN'0 : I_N' ≠ 0)
    (hIM'_coe : (I_M' : Submodule R K) = M.map ((eK.coord (Fin.last n)).restrictScalars R))
    (hIN'_coe : (I_N' : Submodule R K) = N.map ((eK.coord (Fin.last n)).restrictScalars R))
    {𝔡_last : Ideal R} (h𝔡_last0 : 𝔡_last ≠ ⊥)
    (h𝔡_last : (𝔡_last : FractionalIdeal R⁰ K) = I_N' * I_M'⁻¹) :
    ∀ i : Fin n, 𝔡' i ∣ 𝔡_last := by
  intro i
  rw [Ideal.dvd_iff_forall_count_le K (h𝔡'0 i) h𝔡_last0]
  intro w
  by_cases hw : w ∈ S
  · exact dvd_last_of_snoc_atPrime_mem M N S eK d hd0 hdchain hspan_M hspan_N b' 𝔞' 𝔡'
      h𝔞'0 h𝔡'0 h𝔡'chain hM' hN' hIM'0 hIN'0 hIM'_coe hIN'_coe h𝔡_last hw i
  · exact dvd_last_of_snoc_atPrime_notMem M N hc0 hc S hS eK b' 𝔞' 𝔡' h𝔞'0 hM' hN' hw i

omit [IsDedekindDomain R] [IsFractionRing R K] in
private theorem map_coord_ne_bot {n : ℕ} (L : Submodule R V)
    (hspan : Submodule.span K (L : Set V) = ⊤) (eK : Basis (Fin (n + 1)) K V) :
    L.map ((eK.coord (Fin.last n)).restrictScalars R) ≠ ⊥ := fun h0 ↦ by
  let f := eK.coord (Fin.last n)
  have hf0 : f = 0 := LinearMap.ext fun x ↦ by
    have hx : x ∈ Submodule.span K (L : Set V) := hspan ▸ Submodule.mem_top
    have hker : Submodule.span K (L : Set V) ≤ LinearMap.ker f := Submodule.span_le.mpr fun m hm ↦
      (Submodule.mem_bot R).mp (h0 ▸ Submodule.mem_map_of_mem hm)
    exact LinearMap.mem_ker.mp (hker hx)
  exact one_ne_zero (α := K)
    (by simpa [f] using congrArg (fun φ : V →ₗ[K] K ↦ φ (eK (Fin.last n))) hf0)

private theorem exists_splitting_vec_mem_semilocal {n : ℕ} (M : Submodule R V) (hM : M.FG)
    (hspanM : Submodule.span K (M : Set V) = ⊤) (S : Finset (HeightOneSpectrum R))
    (eK : Basis (Fin (n + 1)) K V)
    (hMA : Submodule.span (semilocalAlg R K S) (M : Set V) =
      Submodule.span (semilocalAlg R K S) (Set.range eK)) :
    ∃ v : V, eK.coord (Fin.last n) v = 1 ∧
      (∀ t ∈ M.map ((eK.coord (Fin.last n)).restrictScalars R), t • v ∈ M) ∧
      v ∈ Submodule.span (semilocalAlg R K S) (M : Set V) := by
  let f := eK.coord (Fin.last n)
  let I_M := M.map (f.restrictScalars R)
  obtain ⟨v, hv1, hvM⟩ :=
    M.exists_apply_eq_one_forall_smul_mem f (hM.map _) (map_coord_ne_bot M hspanM eK)
  have h1_IM : (1 : K) ∈ Submodule.span (semilocalAlg R K S) (I_M : Set K) := by
    have hf_map : Submodule.map (f.restrictScalars (semilocalAlg R K S))
        (Submodule.span (semilocalAlg R K S) (M : Set V)) ≤
        Submodule.span (semilocalAlg R K S) (I_M : Set K) := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      exact subset_span (Submodule.mem_map_of_mem hm)
    have hf1 : f (eK (Fin.last n)) = (1 : K) := by simp [f]
    exact hf1 ▸ hf_map (Submodule.mem_map_of_mem (hMA ▸ subset_span ⟨Fin.last n, rfl⟩))
  obtain ⟨s, hsI, hs1⟩ := Submodule.mem_span_finite_of_mem_span h1_IM
  obtain ⟨coeff, _, hcoeff⟩ := mem_span_finset.mp hs1
  have hv_MA : v ∈ Submodule.span (semilocalAlg R K S) (M : Set V) := by
    have hv_eq : v = ∑ x ∈ s, coeff x • ((x : K) • v) := by
      simp_rw [← smul_assoc]; rw [← Finset.sum_smul, hcoeff, one_smul]
    rw [hv_eq]
    exact sum_mem fun x hx ↦ Submodule.smul_mem _ (coeff x) (subset_span (hvM x (hsI hx)))
  exact ⟨v, hv1, hvM, hv_MA⟩

private theorem smul_mem_of_mem_map_coord_N {n : ℕ} (M N : Submodule R V) (hNM : N ≤ M)
    {c : R} (hcM : ∀ m ∈ M, c • m ∈ N) (S : Finset (HeightOneSpectrum R))
    (hS : ∀ v : HeightOneSpectrum R, c ∈ v.asIdeal → v ∈ S) (eK : Basis (Fin (n + 1)) K V)
    (d : Fin (n + 1) → semilocalAlg R K S) (hdchain : ∀ ⦃i j : Fin (n + 1)⦄, i ≤ j → d i ∣ d j)
    (hMA : Submodule.span (semilocalAlg R K S) (M : Set V) =
      Submodule.span (semilocalAlg R K S) (Set.range eK))
    (hNA : Submodule.span (semilocalAlg R K S) (N : Set V) =
      Submodule.span (semilocalAlg R K S) (Set.range fun i ↦ d i • eK i))
    {v : V} (hvM : ∀ t ∈ M.map ((eK.coord (Fin.last n)).restrictScalars R), t • v ∈ M)
    (hv_MA : v ∈ Submodule.span (semilocalAlg R K S) (M : Set V)) :
    ∀ y ∈ N.map ((eK.coord (Fin.last n)).restrictScalars R), y • v ∈ N := by
  let A := semilocalAlg R K S
  intro y hy
  refine mem_of_mem_span_semilocal (K := K) M N hcM S hS (hvM y (Submodule.map_mono hNM hy)) ?_
  obtain ⟨z, hzN, hzy⟩ := Submodule.mem_map.mp hy
  obtain ⟨cz, hcz⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp (hNA ▸ subset_span hzN)
  have hfz : eK.coord (Fin.last n) z = ((cz (Fin.last n) * d (Fin.last n) : A) : K) := by
    rw [← hcz, coord_last_sum_smul]
  obtain ⟨cv, hcv⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp (hMA ▸ hv_MA)
  choose q hq using fun i : Fin (n + 1) ↦ hdchain (Fin.le_last i)
  have hprod : eK.coord (Fin.last n) z • v =
      ∑ i : Fin (n + 1), (cz (Fin.last n) * q i * cv i) • (d i • eK i) := by
    rw [hfz, ← Subalgebra.smul_def, ← hcv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul, hq i]
    congr 1; ring
  rw [← hzy, LinearMap.coe_restrictScalars, hprod]
  exact (hNA ▸ sum_mem fun i _ ↦ Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩))

omit [IsDedekindDomain R] [IsFractionRing R K] in
private theorem finrank_ker_coord_eq {n : ℕ} (M : Submodule R V) (hM : M.FG)
    (hspanM : Submodule.span K (M : Set V) = ⊤) (hk : Module.finrank K V = n + 1)
    (f : V →ₗ[K] K) {v : V} (hv1 : f v = 1) :
    Module.finrank K (LinearMap.ker f) = n := by
  have : FiniteDimensional K V := Module.finite_def.mpr
    ⟨hM.choose, by rw [← Submodule.span_span_of_tower R, hM.choose_spec, hspanM]⟩
  have hrange : LinearMap.range f = ⊤ := eq_top_iff.mpr fun t _ ↦
    ⟨t • v, by rw [map_smul, hv1, smul_eq_mul, mul_one]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_self, hk] at hrank
  omega

omit [IsDedekindDomain R] [IsFractionRing R K] in
private theorem repr_mkFinSnoc {n : ℕ} {f : V →ₗ[K] K} {v : V}
    (b' : Basis (Fin n) K (LinearMap.ker f)) (b : Basis (Fin (n + 1)) K V)
    (hb_cast : ∀ j : Fin n, b j.castSucc = (b' j : V)) (hb_last : b (Fin.last n) = v)
    (x : V) (hx : x - f x • v ∈ LinearMap.ker f) :
    b.repr x (Fin.last n) = f x ∧
      ∀ j : Fin n, b.repr x j.castSucc = b'.repr ⟨x - f x • v, hx⟩ j := by
  let y : LinearMap.ker f := ⟨x - f x • v, hx⟩
  have hdecomp : x =
      ∑ i : Fin (n + 1), Fin.snoc (α := fun _ ↦ K) (fun j ↦ b'.repr y j) (f x) i • b i := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hb_last]
    have hy : (y : V) = ∑ j : Fin n, b'.repr y j • b j.castSucc := by
      conv_lhs => rw [← b'.sum_repr y, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Submodule.coe_smul, hb_cast]
    rw [← hy]; dsimp [y]; abel
  refine ⟨?_, fun j ↦ ?_⟩
  · conv_lhs => rw [hdecomp]
    rw [b.repr_sum_self, Fin.snoc_last]
  · conv_lhs => rw [hdecomp]
    rw [b.repr_sum_self, Fin.snoc_castSucc]

omit [IsDedekindDomain R] [IsFractionRing R K] in
private theorem mem_iff_snoc_of_splitting {n : ℕ} (L : Submodule R V) (f : V →ₗ[K] K) {v : V}
    (hv1 : f v = 1) (hvL : ∀ t ∈ L.map (f.restrictScalars R), t • v ∈ L)
    (b' : Basis (Fin n) K (LinearMap.ker f)) (b : Basis (Fin (n + 1)) K V)
    (hb_cast : ∀ j : Fin n, b j.castSucc = (b' j : V)) (hb_last : b (Fin.last n) = v)
    (𝔩' : Fin n → FractionalIdeal R⁰ K) (I_L : FractionalIdeal R⁰ K)
    (hI_L : (I_L : Submodule R K) = L.map (f.restrictScalars R))
    (hL' : ∀ y : LinearMap.ker f, (y : V) ∈ L ↔ ∀ j, b'.repr y j ∈ 𝔩' j) (x : V) :
    x ∈ L ↔
      ∀ i : Fin (n + 1), b.repr x i ∈ Fin.snoc (α := fun _ ↦ FractionalIdeal R⁰ K) 𝔩' I_L i := by
  have hx_ker : x - f x • v ∈ LinearMap.ker f := by rw [LinearMap.mem_ker]; simp [hv1]
  obtain ⟨hlast, hcast⟩ := repr_mkFinSnoc b' b hb_cast hb_last x hx_ker
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_last, Fin.snoc_castSucc, hlast, hcast]
  constructor
  · intro hx
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hyL : x - f x • v ∈ L := L.sub_mem hx (hvL (f x) (Submodule.mem_map_of_mem hx))
      exact (hL' ⟨x - f x • v, hx_ker⟩).mp hyL j
    · rw [← FractionalIdeal.mem_coeToSubmodule, hI_L]
      exact Submodule.mem_map_of_mem hx
  · rintro ⟨hc, hl⟩
    have hyL : x - f x • v ∈ L := (hL' ⟨x - f x • v, hx_ker⟩).mpr hc
    have hl' : f x ∈ L.map (f.restrictScalars R) := by
      rwa [← hI_L, FractionalIdeal.mem_coeToSubmodule]
    simpa using L.add_mem hyL (hvL (f x) hl')

private theorem semilocal_snf_of_lattice_pair {n : ℕ} (M N : Submodule R V) (hNM : N ≤ M)
    (hM : M.FG) (hspan : Submodule.span K (N : Set V) = ⊤) (hk : Module.finrank K V = n + 1)
    (S : Finset (HeightOneSpectrum R)) :
    let A := semilocalAlg R K S
    ∃ (eK : Basis (Fin (n + 1)) K V) (d : Fin (n + 1) → A),
      (∀ i, d i ≠ 0) ∧ (∀ ⦃i j : Fin (n + 1)⦄, i ≤ j → d i ∣ d j) ∧
      Submodule.span A (M : Set V) = Submodule.span A (Set.range eK) ∧
      Submodule.span A (N : Set V) = Submodule.span A (Set.range fun i ↦ d i • eK i) := by
  classical
  intro A
  have hspanM : Submodule.span K (M : Set V) = ⊤ :=
    top_le_iff.mp (hspan.symm.le.trans (span_mono hNM))
  let T := HeightOneSpectrum.semilocalSubmonoid S
  have : IsLocalization T A := Localization.subalgebra.isLocalization_ofField K T _
  have : IsFractionRing A K := Localization.subalgebra.isFractionRing_ofField K T _
  have : IsPrincipalIdealRing A :=
    HeightOneSpectrum.isPrincipalIdealRing_of_isLocalization_semilocalSubmonoid S A
  let M_A : Submodule A V := Submodule.span A (M : Set V)
  let N_A : Submodule A V := Submodule.span A (N : Set V)
  have hNM_A : N_A ≤ M_A := Submodule.span_mono hNM
  have hMA_fg : M_A.FG := ⟨hM.choose, by rw [← Submodule.span_span_of_tower R, hM.choose_spec]⟩
  have hMA_span : Submodule.span K (M_A : Set V) = ⊤ :=
    top_le_iff.mp (hspanM.symm.le.trans (Submodule.span_mono subset_span))
  have hNA_span : Submodule.span K (N_A : Set V) = ⊤ :=
    top_le_iff.mp (hspan.symm.le.trans (Submodule.span_mono subset_span))
  have := Submodule.IsLattice.of_fg K hMA_fg
  have : M_A.IsFullLattice K := { span_eq_top := hMA_span }
  have : Module.Finite A M_A := Submodule.IsLattice.finite K M_A
  have : Module.Free A M_A := Submodule.IsLattice.free K M_A
  have hrank_M : Module.finrank A M_A = n + 1 := by
    rw [Submodule.finrank_eq_finrank K M_A hMA_span, hk]
  have hrank_N : Module.finrank A (N_A.submoduleOf M_A) = Module.finrank A M_A := by
    rw [← (Submodule.submoduleOfEquivOfLe hNM_A).symm.finrank_eq,
      Submodule.finrank_eq_finrank K N_A hNA_span, hk, hrank_M]
  obtain ⟨e, d, eN, hd0, hdchain, hde⟩ := Submodule.exists_basis_dvd_of_isPrincipalIdealRing
    (N_A.submoduleOf M_A) (Module.finBasisOfFinrankEq A M_A hrank_M) hrank_N
  let eK : Basis (Fin (n + 1)) K V := e.extendOfIsFullLattice K
  have heK (i : Fin (n + 1)) : eK i = (e i : V) := Basis.extendOfIsFullLattice_apply K e i
  have hspan_MA : M_A = Submodule.span A (Set.range eK) := by
    have hr : Set.range eK = M_A.subtype '' Set.range e := by ext x; simp [heK]
    rw [hr, ← Submodule.map_span, e.span_eq, Submodule.map_subtype_top]
  have hspan_NA : N_A = Submodule.span A (Set.range fun i ↦ d i • eK i) := by
    have hr : Set.range (fun i ↦ d i • eK i) =
        (M_A.subtype ∘ (N_A.submoduleOf M_A).subtype) '' Set.range eN := by
      ext x
      simp only [Set.mem_range, Set.mem_image, Function.comp_apply, Submodule.coe_subtype,
        exists_exists_eq_and, heK]
      exact exists_congr fun i ↦ by simp only [hde i, Submodule.coe_smul, eq_comm]
    rw [hr, Set.image_comp, ← Submodule.map_span, ← Submodule.map_span, eN.span_eq,
      Submodule.map_subtype_top, Submodule.map_subtype_submoduleOf, inf_eq_left.mpr hNM_A]
  exact ⟨eK, d, hd0, hdchain, hspan_MA, hspan_NA⟩

private theorem glue_pseudoBasis_pair_of_split {n : ℕ} (M N : Submodule R V) (hNM : N ≤ M)
    (hM : M.FG) (hN : N.FG) (hspan : Submodule.span K (N : Set V) = ⊤)
    (hspanM : Submodule.span K (M : Set V) = ⊤) {c : R} (hc0 : c ≠ 0) (hcM : ∀ m ∈ M, c • m ∈ N)
    (S : Finset (HeightOneSpectrum R)) (hS : ∀ v : HeightOneSpectrum R, c ∈ v.asIdeal → v ∈ S)
    (eK : Basis (Fin (n + 1)) K V) (d : Fin (n + 1) → semilocalAlg R K S) (hd0 : ∀ i, d i ≠ 0)
    (hdchain : ∀ ⦃i j : Fin (n + 1)⦄, i ≤ j → d i ∣ d j)
    (hspan_MA : Submodule.span (semilocalAlg R K S) (M : Set V) =
      Submodule.span (semilocalAlg R K S) (Set.range eK))
    (hspan_NA : Submodule.span (semilocalAlg R K S) (N : Set V) =
      Submodule.span (semilocalAlg R K S) (Set.range fun i ↦ d i • eK i))
    {v : V} (hv1 : eK.coord (Fin.last n) v = 1)
    (hvM : ∀ t ∈ M.map ((eK.coord (Fin.last n)).restrictScalars R), t • v ∈ M)
    (hvN : ∀ y ∈ N.map ((eK.coord (Fin.last n)).restrictScalars R), y • v ∈ N)
    (b' : Basis (Fin n) K (LinearMap.ker (eK.coord (Fin.last n))))
    (𝔞' : Fin n → FractionalIdeal R⁰ K) (𝔡' : Fin n → Ideal R)
    (h𝔞'0 : ∀ i, 𝔞' i ≠ 0) (h𝔡'0 : ∀ i, 𝔡' i ≠ ⊥)
    (h𝔡'chain : ∀ ⦃i j : Fin n⦄, i ≤ j → 𝔡' i ∣ 𝔡' j)
    (hM' : ∀ x : LinearMap.ker (eK.coord (Fin.last n)), (x : V) ∈ M ↔ ∀ i, b'.repr x i ∈ 𝔞' i)
    (hN' : ∀ x : LinearMap.ker (eK.coord (Fin.last n)),
      (x : V) ∈ N ↔ ∀ i, b'.repr x i ∈ (𝔡' i : FractionalIdeal R⁰ K) * 𝔞' i) :
    ∃ (b : Basis (Fin (n + 1)) K V) (𝔞 : Fin (n + 1) → FractionalIdeal R⁰ K)
      (𝔡 : Fin (n + 1) → Ideal R),
      (∀ i, 𝔞 i ≠ 0) ∧ (∀ i, 𝔡 i ≠ ⊥) ∧ (∀ ⦃i j⦄, i ≤ j → 𝔡 i ∣ 𝔡 j) ∧
      (∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ 𝔞 i) ∧
      (∀ x, x ∈ N ↔ ∀ i, b.repr x i ∈ (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i) := by
  let f := eK.coord (Fin.last n)
  have hf_v : f v = 1 := hv1
  let b : Basis (Fin (n + 1)) K V := Module.Basis.mkFinSnoc b' v
    (fun c x hx hc ↦ by
      have hfc := congrArg f hc
      rw [map_add, map_smul, smul_eq_mul, hf_v, LinearMap.mem_ker.mp hx, mul_one, add_zero,
        map_zero] at hfc
      exact hfc)
    (fun z ↦ ⟨-f z, by
      rw [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul, hf_v, mul_one, add_neg_cancel]⟩)
  let I_M' : FractionalIdeal R⁰ K :=
    ⟨M.map (f.restrictScalars R), FractionalIdeal.isFractional_of_fg (hM.map _)⟩
  let I_N' : FractionalIdeal R⁰ K :=
    ⟨N.map (f.restrictScalars R), FractionalIdeal.isFractional_of_fg (hN.map _)⟩
  have hIM'0 : I_M' ≠ 0 := fun h0 ↦ map_coord_ne_bot M hspanM eK <| by
    simpa [I_M'] using congrArg (FractionalIdeal.coeToSubmodule (R := R) (P := K)) h0
  have hIN'0 : I_N' ≠ 0 := fun h0 ↦ map_coord_ne_bot N hspan eK <| by
    simpa [I_N'] using congrArg (FractionalIdeal.coeToSubmodule (R := R) (P := K)) h0
  have hINM : I_N' ≤ I_M' := Submodule.map_mono (f := f.restrictScalars R) hNM
  obtain ⟨𝔡_last, h𝔡_last⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp
    (calc I_N' * I_M'⁻¹ ≤ I_M' * I_M'⁻¹ := mul_le_mul_left hINM _
      _ = 1 := mul_inv_cancel₀ hIM'0)
  have h𝔡_last0 : 𝔡_last ≠ ⊥ := fun h0 ↦ by
    have hmul0 : I_N' * I_M'⁻¹ = 0 := by rw [← h𝔡_last, h0, FractionalIdeal.coeIdeal_bot]
    exact (mul_eq_zero.mp hmul0).elim hIN'0 (inv_ne_zero hIM'0)
  have hlast_dvd := dvd_last_of_snoc_atPrime M N hc0 hcM S hS eK d hd0 hdchain hspan_MA hspan_NA
    b' 𝔞' 𝔡' h𝔞'0 h𝔡'0 h𝔡'chain hM' hN' hIM'0 hIN'0 rfl rfl h𝔡_last0 h𝔡_last
  refine ⟨b, Fin.snoc 𝔞' I_M', Fin.snoc 𝔡' 𝔡_last,
    Fin.lastCases (by simpa using hIM'0) (fun i ↦ by simpa using h𝔞'0 i),
    Fin.lastCases (by simpa using h𝔡_last0) (fun i ↦ by simpa using h𝔡'0 i),
    Fin.lastCases (fun j hij ↦ (le_antisymm (Fin.le_last j) hij) ▸ dvd_rfl)
      (fun i' ↦ Fin.lastCases (fun _ ↦ by simpa using hlast_dvd i')
        fun j' hij' ↦ by simpa using h𝔡'chain (Fin.castSucc_le_castSucc_iff.mp hij')), ?_, ?_⟩
  · exact mem_iff_snoc_of_splitting M f hv1 hvM b' b
      (fun j ↦ by simp [b, Module.Basis.coe_mkFinSnoc]) (by simp [b, Module.Basis.coe_mkFinSnoc])
      𝔞' I_M' rfl hM'
  · have hmul_last : (𝔡_last : FractionalIdeal R⁰ K) * I_M' = I_N' := by
      rw [h𝔡_last, mul_assoc, inv_mul_cancel₀ hIM'0, mul_one]
    have hsnoc (i : Fin (n + 1)) :
        ((Fin.snoc (α := fun _ ↦ Ideal R) 𝔡' 𝔡_last i : Ideal R) : FractionalIdeal R⁰ K) *
          Fin.snoc (α := fun _ ↦ FractionalIdeal R⁰ K) 𝔞' I_M' i =
          Fin.snoc (α := fun _ ↦ FractionalIdeal R⁰ K)
            (fun j ↦ (𝔡' j : FractionalIdeal R⁰ K) * 𝔞' j) I_N' i :=
      Fin.lastCases (by simpa using hmul_last) (fun j ↦ by simp) i
    intro x
    simpa only [hsnoc] using
      mem_iff_snoc_of_splitting N f hv1 hvN b' b
        (fun j ↦ by simp [b, Module.Basis.coe_mkFinSnoc])
        (by simp [b, Module.Basis.coe_mkFinSnoc])
        (fun j ↦ (𝔡' j : FractionalIdeal R⁰ K) * 𝔞' j) I_N' rfl hN' x

private theorem exists_pseudoBasis_pair_of_le_succ {n : ℕ}
    (ih : ∀ {W : Type uV} [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]
      (M N : Submodule R W), N ≤ M → M.FG → Submodule.span K (N : Set W) = ⊤ →
      Module.finrank K W = n →
      ∃ (b : Basis (Fin n) K W) (𝔞 : Fin n → FractionalIdeal R⁰ K) (𝔡 : Fin n → Ideal R),
        (∀ i, 𝔞 i ≠ 0) ∧ (∀ i, 𝔡 i ≠ ⊥) ∧ (∀ ⦃i j⦄, i ≤ j → 𝔡 i ∣ 𝔡 j) ∧
        (∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ 𝔞 i) ∧
        (∀ x, x ∈ N ↔ ∀ i, b.repr x i ∈ (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i))
    (M N : Submodule R V) (hNM : N ≤ M) (hM : M.FG)
    (hspan : Submodule.span K (N : Set V) = ⊤) (hk : Module.finrank K V = n + 1) :
    ∃ (b : Basis (Fin (n + 1)) K V) (𝔞 : Fin (n + 1) → FractionalIdeal R⁰ K)
      (𝔡 : Fin (n + 1) → Ideal R),
      (∀ i, 𝔞 i ≠ 0) ∧ (∀ i, 𝔡 i ≠ ⊥) ∧ (∀ ⦃i j⦄, i ≤ j → 𝔡 i ∣ 𝔡 j) ∧
      (∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ 𝔞 i) ∧
      (∀ x, x ∈ N ↔ ∀ i, b.repr x i ∈ (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i) := by
  classical
  have := isNoetherian_of_fg_of_noetherian M hM
  have hN : N.FG := Submodule.FG.of_le_of_isNoetherian hNM
  have hspanM : Submodule.span K (M : Set V) = ⊤ :=
    top_le_iff.mp (hspan.symm.le.trans (span_mono hNM))
  obtain ⟨c, hc0, hcM⟩ := Submodule.IsLattice.exists_ne_zero_forall_smul_mem K N hspan hM
  have hfin : {v : HeightOneSpectrum R | v.asIdeal ∣ Ideal.span {c}}.Finite :=
    Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr hc0)
  let S : Finset (HeightOneSpectrum R) := hfin.toFinset
  have hS : ∀ v : HeightOneSpectrum R, c ∈ v.asIdeal → v ∈ S := fun v hv ↦
    hfin.mem_toFinset.mpr (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hv))
  obtain ⟨eK, d, hd0, hdchain, hspan_MA, hspan_NA⟩ :=
    semilocal_snf_of_lattice_pair M N hNM hM hspan hk S
  obtain ⟨v, hv1, hvM, hv_MA⟩ := exists_splitting_vec_mem_semilocal M hM hspanM S eK hspan_MA
  have hvN := smul_mem_of_mem_map_coord_N M N hNM hcM S hS eK d hdchain hspan_MA hspan_NA hvM hv_MA
  let V' := LinearMap.ker (eK.coord (Fin.last n))
  let M' : Submodule R V' := M.comap (V'.subtype.restrictScalars R)
  let N' : Submodule R V' := N.comap (V'.subtype.restrictScalars R)
  have hM' : M'.FG := Submodule.fg_of_fg_map_injective (V'.subtype.restrictScalars R)
    Subtype.val_injective (Submodule.FG.of_le_of_isNoetherian (Submodule.map_comap_le _ _))
  have hspan' : Submodule.span K (N' : Set V') = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨r, hr0, hrx⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem K N hspan (x : V)
    have hrK0 : algebraMap R K r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr0
    have hrx' : r • x ∈ N' := Submodule.mem_comap.mpr (by simpa using hrx)
    rw [show x = (algebraMap R K r)⁻¹ • (r • x) by
      rw [← algebraMap_smul K r x, smul_smul, inv_mul_cancel₀ hrK0, one_smul]]
    exact Submodule.smul_mem _ _ (subset_span hrx')
  obtain ⟨b', 𝔞', 𝔡', h𝔞'0, h𝔡'0, h𝔡'chain, hM', hN'⟩ := ih M' N' (Submodule.comap_mono hNM) hM'
    hspan' (finrank_ker_coord_eq M hM hspanM hk (eK.coord (Fin.last n)) hv1)
  exact glue_pseudoBasis_pair_of_split M N hNM hM hN hspan hspanM hc0 hcM S hS eK d hd0 hdchain
    hspan_MA hspan_NA hv1 hvM hvN b' 𝔞' 𝔡' h𝔞'0 h𝔡'0 h𝔡'chain hM' hN'

omit [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V] in
/-- Induction on `k = Module.finrank K V` for `Submodule.exists_pseudoBasis_pair_of_le`. -/
private theorem exists_pseudoBasis_pair_of_le_aux :
    ∀ (k : ℕ) {V : Type uV} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
      (M N : Submodule R V), N ≤ M → M.FG → Submodule.span K (N : Set V) = ⊤ →
      Module.finrank K V = k →
      ∃ (b : Basis (Fin k) K V) (𝔞 : Fin k → FractionalIdeal R⁰ K) (𝔡 : Fin k → Ideal R),
        (∀ i, 𝔞 i ≠ 0) ∧ (∀ i, 𝔡 i ≠ ⊥) ∧ (∀ ⦃i j⦄, i ≤ j → 𝔡 i ∣ 𝔡 j) ∧
        (∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ 𝔞 i) ∧
        (∀ x, x ∈ N ↔ ∀ i, b.repr x i ∈ (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i)
  | 0, _, _, _, _, _, M, N, hNM, hM, hspan, hk => by
    have hspanM : Submodule.span K (M : Set _) = ⊤ :=
      top_le_iff.mp (hspan.symm.le.trans (span_mono hNM))
    have : FiniteDimensional K _ := Module.finite_def.mpr
      ⟨hM.choose, by rw [← Submodule.span_span_of_tower R, hM.choose_spec, hspanM]⟩
    have : Subsingleton _ := Module.finrank_zero_iff.mp hk
    exact ⟨Basis.empty _, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun x ↦ ⟨fun _ i ↦ i.elim0, fun _ ↦ Subsingleton.elim x 0 ▸ M.zero_mem⟩,
      fun x ↦ ⟨fun _ i ↦ i.elim0, fun _ ↦ Subsingleton.elim x 0 ▸ N.zero_mem⟩⟩
  | n + 1, _, _, _, _, _, M, N, hNM, hM, hspan, hk =>
    exists_pseudoBasis_pair_of_le_succ (exists_pseudoBasis_pair_of_le_aux n) M N hNM hM hspan hk

/-- **Simultaneous pseudo-basis (invariant factor form).** Given full `R`-lattices `N ≤ M` in a
`K`-vector space `V`, there exist a `K`-basis `b` of `V`, nonzero fractional ideals `𝔞 i`, and
nonzero integral ideals `𝔡 0 ∣ 𝔡 1 ∣ ⋯ ∣ 𝔡 (n - 1)` such that `M = ⊕ i, 𝔞 i • b i` and
`N = ⊕ i, 𝔡 i • 𝔞 i • b i`. -/
theorem exists_pseudoBasis_pair_of_le (M N : Submodule R V) (hNM : N ≤ M) (hM : M.FG)
    (hspan : Submodule.span K (N : Set V) = ⊤) :
    ∃ (b : Basis (Fin (Module.finrank K V)) K V)
      (𝔞 : Fin (Module.finrank K V) → FractionalIdeal R⁰ K)
      (𝔡 : Fin (Module.finrank K V) → Ideal R),
      (∀ i, 𝔞 i ≠ 0) ∧ (∀ i, 𝔡 i ≠ ⊥) ∧ (∀ ⦃i j⦄, i ≤ j → 𝔡 i ∣ 𝔡 j) ∧
      (∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ 𝔞 i) ∧
      (∀ x, x ∈ N ↔ ∀ i, b.repr x i ∈ (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i) :=
  exists_pseudoBasis_pair_of_le_aux (Module.finrank K V) M N hNM hM hspan rfl

omit [IsDedekindDomain R] [IsFractionRing R K] in
private theorem span_map_lsmul_eq_top (N : Submodule R V)
    (hspanN : Submodule.span K (N : Set V) = ⊤) {c : R} (hcK0 : algebraMap R K c ≠ 0) :
    Submodule.span K ((N.map (Algebra.lsmul R R V c) : Submodule R V) : Set V) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let L : Submodule K V :=
    Submodule.span K ((N.map (Algebra.lsmul R R V c) : Submodule R V) : Set V)
  have hN_le : (N : Set V) ⊆ (L : Set V) := fun y hy ↦ by
    have hcy : c • y ∈ N.map (Algebra.lsmul R R V c) := ⟨y, hy, rfl⟩
    have hy_eq : y = (algebraMap R K c)⁻¹ • (algebraMap R K c • y) := by
      rw [smul_smul, inv_mul_cancel₀ hcK0, one_smul]
    rw [hy_eq, algebraMap_smul]
    exact L.smul_mem _ (subset_span hcy)
  exact (Submodule.span_le (p := L)).mpr hN_le (hspanN ▸ Submodule.mem_top)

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
  have hN'M : N' ≤ M := by rintro _ ⟨x, hx, rfl⟩; exact hc x hx
  have hcK0 : algebraMap R K c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hc0
  obtain ⟨b, 𝔞, 𝔡, h𝔞0, h𝔡0, h𝔡chain, hMb, hN'b⟩ :=
    exists_pseudoBasis_pair_of_le M N' hN'M hM (span_map_lsmul_eq_top N hspanN hcK0)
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
    dsimp only; rw [hinv i, hinv j]
    exact mul_le_mul_right ((FractionalIdeal.coeIdeal_le_coeIdeal K).mpr (Ideal.dvd_iff_le.mp
      (h𝔡chain hij))) cI⁻¹
  · have hx_iff : x ∈ N ↔ c • x ∈ N' := by
      refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun h ↦ ?_⟩
      have h' := (Submodule.mem_map_lsmul_iff (K := K) hcK0 N (c • x)).mp h
      rwa [← algebraMap_smul K c, smul_smul, inv_mul_cancel₀ hcK0, one_smul] at h'
    rw [hx_iff, hN'b]
    refine forall_congr' fun i ↦ ?_
    have hcx : b.repr (c • x) i = algebraMap R K c * b.repr x i := by
      rw [← algebraMap_smul K c, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hmul_eq : (𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i = cI * 𝔟 i := by
      let u : Kˣ := Units.mk0 (algebraMap R K c) hcK0
      simpa [cI, 𝔟, u, mul_left_comm] using
        (FractionalIdeal.spanSingleton_inv_mul_cancel_left u
          ((𝔡 i : FractionalIdeal R⁰ K) * 𝔞 i)).symm
    rw [hcx, hmul_eq]
    exact FractionalIdeal.mul_mem_spanSingleton_mul_iff (P := K) hcK0 (𝔟 i) (b.repr x i)

end SimultaneousPseudoBasis

end Submodule
