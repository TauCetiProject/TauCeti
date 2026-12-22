/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubringCongruence
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Local principal congruence levels cut out by a finite adele

For a Dedekind domain `R` with fraction field `K`, a finite index type `ι`, a finite adele
`k : 𝔸ᶠ[R, K]`, and a finite place `v : HeightOneSpectrum R`, the local principal congruence level
`localCongruenceLevel K ι k v` consists of the matrices `g ∈ GL_n(𝒪_v)` such that
`k v * (g - 1)` has entries in `𝒪_v`. When `k` is the inverse of an integral adele `m`, this is
the local principal congruence subgroup of level `m` at `v`; wherever `k v ∈ 𝒪_v` (for instance
on `A` when `k = mulIndicator Aᶜ x`), it equals the full integral subgroup `GL_n(𝒪_v)` (which is
maximal compact when the residue field is finite).

Cutting `GL_n(𝔸ᶠ)` across a set `S` of finite places yields `congruenceLevelOn K ι S k`. On
integral adelic matrices this is characterized globally by integrality of
`indicatorOne S * k * (g - 1)`, and on `S = Set.univ` with `m * k = 1` every element satisfies
`g - m • Y = 1` for an integral matrix `Y`.

## Main definitions and results

* `IsDedekindDomain.FiniteAdeleRing.localCongruenceLevel`: the local congruence subgroup of
  `GL ι (v.adicCompletion K)` cut out by `k v`.
* `IsDedekindDomain.FiniteAdeleRing.mem_localCongruenceLevel_iff`,
  `IsDedekindDomain.FiniteAdeleRing.localCongruenceLevel_le_range_map`,
  `IsDedekindDomain.FiniteAdeleRing.localCongruenceLevel_eq_range_map_of_mem`,
  `IsDedekindDomain.FiniteAdeleRing.localCongruenceLevel_mulIndicator_compl_eq_of_mem`:
  membership, inclusion in `GL_n(𝒪_v)`, and maximality where `k` is integral.
* `IsDedekindDomain.FiniteAdeleRing.congruenceLevelOn`,
  `IsDedekindDomain.FiniteAdeleRing.congruenceLevelOn_def`,
  `IsDedekindDomain.FiniteAdeleRing.mem_congruenceLevelOn_iff`,
  `IsDedekindDomain.FiniteAdeleRing.congruenceLevelOn_univ_le_range_integralGL`,
  `IsDedekindDomain.FiniteAdeleRing.mem_congruenceLevelOn_iff_indicatorOne_mul`,
  `IsDedekindDomain.FiniteAdeleRing.exists_integral_sub_smul_eq_one_of_mem_congruenceLevelOn_univ`:
  global assembly over `S`, indicator-entry characterization, and `g - m • Y = 1` factorization.
* `IsDedekindDomain.FiniteAdeleRing.mem_congruenceLevelOn_univ_iff`: when `k` is integral outside
  a set `T` of places, the level over all places is integrality outside `T` together with the level
  on `T`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/GaloisRep/BaseChange/CongruenceLevelMatching.lean` (`New.congruenceLevel`,
`New.mem_congruenceLevel`, `New.mem_localLevel_congruenceLevel`,
`New.congruenceLevel_adeleOneOn_eq_localIntGL_of_mem`, `New.comap_localLevel_congruenceLevel_le`).

`mem_congruenceLevelOn_univ_iff` is adapted from `New.Filling.mem_unitaryLevel_iff` in
`src/New/Spanning/MainTerm/FillingLevel.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), stated there for the unitary level of filling
data and the completions at `T`.
-/

public section
noncomputable section

open Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The local congruence subgroup of `GL ι (v.adicCompletion K)` consisting of matrices
`g ∈ GL_n(𝒪_v)` with `k v * (g - 1)` integral entrywise. -/
def localCongruenceLevel (k : 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R) :
    Subgroup (GL ι (v.adicCompletion K)) :=
  TauCeti.subringCongruenceSubgroup ι (v.adicCompletionIntegers K).toSubring (k v)

variable {K ι}

/-- Membership in `localCongruenceLevel K ι k v`. -/
theorem mem_localCongruenceLevel_iff {k : 𝔸ᶠ[R, K]} {v : HeightOneSpectrum R}
    {g : GL ι (v.adicCompletion K)} :
    g ∈ localCongruenceLevel K ι k v ↔
      g ∈ (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range ∧
        ∀ i j : ι, k v * ((g : Matrix ι ι (v.adicCompletion K)) - 1) i j ∈
          v.adicCompletionIntegers K := by
  rw [localCongruenceLevel, TauCeti.mem_subringCongruenceSubgroup,
    GeneralLinearGroup.mem_range_map_iff_of_injective (ValuationSubring.subtype_injective _),
    Subring.mem_matrix, Subring.mem_matrix, Subring.mem_matrix, ← and_assoc]
  simp

/-- Every local congruence level is contained in `GL_n(𝒪_v)`. -/
theorem localCongruenceLevel_le_range_map (k : 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R) :
    localCongruenceLevel K ι k v ≤
      (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range :=
  fun _ hg ↦ (mem_localCongruenceLevel_iff.mp hg).left

/-- When `k v` is locally integral, `localCongruenceLevel K ι k v` is all of `GL_n(𝒪_v)`. -/
@[simp]
theorem localCongruenceLevel_eq_range_map_of_mem {k : 𝔸ᶠ[R, K]} {v : HeightOneSpectrum R}
    (hk : k v ∈ v.adicCompletionIntegers K) :
    localCongruenceLevel K ι k v =
      (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range := by
  refine le_antisymm (localCongruenceLevel_le_range_map k v) fun g hg ↦
    mem_localCongruenceLevel_iff.mpr ⟨hg, fun i j ↦ ?_⟩
  obtain ⟨g₀, rfl⟩ := hg
  refine mul_mem hk (sub_mem ?_ ?_)
  · simp [GeneralLinearGroup.map_apply]
  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- On any place `v ∈ A`, the local congruence level of `mulIndicator Aᶜ x` is all of
`GL_n(𝒪_v)`. -/
theorem localCongruenceLevel_mulIndicator_compl_eq_of_mem {A : Set (HeightOneSpectrum R)}
    (x : 𝔸ᶠ[R, K]) {v : HeightOneSpectrum R} (hv : v ∈ A) :
    localCongruenceLevel K ι (mulIndicator Aᶜ x) v =
      (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range :=
  localCongruenceLevel_eq_range_map_of_mem <| by
    rw [mulIndicator_apply_of_notMem _ (Set.notMem_compl_iff.mpr hv)]
    exact one_mem _

variable (K ι) in
/-- The global subgroup of `GL ι 𝔸ᶠ[R, K]` cut out by `localCongruenceLevel K ι k v` at every
place `v ∈ S`. -/
def congruenceLevelOn (S : Set (HeightOneSpectrum R)) (k : 𝔸ᶠ[R, K]) : Subgroup (GL ι 𝔸ᶠ[R, K]) :=
  ⨅ v ∈ S, (localCongruenceLevel K ι k v).comap (GeneralLinearGroup.map (proj K v))

/-- Definitional lattice characterization of `congruenceLevelOn K ι S k` as an indexed infimum of
comaps of local congruence levels. -/
theorem congruenceLevelOn_def (S : Set (HeightOneSpectrum R)) (k : 𝔸ᶠ[R, K]) :
    congruenceLevelOn K ι S k =
      ⨅ v ∈ S, (localCongruenceLevel K ι k v).comap (GeneralLinearGroup.map (proj K v)) :=
  (rfl)

/-- Membership in `congruenceLevelOn K ι S k` is checked place by place on `S`. -/
theorem mem_congruenceLevelOn_iff {S : Set (HeightOneSpectrum R)} {k : 𝔸ᶠ[R, K]}
    {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ congruenceLevelOn K ι S k ↔
      ∀ v ∈ S, GeneralLinearGroup.map (proj K v) g ∈ localCongruenceLevel K ι k v := by
  simp [congruenceLevelOn]

/-- **Congruence levels outside finitely many places.** If `k` is integral at every place outside
`T`, then `g` lies in `congruenceLevelOn K ι Set.univ k` if and only if `g` lies in `GL_n(𝒪_v)` at
every place `v` outside `T` and in `congruenceLevelOn K ι T k`. -/
theorem mem_congruenceLevelOn_univ_iff {T : Set (HeightOneSpectrum R)} {k : 𝔸ᶠ[R, K]}
    (hk : ∀ v ∉ T, k v ∈ v.adicCompletionIntegers K) {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ congruenceLevelOn K ι Set.univ k ↔
      (∀ v ∉ T, GeneralLinearGroup.map (proj K v) g ∈
        (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range) ∧
        g ∈ congruenceLevelOn K ι T k := by
  simp only [mem_congruenceLevelOn_iff, Set.mem_univ, forall_const]
  refine ⟨fun h ↦ ⟨fun v _ ↦ localCongruenceLevel_le_range_map k v (h v), fun v _ ↦ h v⟩,
    fun h v ↦ ?_⟩
  by_cases hv : v ∈ T
  · exact h.2 v hv
  · rw [localCongruenceLevel_eq_range_map_of_mem (hk v hv)]
    exact h.1 v hv

/-- Every element of `congruenceLevelOn K ι Set.univ k` lies in the range of `integralGL`. -/
theorem congruenceLevelOn_univ_le_range_integralGL (k : 𝔸ᶠ[R, K]) :
    congruenceLevelOn K ι Set.univ k ≤ (integralGL K ι).range := fun _ hg ↦
  mem_range_integralGL_iff_forall_place.mpr fun v ↦
    localCongruenceLevel_le_range_map k v ((mem_congruenceLevelOn_iff.mp hg) v trivial)

/-- An integral adelic matrix `g` lies in `congruenceLevelOn K ι S k` iff every entry of
`indicatorOne S * k * (g - 1)` is integral. -/
theorem mem_congruenceLevelOn_iff_indicatorOne_mul {S : Set (HeightOneSpectrum R)} {k : 𝔸ᶠ[R, K]}
    {g : GL ι 𝔸ᶠ[R, K]} (hg : g ∈ (integralGL K ι).range) :
    g ∈ congruenceLevelOn K ι S k ↔
      ∀ i j : ι, indicatorOne S * k * ((g : Matrix ι ι 𝔸ᶠ[R, K]) - 1) i j ∈
        integralAdeles R K := by
  rw [mem_congruenceLevelOn_iff]
  have hplace := mem_range_integralGL_iff_forall_place.mp hg
  constructor
  · intro h i j
    refine mem_integralAdeles.mpr fun v ↦ ?_
    by_cases hv : v ∈ S
    · by_cases hij : i = j <;>
        simpa [hv, hij, Matrix.one_apply] using (mem_localCongruenceLevel_iff.mp (h v hv)).right i j
    · simp [hv]
  · intro h v hv
    refine mem_localCongruenceLevel_iff.mpr ⟨hplace v, fun i j ↦ ?_⟩
    by_cases hij : i = j <;> simpa [hv, hij, Matrix.one_apply] using mem_integralAdeles.mp (h i j) v

/-- If `m * k = 1`, every `g ∈ congruenceLevelOn K ι Set.univ k` lies in `GL_n(Ô)` and satisfies
`g - m • Y = 1` for an integral matrix `Y`. -/
theorem exists_integral_sub_smul_eq_one_of_mem_congruenceLevelOn_univ {m k : 𝔸ᶠ[R, K]}
    (hmk : m * k = 1) {g : GL ι 𝔸ᶠ[R, K]} (hg : g ∈ congruenceLevelOn K ι Set.univ k) :
    g ∈ (integralGL K ι).range ∧ ∃ Y : Matrix ι ι (integralAdeles R K),
      (g : Matrix ι ι 𝔸ᶠ[R, K]) - m • Y.map (integralAdeles R K).val.toRingHom = 1 := by
  have hg_int : g ∈ (integralGL K ι).range := congruenceLevelOn_univ_le_range_integralGL k hg
  have hent (i j : ι) : k * ((g : Matrix ι ι 𝔸ᶠ[R, K]) - 1) i j ∈ integralAdeles R K := by
    simpa using ((mem_congruenceLevelOn_iff_indicatorOne_mul hg_int).mp hg) i j
  refine ⟨hg_int, Matrix.of fun i j ↦ ⟨_, hent i j⟩, Matrix.ext fun i j ↦ ?_⟩
  simp [← mul_assoc, hmk]

end IsDedekindDomain.FiniteAdeleRing
