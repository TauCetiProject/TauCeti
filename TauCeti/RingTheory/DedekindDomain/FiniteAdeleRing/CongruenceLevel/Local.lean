/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator

/-!
# Local principal congruence levels cut out by a finite adele

For a Dedekind domain `R` with fraction field `K`, a finite index type `ι`, a finite adele
`k : 𝔸ᶠ[R, K]`, and a finite place `v : HeightOneSpectrum R`, the local principal congruence level
`localCongruenceLevel K ι k v` consists of the matrices `g ∈ GL_n(𝒪_v)` such that
`k v * (g - 1)` has entries in `𝒪_v`. When `k` is the inverse of an integral adele `m`, this is
the local principal congruence subgroup of level `m` at `v`; wherever `k v ∈ 𝒪_v` (for instance
on `A` when `k = mulIndicator Aᶜ x`), it equals the full maximal compact subgroup `GL_n(𝒪_v)`.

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
  `IsDedekindDomain.FiniteAdeleRing.mem_congruenceLevelOn_iff`,
  `IsDedekindDomain.FiniteAdeleRing.congruenceLevelOn_univ_le_range_integralGL`,
  `IsDedekindDomain.FiniteAdeleRing.mem_congruenceLevelOn_iff_indicatorOne_mul`,
  `IsDedekindDomain.FiniteAdeleRing.exists_integral_sub_smul_eq_one_of_mem_congruenceLevelOn_univ`:
  global assembly over `S`, indicator-entry characterization, and `g - m • Y = 1` factorization.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/GaloisRep/BaseChange/CongruenceLevelMatching.lean` (`New.congruenceLevel`,
`New.mem_congruenceLevel`, `New.mem_localLevel_congruenceLevel`,
`New.congruenceLevel_adeleOneOn_eq_localIntGL_of_mem`, `New.comap_localLevel_congruenceLevel_le`).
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
    Subgroup (GL ι (v.adicCompletion K)) where
  carrier := {g | g ∈ (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range ∧
    ∀ i j : ι, k v * ((g : Matrix ι ι (v.adicCompletion K)) - 1) i j ∈
      v.adicCompletionIntegers K}
  one_mem' := ⟨one_mem _, fun i j ↦ by simp⟩
  mul_mem' {g h} hg hh := by
    refine ⟨mul_mem hg.left hh.left, fun i j ↦ ?_⟩
    obtain ⟨h₀, hh₀⟩ := hh.left
    have hh_int (a b : ι) : (h : Matrix ι ι (v.adicCompletion K)) a b ∈
        v.adicCompletionIntegers K := by
      rw [← hh₀]; simp [GeneralLinearGroup.map_apply]
    have hmat : ((g * h : GL ι (v.adicCompletion K)) : Matrix ι ι (v.adicCompletion K)) - 1 =
        ((g : Matrix ι ι (v.adicCompletion K)) - 1) * (h : Matrix ι ι (v.adicCompletion K)) +
          ((h : Matrix ι ι (v.adicCompletion K)) - 1) := by
      simp [sub_mul, Units.val_mul]
    rw [hmat, Matrix.add_apply, mul_add, Matrix.mul_apply, Finset.mul_sum]
    simp_rw [← mul_assoc]
    exact add_mem (sum_mem fun l _ ↦ mul_mem (hg.right i l) (hh_int l j)) (hh.right i j)
  inv_mem' {g} hg := by
    refine ⟨inv_mem hg.left, fun i j ↦ ?_⟩
    obtain ⟨g₀, hg₀⟩ := hg.left
    have hginv (a b : ι) : (↑g⁻¹ : Matrix ι ι (v.adicCompletion K)) a b ∈
        v.adicCompletionIntegers K := by
      rw [← hg₀, ← map_inv]
      exact ((↑g₀⁻¹ : Matrix ι ι (v.adicCompletionIntegers K)) a b).property
    have hmat : (↑g⁻¹ : Matrix ι ι (v.adicCompletion K)) - 1 =
        -(((g : Matrix ι ι (v.adicCompletion K)) - 1) *
          (↑g⁻¹ : Matrix ι ι (v.adicCompletion K))) := by
      simp [sub_mul]
    rw [hmat, Matrix.neg_apply, mul_neg, Matrix.mul_apply, Finset.mul_sum]
    simp_rw [← mul_assoc]
    exact neg_mem (sum_mem fun l _ ↦ mul_mem (hg.right i l) (hginv l j))

variable {K ι}

/-- Membership in `localCongruenceLevel K ι k v`. -/
theorem mem_localCongruenceLevel_iff {k : 𝔸ᶠ[R, K]} {v : HeightOneSpectrum R}
    {g : GL ι (v.adicCompletion K)} :
    g ∈ localCongruenceLevel K ι k v ↔
      g ∈ (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range ∧
        ∀ i j : ι, k v * ((g : Matrix ι ι (v.adicCompletion K)) - 1) i j ∈
          v.adicCompletionIntegers K :=
  Iff.rfl

/-- Every local congruence level is contained in `GL_n(𝒪_v)`. -/
theorem localCongruenceLevel_le_range_map (k : 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R) :
    localCongruenceLevel K ι k v ≤
      (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range :=
  fun _ hg ↦ hg.left

/-- When `k v` is locally integral, `localCongruenceLevel K ι k v` is all of `GL_n(𝒪_v)`. -/
theorem localCongruenceLevel_eq_range_map_of_mem {k : 𝔸ᶠ[R, K]} {v : HeightOneSpectrum R}
    (hk : k v ∈ v.adicCompletionIntegers K) :
    localCongruenceLevel K ι k v =
      (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range := by
  refine le_antisymm (localCongruenceLevel_le_range_map k v) fun g hg ↦ ⟨hg, fun i j ↦ ?_⟩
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

/-- Membership in `congruenceLevelOn K ι S k` is checked place by place on `S`. -/
theorem mem_congruenceLevelOn_iff {S : Set (HeightOneSpectrum R)} {k : 𝔸ᶠ[R, K]}
    {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ congruenceLevelOn K ι S k ↔
      ∀ v ∈ S, GeneralLinearGroup.map (proj K v) g ∈ localCongruenceLevel K ι k v := by
  simp [congruenceLevelOn]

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
    · by_cases hij : i = j <;> simpa [hv, hij, Matrix.one_apply] using (h v hv).right i j
    · simp [hv]
  · intro h v hv
    refine ⟨hplace v, fun i j ↦ ?_⟩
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
