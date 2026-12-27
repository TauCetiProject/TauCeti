/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The local levels `K₀(𝔭_vᵉ)` and `K₁(𝔭_vᵉ)` of `GL₂(K_v)`

Let `R` be a Dedekind domain with fraction field `K`, and for a finite place `v` write
`𝒪_v ⊆ K_v` for the completions and `𝔭_v` for the maximal ideal of `𝒪_v`. The local congruence
levels of `GL₂(K_v)` at depth `e` are

* `K₀(𝔭_vᵉ) = {[[a, b], [c, d]] ∈ GL₂(𝒪_v) : c ∈ 𝔭_vᵉ}` and
* `K₁(𝔭_vᵉ) = {[[a, b], [c, d]] ∈ GL₂(𝒪_v) : c ∈ 𝔭_vᵉ, d - 1 ∈ 𝔭_vᵉ}`,

the images of `TauCeti.GL2K0` and `TauCeti.GL2K1` over `𝒪_v`; at depth `0` both are `GL₂(𝒪_v)`.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.localLevel0 K v e`, `localLevel1 K v e`: the local levels
  `K₀(𝔭_vᵉ)` and `K₁(𝔭_vᵉ)` of `GL₂(K_v)`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.mem_localLevel0_iff`, `mem_localLevel1_iff`: entry
  conditions on the local levels, read through the `v`-adic valuation.
* `IsDedekindDomain.FiniteAdeleRing.localLevel1_le_localLevel0`, `localLevel0_antitone`,
  `localLevel1_antitone`, `localLevel0_zero`, `localLevel1_zero`: comparison of the levels and
  their value at depth `0`.
* `IsDedekindDomain.FiniteAdeleRing.isOpen_localLevel0`, `isOpen_localLevel1`: the local levels
  are open in `GL₂(K_v)`.
* `IsDedekindDomain.FiniteAdeleRing.isCompact_localLevel0`, `isCompact_localLevel1`: they are
  compact when the residue field at `v` is finite.

## References

* H. Jacquet and R. P. Langlands, *Automorphic forms on `GL(2)`*, Lecture Notes in Math. 114,
  §2, for the compact subgroups of `GL₂` over a local field.
-/

public section
noncomputable section

open TauCeti IsLocalRing Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The **local level `K₀(𝔭_vᵉ)`** of `GL₂(K_v)`: the matrices `[[a, b], [c, d]] ∈ GL₂(𝒪_v)` with
`c ∈ 𝔭_vᵉ`, the image of `TauCeti.GL2K0` over `𝒪_v`. -/
def localLevel0 (v : HeightOneSpectrum R) (e : ℕ) :
    Subgroup (GL (Fin 2) (v.adicCompletion K)) :=
  (GL2K0 (maximalIdeal (v.adicCompletionIntegers K) ^ e)).map
    (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype)

/-- The **local level `K₁(𝔭_vᵉ)`** of `GL₂(K_v)`: the matrices `[[a, b], [c, d]] ∈ GL₂(𝒪_v)` with
`c ∈ 𝔭_vᵉ` and `d - 1 ∈ 𝔭_vᵉ`, the image of `TauCeti.GL2K1` over `𝒪_v`. -/
def localLevel1 (v : HeightOneSpectrum R) (e : ℕ) :
    Subgroup (GL (Fin 2) (v.adicCompletion K)) :=
  (GL2K1 (maximalIdeal (v.adicCompletionIntegers K) ^ e)).map
    (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype)

/-- `K₀(𝔭_vᵉ)` is the image of `K₀(𝔭_vᵉ) ≤ GL₂(𝒪_v)` in `GL₂(K_v)`. -/
theorem localLevel0_def (v : HeightOneSpectrum R) (e : ℕ) :
    localLevel0 K v e = (GL2K0 (maximalIdeal (v.adicCompletionIntegers K) ^ e)).map
      (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype) :=
  (rfl)

/-- `K₁(𝔭_vᵉ)` is the image of `K₁(𝔭_vᵉ) ≤ GL₂(𝒪_v)` in `GL₂(K_v)`. -/
theorem localLevel1_def (v : HeightOneSpectrum R) (e : ℕ) :
    localLevel1 K v e = (GL2K1 (maximalIdeal (v.adicCompletionIntegers K) ^ e)).map
      (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype) :=
  (rfl)

variable {K}

/-- An integral matrix lies in `K₀(𝔭_vᵉ) ⊆ GL₂(K_v)` exactly when it lies in `K₀(𝔭_vᵉ)` over
`𝒪_v`. -/
@[simp]
theorem map_subtype_mem_localLevel0_iff {v : HeightOneSpectrum R} {e : ℕ}
    {g : GL (Fin 2) (v.adicCompletionIntegers K)} :
    GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype g ∈ localLevel0 K v e ↔
      g ∈ GL2K0 (maximalIdeal (v.adicCompletionIntegers K) ^ e) :=
  Subgroup.mem_map_iff_mem (GeneralLinearGroup.map_injective Subtype.val_injective)

/-- An integral matrix lies in `K₁(𝔭_vᵉ) ⊆ GL₂(K_v)` exactly when it lies in `K₁(𝔭_vᵉ)` over
`𝒪_v`. -/
@[simp]
theorem map_subtype_mem_localLevel1_iff {v : HeightOneSpectrum R} {e : ℕ}
    {g : GL (Fin 2) (v.adicCompletionIntegers K)} :
    GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype g ∈ localLevel1 K v e ↔
      g ∈ GL2K1 (maximalIdeal (v.adicCompletionIntegers K) ^ e) :=
  Subgroup.mem_map_iff_mem (GeneralLinearGroup.map_injective Subtype.val_injective)

/-- **Entry conditions for `K₀(𝔭_vᵉ)`**: `g ∈ GL₂(𝒪_v)` and its lower left entry has valuation at
most `exp (-e)`. -/
theorem mem_localLevel0_iff {v : HeightOneSpectrum R} {e : ℕ}
    {g : GL (Fin 2) (v.adicCompletion K)} :
    g ∈ localLevel0 K v e ↔
      g ∈ (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range ∧
        Valued.v ((g : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 0) ≤
          WithZero.exp (-(e : ℤ)) := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨⟨h, rfl⟩, by simpa using v.mem_maximalIdeal_pow_iff.1 (GL2K0.mem_iff.1 hh)⟩
  · rintro ⟨⟨h, rfl⟩, hc⟩
    exact ⟨h, GL2K0.mem_iff.2 (v.mem_maximalIdeal_pow_iff.2 (by simpa using hc)), rfl⟩

/-- **Entry conditions for `K₁(𝔭_vᵉ)`**: `g ∈ GL₂(𝒪_v)`, and its lower left entry and its lower
right entry minus `1` have valuation at most `exp (-e)`. -/
theorem mem_localLevel1_iff {v : HeightOneSpectrum R} {e : ℕ}
    {g : GL (Fin 2) (v.adicCompletion K)} :
    g ∈ localLevel1 K v e ↔
      g ∈ (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range ∧
        Valued.v ((g : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 0) ≤
          WithZero.exp (-(e : ℤ)) ∧
        Valued.v ((g : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 1 - 1) ≤
          WithZero.exp (-(e : ℤ)) := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨hc, hd⟩ := GL2K1.mem_iff.1 hh
    exact ⟨⟨h, rfl⟩, by simpa using v.mem_maximalIdeal_pow_iff.1 hc,
      by simpa using v.mem_maximalIdeal_pow_iff.1 hd⟩
  · rintro ⟨⟨h, rfl⟩, hc, hd⟩
    exact ⟨h, GL2K1.mem_iff.2 ⟨v.mem_maximalIdeal_pow_iff.2 (by simpa using hc),
      v.mem_maximalIdeal_pow_iff.2 (by simpa using hd)⟩, rfl⟩

variable (K) in
/-- `K₁(𝔭_vᵉ) ⊆ K₀(𝔭_vᵉ)`. -/
theorem localLevel1_le_localLevel0 (v : HeightOneSpectrum R) (e : ℕ) :
    localLevel1 K v e ≤ localLevel0 K v e :=
  Subgroup.map_mono (GL2K1.le_GL2K0 _)

variable (K) in
/-- `K₀(𝔭_vᵉ)` shrinks as the depth `e` grows. -/
theorem localLevel0_antitone (v : HeightOneSpectrum R) : Antitone (localLevel0 K v) :=
  fun _ _ he ↦ Subgroup.map_mono (GL2K0_mono (Ideal.pow_le_pow_right he))

variable (K) in
/-- `K₁(𝔭_vᵉ)` shrinks as the depth `e` grows. -/
theorem localLevel1_antitone (v : HeightOneSpectrum R) : Antitone (localLevel1 K v) :=
  fun _ _ he ↦ Subgroup.map_mono (GL2K1_mono (Ideal.pow_le_pow_right he))

variable (K) in
/-- At depth zero, `K₀(𝔭_v⁰)` is `GL₂(𝒪_v)`. -/
@[simp]
theorem localLevel0_zero (v : HeightOneSpectrum R) :
    localLevel0 K v 0 = (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range := by
  rw [localLevel0, pow_zero, Ideal.one_eq_top, GL2K0_top, ← MonoidHom.range_eq_map]

variable (K) in
/-- At depth zero, `K₁(𝔭_v⁰)` is `GL₂(𝒪_v)`. -/
@[simp]
theorem localLevel1_zero (v : HeightOneSpectrum R) :
    localLevel1 K v 0 = (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range := by
  rw [localLevel1, pow_zero, Ideal.one_eq_top, GL2K1_top, ← MonoidHom.range_eq_map]

variable (K) in
/-- The local level `K₁(𝔭_vᵉ)` is open in `GL₂(K_v)`. -/
theorem isOpen_localLevel1 (v : HeightOneSpectrum R) (e : ℕ) :
    IsOpen (localLevel1 K v e : Set (GL (Fin 2) (v.adicCompletion K))) := by
  -- `GL₂(𝒪_v)` is open, and each entry condition is the preimage of an open valuation ball
  -- under a continuous entry map
  have hB := v.isOpen_setOf_valued_le (K := K) (γ := WithZero.exp (-(e : ℤ))) WithZero.exp_ne_zero
  have hentry (i j : Fin 2) : Continuous fun g : GL (Fin 2) (v.adicCompletion K) ↦
      (g : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) i j :=
    Units.continuous_val.matrix_elem i j
  have h : (localLevel1 K v e : Set (GL (Fin 2) (v.adicCompletion K))) =
      Set.range (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype) ∩
        ((fun g : GL (Fin 2) (v.adicCompletion K) ↦
            (g : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 0) ⁻¹'
              {z | Valued.v z ≤ WithZero.exp (-(e : ℤ))} ∩
          (fun g : GL (Fin 2) (v.adicCompletion K) ↦
            (g : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 1 - 1) ⁻¹'
              {z | Valued.v z ≤ WithZero.exp (-(e : ℤ))}) := by
    ext g
    simp [mem_localLevel1_iff]
  rw [h]
  exact (Valued.isOpenEmbedding_generalLinearGroup_map_valuationSubring _).isOpen_range.inter
    ((hB.preimage (hentry 1 0)).inter (hB.preimage ((hentry 1 1).sub continuous_const)))

variable (K) in
/-- The local level `K₀(𝔭_vᵉ)` is open in `GL₂(K_v)`, as it contains the open `K₁(𝔭_vᵉ)`. -/
theorem isOpen_localLevel0 (v : HeightOneSpectrum R) (e : ℕ) :
    IsOpen (localLevel0 K v e : Set (GL (Fin 2) (v.adicCompletion K))) :=
  Subgroup.isOpen_mono (localLevel1_le_localLevel0 K v e) (isOpen_localLevel1 K v e)

variable (K) in
/-- When the residue field at `v` is finite, `K₀(𝔭_vᵉ)` is compact. -/
theorem isCompact_localLevel0 (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] (e : ℕ) :
    IsCompact (localLevel0 K v e : Set (GL (Fin 2) (v.adicCompletion K))) :=
  -- `v.adicCompletionIntegers K` is defined as `(Valued.v).valuationSubring`, so the containment
  -- in `GL₂(𝒪_v)` has the form the general lemma asks for by unfolding.
  Valued.isCompact_of_isOpen_of_le_range_generalLinearGroup_map_valuationSubring
    (isOpen_localLevel0 K v e) fun _ hg ↦ (mem_localLevel0_iff.1 hg).1

variable (K) in
/-- When the residue field at `v` is finite, `K₁(𝔭_vᵉ)` is compact, as it is closed in the compact
`K₀(𝔭_vᵉ)`. -/
theorem isCompact_localLevel1 (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] (e : ℕ) :
    IsCompact (localLevel1 K v e : Set (GL (Fin 2) (v.adicCompletion K))) :=
  (isCompact_localLevel0 K v e).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_localLevel1 K v e)) (localLevel1_le_localLevel0 K v e)

end IsDedekindDomain.FiniteAdeleRing
