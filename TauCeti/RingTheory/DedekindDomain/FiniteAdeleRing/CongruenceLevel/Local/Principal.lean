/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Local.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Local.Level
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The local principal levels of `GL_n(K_v)`, and compactness of the local levels

Let `R` be a Dedekind domain with fraction field `K`, and for a finite place `v` write
`𝒪_v ⊆ K_v` for the completions and `𝔭_v` for the maximal ideal of `𝒪_v`. For a finite index type
`ι` of size `n`, the **local principal level** of depth `e` is

`K(𝔭_vᵉ) = {g ∈ GL_n(𝒪_v) : g ≡ 1 mod 𝔭_vᵉ} ⊆ GL_n(K_v)`,

the image of the kernel of reduction `GL_n(𝒪_v) → GL_n(𝒪_v ⧸ 𝔭_vᵉ)`. It accompanies the local
levels `K₀(𝔭_vᵉ)` and `K₁(𝔭_vᵉ)` of `GL₂(K_v)`
(`IsDedekindDomain.FiniteAdeleRing.localLevel0`, `localLevel1`): for `n = 2` one has
`K(𝔭_vᵉ) ⊆ K₁(𝔭_vᵉ) ⊆ K₀(𝔭_vᵉ)`. All three are open, and compact when the residue field at `v` is
finite.

The subgroup `IsDedekindDomain.FiniteAdeleRing.localCongruenceLevel K ι k v`, cut out by the
component at `v` of a finite adele `k`, is `K(𝔭_vᵉ)` when that component has valuation `exp e`
(`IsDedekindDomain.FiniteAdeleRing.localCongruenceLevel_eq_localPrincipalLevel`).

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.localPrincipalLevel K ι v e`: the local principal level
  `K(𝔭_vᵉ)` of `GL_n(K_v)`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.mem_localPrincipalLevel_iff`: the entry conditions, read
  through the `v`-adic valuation.
* `IsDedekindDomain.FiniteAdeleRing.localPrincipalLevel_antitone`, `localPrincipalLevel_zero`,
  `localPrincipalLevel_le_localLevel1`: comparison of the levels.
* `IsDedekindDomain.FiniteAdeleRing.isOpen_localPrincipalLevel`, `isCompact_localPrincipalLevel`,
  `isCompact_localLevel0`, `isCompact_localLevel1`: the topology of the local levels.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §4, p. 42, for the congruence conditions.
-/

public section
noncomputable section

open TauCeti IsLocalRing Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The **local principal level `K(𝔭_vᵉ)`** of `GL_n(K_v)`: the matrices of `GL_n(𝒪_v)` congruent
to `1` modulo `𝔭_vᵉ`, the image of the kernel of reduction `GL_n(𝒪_v) → GL_n(𝒪_v ⧸ 𝔭_vᵉ)`. -/
def localPrincipalLevel (v : HeightOneSpectrum R) (e : ℕ) :
    Subgroup (GL ι (v.adicCompletion K)) :=
  (GeneralLinearGroup.map (n := ι)
      (Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K) ^ e))).ker.map
    (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype)

/-- `K(𝔭_vᵉ)` is the image in `GL_n(K_v)` of the kernel of reduction modulo `𝔭_vᵉ`. -/
theorem localPrincipalLevel_def (v : HeightOneSpectrum R) (e : ℕ) :
    localPrincipalLevel K ι v e =
      (GeneralLinearGroup.map (n := ι)
          (Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K) ^ e))).ker.map
        (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype) :=
  (rfl)

variable {K ι}

/-- An integral matrix lies in `K(𝔭_vᵉ)` exactly when its reduction modulo `𝔭_vᵉ` is `1`. -/
@[simp]
theorem map_subtype_mem_localPrincipalLevel_iff {v : HeightOneSpectrum R} {e : ℕ}
    {g : GL ι (v.adicCompletionIntegers K)} :
    GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype g ∈ localPrincipalLevel K ι v e ↔
      GeneralLinearGroup.map
        (Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K) ^ e)) g = 1 :=
  (Subgroup.mem_map_iff_mem (GeneralLinearGroup.map_injective Subtype.val_injective)).trans
    MonoidHom.mem_ker

/-- **Entry conditions for `K(𝔭_vᵉ)`**: `g ∈ GL_n(𝒪_v)`, and every entry of `g - 1` has valuation
at most `exp (-e)`. -/
theorem mem_localPrincipalLevel_iff {v : HeightOneSpectrum R} {e : ℕ}
    {g : GL ι (v.adicCompletion K)} :
    g ∈ localPrincipalLevel K ι v e ↔
      g ∈ (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range ∧
        ∀ i j, Valued.v (((g : Matrix ι ι (v.adicCompletion K)) - 1) i j) ≤
          WithZero.exp (-(e : ℤ)) := by
  have key (h : GL ι (v.adicCompletionIntegers K)) :
      h ∈ (GeneralLinearGroup.map (n := ι)
          (Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K) ^ e))).ker ↔
        ∀ i j, Valued.v (((GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype h :
          Matrix ι ι (v.adicCompletion K)) - 1) i j) ≤ WithZero.exp (-(e : ℤ)) := by
    rw [GeneralLinearGroup.mem_ker_map_quotientMk_iff]
    refine forall₂_congr fun i j ↦ ?_
    rw [v.mem_maximalIdeal_pow_iff]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨⟨h, rfl⟩, (key h).1 hh⟩
  · rintro ⟨⟨h, rfl⟩, hh⟩
    exact ⟨h, (key h).2 hh, rfl⟩

/-- **Comparison with the levels cut out by a finite adele**: if the component of `k` at `v` has
valuation `exp e`, then the matrices `g ∈ GL_n(𝒪_v)` with `k_v (g - 1)` integral form
`K(𝔭_vᵉ)`. -/
theorem localCongruenceLevel_eq_localPrincipalLevel {k : 𝔸ᶠ[R, K]} {v : HeightOneSpectrum R}
    {e : ℕ} (hk : Valued.v (k v) = WithZero.exp (e : ℤ)) :
    localCongruenceLevel K ι k v = localPrincipalLevel K ι v e := by
  ext g
  rw [mem_localCongruenceLevel_iff, mem_localPrincipalLevel_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ ?_
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, hk, WithZero.exp_neg,
    ← le_inv_mul_iff₀ (WithZero.exp_pos), mul_one]

variable (K ι) in
/-- `K(𝔭_vᵉ)` shrinks as the depth `e` grows. -/
theorem localPrincipalLevel_antitone (v : HeightOneSpectrum R) :
    Antitone (localPrincipalLevel K ι v) :=
  fun _ _ he ↦ Subgroup.map_mono
    (GeneralLinearGroup.ker_map_quotientMk_mono (Ideal.pow_le_pow_right he))

variable (K ι) in
/-- At depth zero, `K(𝔭_v⁰)` is `GL_n(𝒪_v)`. -/
@[simp]
theorem localPrincipalLevel_zero (v : HeightOneSpectrum R) :
    localPrincipalLevel K ι v 0 =
      (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range := by
  rw [localPrincipalLevel, MonoidHom.range_eq_map]
  refine congrArg _ (eq_top_iff.2 fun g _ ↦ ?_)
  rw [GeneralLinearGroup.mem_ker_map_quotientMk_iff, pow_zero, Ideal.one_eq_top]
  exact fun _ _ ↦ Submodule.mem_top

variable (K ι) in
/-- `K(𝔭_vᵉ)` is contained in `GL_n(𝒪_v)`. -/
theorem localPrincipalLevel_le_range_map (v : HeightOneSpectrum R) (e : ℕ) :
    localPrincipalLevel K ι v e ≤
      (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range :=
  Subgroup.map_le_range _ _

variable (K) in
/-- `K(𝔭_vᵉ) ⊆ K₁(𝔭_vᵉ)` in `GL₂(K_v)`. -/
theorem localPrincipalLevel_le_localLevel1 (v : HeightOneSpectrum R) (e : ℕ) :
    localPrincipalLevel K (Fin 2) v e ≤ localLevel1 K v e := by
  rw [localPrincipalLevel, localLevel1_def]
  exact Subgroup.map_mono (GL2K1.ker_map_le _)

variable (K ι) in
/-- The local principal level `K(𝔭_vᵉ)` is open in `GL_n(K_v)`. -/
theorem isOpen_localPrincipalLevel (v : HeightOneSpectrum R) (e : ℕ) :
    IsOpen (localPrincipalLevel K ι v e : Set (GL ι (v.adicCompletion K))) :=
  (v.isOpen_maximalIdeal_pow_adicCompletionIntegers e).generalLinearGroup_map_ker_quotientMk

/-! ### Compactness -/

section Compact

variable (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)]

/-- An open subgroup of `GL_n(K_v)` contained in `GL_n(𝒪_v)` is compact when the residue field at
`v` is finite. -/
theorem isCompact_of_isOpen_of_le_range_map {U : Subgroup (GL ι (v.adicCompletion K))}
    (hU : IsOpen (U : Set (GL ι (v.adicCompletion K))))
    (hle : U ≤ (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range) :
    IsCompact (U : Set (GL ι (v.adicCompletion K))) :=
  have : CompactSpace (Valued.v (R := v.adicCompletion K)).valuationSubring :=
    v.compactSpace_adicCompletionIntegers
  (Valued.isCompact_range_generalLinearGroup_map_valuationSubring ι).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ hU) hle

variable (K)

variable (ι) in
/-- When the residue field at `v` is finite, `K(𝔭_vᵉ)` is compact. -/
theorem isCompact_localPrincipalLevel (e : ℕ) :
    IsCompact (localPrincipalLevel K ι v e : Set (GL ι (v.adicCompletion K))) :=
  isCompact_of_isOpen_of_le_range_map v (isOpen_localPrincipalLevel K ι v e)
    (localPrincipalLevel_le_range_map K ι v e)

/-- When the residue field at `v` is finite, `K₀(𝔭_vᵉ)` is compact. -/
theorem isCompact_localLevel0 (e : ℕ) :
    IsCompact (localLevel0 K v e : Set (GL (Fin 2) (v.adicCompletion K))) :=
  isCompact_of_isOpen_of_le_range_map v (isOpen_localLevel0 K v e)
    fun _ hg ↦ (mem_localLevel0_iff.1 hg).1

/-- When the residue field at `v` is finite, `K₁(𝔭_vᵉ)` is compact. -/
theorem isCompact_localLevel1 (e : ℕ) :
    IsCompact (localLevel1 K v e : Set (GL (Fin 2) (v.adicCompletion K))) :=
  isCompact_of_isOpen_of_le_range_map v (isOpen_localLevel1 K v e)
    fun _ hg ↦ (mem_localLevel1_iff.1 hg).1

end Compact

end IsDedekindDomain.FiniteAdeleRing
