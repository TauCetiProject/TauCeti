/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Algebra.Valued.ValuativeRel
public import TauCeti.Topology.Algebra.ValuativeRel.Integer
import TauCeti.RingTheory.Valuation.ValuationRing.AdicComplete
import TauCeti.Topology.Algebra.IsUniformGroup.Basic
import TauCeti.Topology.Algebra.IsUniformGroup.Subring
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic

/-!
# Adic descriptions of the valuation topology

Let `K` be a field whose topology is induced by its valuative relation, and let `ϖ ∈ 𝒪[K]` be a
nonzero topologically nilpotent element, a *pseudo-uniformizer*. The valuation may have any rank.
This file proves that the subspace topology of `𝒪[K]` is its `ϖ`-adic topology, and reads the
consequence back in `K`: the ideals `ϖ ^ n 𝒪[K]` form a neighbourhood basis of `0` in `K`. When
`K` is complete, `𝒪[K]` is therefore `ϖ`-adically complete. The motivating case of higher rank is
the residue field `k(x)` of a point `x` of an adic space with a topologically nilpotent unit `ϖ`
near `x`, whose valuation topology is thus the `ϖ`-adic one.

When `𝒪[K]` is a discrete valuation ring, a uniformizer is such a `ϖ` and generates `𝓂[K]`; a
nonarchimedean local field is the motivating example. Then the subspace topology of `𝒪[K]` is its
`𝓂[K]`-adic topology, and the powers `𝓂[K] ^ n` form a neighbourhood basis of `0` in `K`
consisting of open additive subgroups, which are moreover compact when `𝒪[K]` is.

So near `0` the topology of `K` is described by the ideals of `𝒪[K]` alone, with no reference to
the value group. For a local field this is the additive counterpart of the statement that the
unit filtration `U(K,n)` is a neighbourhood basis of `1` in `Kˣ`
(`TauCeti.hasBasis_nhds_one_unitFiltration`).

## Main results

* `IsTopologicallyNilpotent.isAdic_span_singleton`: for a nonzero topologically nilpotent `ϖ`,
  the topology of `𝒪[K]` is the `ϖ`-adic topology.
* `IsTopologicallyNilpotent.hasBasis_nhds_zero_span_singleton_pow`: the images in `K` of the
  ideals `(ϖ) ^ n` form a neighbourhood basis of `0` in `K`.
* `IsTopologicallyNilpotent.isAdicComplete_span_singleton`: when `K` is complete, `𝒪[K]` is
  `ϖ`-adically complete.
* `Irreducible.exists_valuation_pow_lt` and `Irreducible.isTopologicallyNilpotent_coe`: the
  valuations of the powers of a uniformizer eventually drop below any nonzero value, so a
  uniformizer is topologically nilpotent.
* `TauCeti.isAdic_maximalIdeal`: if `𝒪[K]` is a discrete valuation ring, the topology of `𝒪[K]`
  is the `𝓂[K]`-adic topology.
* `TauCeti.isAdicComplete_maximalIdeal` and `TauCeti.completeSpace_iff_isAdicComplete_maximalIdeal`:
  if `𝒪[K]` is a discrete valuation ring, `K` is complete if and only if `𝒪[K]` is `𝓂[K]`-adically
  complete.
* `TauCeti.completeSpace_of_isAdicComplete_maximalIdeal`: `K` is complete once `𝒪[K]` is
  `𝓂[K]`-adically complete, with no discrete-valuation-ring hypothesis (including the trivial
  valuation).
* `TauCeti.hasBasis_nhds_zero_maximalIdeal_pow`: the images in `K` of the powers `𝓂[K] ^ n` form
  a neighbourhood basis of `0` in `K`.
* `TauCeti.isOpen_image_maximalIdeal_pow` and `TauCeti.isCompact_image_maximalIdeal_pow`: each of
  these images is open in `K`, and compact when `𝒪[K]` is.

For a nonarchimedean local field the remaining point-set facts are Mathlib's: `𝒪[K]` is open
(`Valuation.isOpen_integer`) and compact (`CompactSpace 𝒪[K]`), it is `𝓂[K]`-adically complete
(`IsAdicComplete 𝓂[K] 𝒪[K]`), and `Kˣ` is locally compact.

The proof outline for `IsTopologicallyNilpotent.isAdic_span_singleton` follows
`IsDedekindDomain.HeightOneSpectrum.isAdic_maximalIdeal_adicCompletionIntegers`, adapted from
the `Valued` setting of an adic completion to the `ValuativeRel` setting of `K`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter II, §1.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §§4–5.
-/

public section

open Filter Topology ValuativeRel IsLocalRing

namespace TauCeti

/-! ### Pseudo-uniformizers -/

section PseudoUniformizer

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsValuativeTopology K]
  {ϖ : 𝒪[K]}

/-- **The topology of `𝒪[K]` is the `ϖ`-adic topology** for a nonzero topologically nilpotent
`ϖ`: the powers `(ϖ) ^ n` are open, and every neighbourhood of `0` in `𝒪[K]` contains one of
them. The valuation may have any rank. -/
theorem _root_.IsTopologicallyNilpotent.isAdic_span_singleton
    (hϖ : IsTopologicallyNilpotent (ϖ : K)) (hϖ0 : ϖ ≠ 0) :
    IsAdic (Ideal.span {ϖ}) := by
  -- `x ∈ (ϖ) ^ n` exactly when `v(x) ≤ v(ϖ) ^ n`, as `𝒪[K]` is a valuation ring.
  have hmem (n : ℕ) (x : 𝒪[K]) :
      x ∈ Ideal.span {ϖ} ^ n ↔ valuation K (x : K) ≤ valuation K (ϖ : K) ^ n := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      (Valuation.integer.integers (valuation K)).dvd_iff_le]
    simp [Algebra.algebraMap_ofSubsemiring_apply]
  have hϖv : valuation K (ϖ : K) ≠ 0 := by simpa using hϖ0
  have hbasis := IsValuativeTopology.hasBasis_nhds_zero K
  refine isAdic_iff.mpr ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
  · -- `(ϖ) ^ n` contains the preimage of the open ball of radius `v(ϖ) ^ n`.
    refine (Ideal.span {ϖ} ^ n).toAddSubgroup.isOpen_of_mem_nhds (g := 0) ?_
    have hball : {x : K | valuation K x < valuation K (ϖ : K) ^ n} ∈ 𝓝 (0 : K) :=
      hbasis.mem_of_mem (i := Units.mk0 _ hϖv ^ n) trivial
    exact mem_of_superset (continuous_subtypeVal.continuousAt.preimage_mem_nhds hball)
      fun x hx ↦ (hmem n x).mpr (le_of_lt hx)
  · -- `s` contains the trace of a ball of some radius `γ`, which contains some `ϖ ^ n`.
    obtain ⟨t, ht, hts⟩ := (mem_nhds_subtype _ _ _).mp hs
    obtain ⟨γ, -, hγ⟩ := hbasis.mem_iff.mp ht
    obtain ⟨n, hn⟩ := hϖ.exists_pow_mem_of_mem_nhds (hbasis.mem_of_mem (i := γ) trivial)
    refine ⟨n, fun x hx ↦ hts <| hγ <| ((hmem n x).mp hx).trans_lt ?_⟩
    simpa using hn

/-- **The powers of a nonzero topologically nilpotent `ϖ` form a neighbourhood basis of `0` in
`K`**: a subset of `K` is a neighbourhood of `0` exactly when it contains `ϖ ^ n 𝒪[K]` for some
`n`. -/
theorem _root_.IsTopologicallyNilpotent.hasBasis_nhds_zero_span_singleton_pow
    (hϖ : IsTopologicallyNilpotent (ϖ : K)) (hϖ0 : ϖ ≠ 0) :
    (𝓝 (0 : K)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ ((↑) : 𝒪[K] → K) '' ((Ideal.span {ϖ} ^ n : Ideal 𝒪[K]) : Set 𝒪[K]) := by
  have h := ((hϖ.isAdic_span_singleton hϖ0).hasBasis_nhds_zero).map ((↑) : 𝒪[K] → K)
  rwa [map_nhds_subtypeVal, ZeroMemClass.coe_zero,
    nhdsWithin_eq_nhds.mpr (((valuation K).isOpen_integer).mem_nhds (zero_mem _))] at h

/-- In a complete valued field `K`, the valuation ring `𝒪[K]` is `ϖ`-adically complete for every
topologically nilpotent `ϖ`. -/
theorem _root_.IsTopologicallyNilpotent.isAdicComplete_span_singleton {K : Type*} [Field K]
    [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K] [IsValuativeTopology K]
    [CompleteSpace K] {ϖ : 𝒪[K]}
    (hϖ : IsTopologicallyNilpotent (ϖ : K)) :
    IsAdicComplete (Ideal.span {ϖ}) 𝒪[K] := by
  rcases eq_or_ne ϖ 0 with rfl | hϖ0
  · -- every ring is complete for the zero ideal
    rw [Ideal.span_singleton_eq_bot.mpr rfl]
    infer_instance
  · exact (hϖ.isAdic_span_singleton hϖ0).isAdicComplete_iff.2
      ⟨completeSpace_integer K, inferInstance⟩

end PseudoUniformizer

/-! ### Discrete valuation rings -/

variable {K : Type*} [Field K] [ValuativeRel K] [IsDiscreteValuationRing 𝒪[K]]

/-- The valuations of the powers of a uniformizer `π` of `K` eventually drop below any nonzero
value of the valuation. -/
theorem _root_.Irreducible.exists_valuation_pow_lt {π : 𝒪[K]} (hπ : Irreducible π)
    (γ : (ValueGroupWithZero K)ˣ) : ∃ n : ℕ, valuation K (π : K) ^ n < γ := by
  have hπ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
  obtain ⟨c, hc⟩ := ValuativeRel.valuation_surjective (γ : ValueGroupWithZero K)
  rw [← hc]
  by_cases hcO : valuation K c ≤ 1
  · -- An integral `c ≠ 0` is `u π ^ m` for a unit `u` of `𝒪[K]`, so `v(π ^ (m + 1)) < v(c)`.
    have hc0 : (⟨c, hcO⟩ : 𝒪[K]) ≠ 0 := by
      rintro h
      have : c = 0 := congrArg Subtype.val h
      exact γ.ne_zero (by simpa [this] using hc.symm)
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc0 hπ
    have hu1 : valuation K ((u : 𝒪[K]) : K) = 1 :=
      (Valuation.integer.integers (valuation K)).valuation_unit u
    have hcu : valuation K c = valuation K (π : K) ^ m := by
      have := congrArg (fun x : 𝒪[K] ↦ valuation K (x : K)) hu
      simpa [hu1] using this
    refine ⟨m + 1, ?_⟩
    rw [hcu, pow_succ]
    exact mul_lt_of_lt_one_right
      (pow_pos (pos_iff_ne_zero.mpr (by simpa using hπ.ne_zero)) m) hπ1
  · -- A non-integral `c` has `v(π) < 1 < v(c)`.
    exact ⟨1, (pow_one (valuation K (π : K))).symm ▸ hπ1.trans (not_le.mp hcO)⟩

variable [TopologicalSpace K] [IsValuativeTopology K]

/-- A uniformizer `π` of `K` is topologically nilpotent. -/
theorem _root_.Irreducible.isTopologicallyNilpotent_coe {π : 𝒪[K]} (hπ : Irreducible π) :
    IsTopologicallyNilpotent (π : K) := by
  refine (IsValuativeTopology.hasBasis_nhds_zero K).tendsto_right_iff.mpr fun γ _ ↦ ?_
  obtain ⟨n, hn⟩ := hπ.exists_valuation_pow_lt γ
  refine eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩
  rw [Set.mem_ofPred_eq, map_pow]
  exact (pow_le_pow_right_of_le_one (Valuation.integer.v_irreducible_lt_one hπ).le hm).trans_lt hn

variable (K)

/-- **The topology of `𝒪[K]` is the `𝓂[K]`-adic topology**: the powers `𝓂[K] ^ n` are open, and
every neighbourhood of `0` in `𝒪[K]` contains one of them. -/
theorem isAdic_maximalIdeal : IsAdic 𝓂[K] := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [hπ.maximalIdeal_eq]
  exact hπ.isTopologicallyNilpotent_coe.isAdic_span_singleton hπ.ne_zero

/-- **The powers of the maximal ideal form a neighbourhood basis of `0` in `K`**: a subset of `K`
is a neighbourhood of `0` exactly when it contains `𝓂[K] ^ n` for some `n`. -/
theorem hasBasis_nhds_zero_maximalIdeal_pow :
    (𝓝 (0 : K)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ ((↑) : 𝒪[K] → K) '' ((𝓂[K] ^ n : Ideal 𝒪[K]) : Set 𝒪[K]) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [hπ.maximalIdeal_eq]
  exact hπ.isTopologicallyNilpotent_coe.hasBasis_nhds_zero_span_singleton_pow hπ.ne_zero

/-- Each power `𝓂[K] ^ n` of the maximal ideal is open in `K`. -/
theorem isOpen_image_maximalIdeal_pow (n : ℕ) :
    IsOpen (((↑) : 𝒪[K] → K) '' ((𝓂[K] ^ n : Ideal 𝒪[K]) : Set 𝒪[K])) :=
  ((valuation K).isOpen_integer).isOpenMap_subtypeVal _ ((isAdic_maximalIdeal K).isOpen_pow n)

/-- If `𝒪[K]` is compact, as for a nonarchimedean local field, then each power `𝓂[K] ^ n` of the
maximal ideal is compact in `K`. -/
theorem isCompact_image_maximalIdeal_pow [CompactSpace 𝒪[K]] (n : ℕ) :
    IsCompact (((↑) : 𝒪[K] → K) '' ((𝓂[K] ^ n : Ideal 𝒪[K]) : Set 𝒪[K])) :=
  ((isAdic_maximalIdeal K).isClosed_pow n).isCompact.image continuous_subtypeVal

/-- In a complete discretely valued field `K`, the valuation ring `𝒪[K]` is `𝓂[K]`-adically
complete. Together with `IsAdicComplete.henselianLocalRing`, this makes `𝒪[K]` a Henselian local
ring without any local-compactness hypothesis on `K`. -/
theorem isAdicComplete_maximalIdeal (K : Type*) [Field K] [ValuativeRel K] [UniformSpace K]
    [IsUniformAddGroup K] [IsValuativeTopology K] [CompleteSpace K]
    [IsDiscreteValuationRing 𝒪[K]] :
    IsAdicComplete 𝓂[K] 𝒪[K] :=
  (isAdicComplete_iff 𝓂[K] 𝒪[K]).2 ⟨inferInstance, (isAdic_maximalIdeal K).isPrecomplete_iff.2
    (completeSpace_integer K)⟩

/-- **A valued field is complete once its valuation ring is `𝓂[K]`-adically complete.** No
discrete-valuation-ring hypothesis is required, and the trivial valuation (`𝓂[K] = ⊥`) is
included. -/
theorem completeSpace_of_isAdicComplete_maximalIdeal (K : Type*) [Field K] [ValuativeRel K]
    [UniformSpace K] [IsUniformAddGroup K] [IsValuativeTopology K]
    [IsAdicComplete 𝓂[K] 𝒪[K]] :
    CompleteSpace K := by
  by_cases hm : 𝓂[K] = ⊥
  · -- When `𝓂[K] = ⊥`, the valuation is trivial, so `K` is discrete.
    have hnhds : ({0} : Set K) ∈ 𝓝 (0 : K) := by
      rw [IsValuativeTopology.mem_nhds_iff]
      refine ⟨1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      simp only [zero_add, Set.mem_singleton_iff]
      have hz_lt : valuation K z < 1 := by simpa using hz
      have hz' : (⟨z, hz_lt.le⟩ : 𝒪[K]) ∈ 𝓂[K] :=
        (IsLocalRing.mem_maximalIdeal _).2
          (Valuation.Integer.not_isUnit_iff_valuation_lt_one.2 hz_lt)
      rw [hm, Submodule.mem_bot] at hz'
      exact congrArg Subtype.val hz'
    exact IsLeftUniformAddGroup.completeSpace_of_isComplete_mem_nhds_zero
      isCompact_singleton.isComplete hnhds
  · -- When `𝓂[K] ≠ ⊥`, adic separatedness makes `𝒪[K]` a discrete valuation ring whose subspace
    -- topology is the `𝓂[K]`-adic topology, so completeness passes from `𝒪[K]` to `K`.
    have : IsDiscreteValuationRing 𝒪[K] :=
      TauCeti.ValuationRing.isDiscreteValuationRing_of_isHausdorff_maximalIdeal hm
    have : CompleteSpace 𝒪[K] := ((isAdic_maximalIdeal K).isAdicComplete_iff.1 ‹_›).1
    exact completeSpace_of_completeSpace_integer K

/-- A discretely valued field is complete for its valuation uniformity if and only if its valuation
ring is `𝓂[K]`-adically complete. -/
theorem completeSpace_iff_isAdicComplete_maximalIdeal (K : Type*) [Field K] [ValuativeRel K]
    [UniformSpace K] [IsUniformAddGroup K] [IsValuativeTopology K]
    [IsDiscreteValuationRing 𝒪[K]] :
    CompleteSpace K ↔ IsAdicComplete 𝓂[K] 𝒪[K] :=
  ⟨fun _ ↦ isAdicComplete_maximalIdeal K, fun _ ↦ completeSpace_of_isAdicComplete_maximalIdeal K⟩

end TauCeti
