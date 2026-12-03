/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Topology.Algebra.Module.Compact

/-!
# Continuity of linear group actions from adic stabilizer bounds

Let `R` be a commutative ring, `K` a normed field that is an `R`-algebra, and `π ∈ R` an element
whose image in `K` is topologically nilpotent (for instance `‖algebraMap R K π‖ < 1`, such as
`R = ℤ_[p]`, `K = ℚ_[p]`, `π = p`). Suppose a topological group `G` acts `R`-linearly on an
`R`-module `M` so that every `m ∈ M` is fixed modulo `π ^ k • M` on a neighbourhood of `1 ∈ G`.

Whenever an `R`-linear map `L : M →ₗ[R] E` into a topological `K`-vector space `E` has von Neumann
bounded range over `K`, every orbit map `g ↦ L (g • m)` is continuous. This holds automatically
when `M` is finitely generated over `R` and either `E` is normed with `∀ r, ‖algebraMap R K r‖ ≤ 1`,
or `R` is compact and acts continuously on `E`. Passing to `K ⊗[R] M` with the induced action
`g ↦ id_K ⊗ (g • ·)`, every `K`-linear map `K ⊗[R] M →ₗ[K] E` yields continuous orbit maps `G → E`.

## Main results

* `TauCeti.AdicAction.continuousAt_one_comp_smul_of_isVonNBounded`,
  `TauCeti.AdicAction.continuous_comp_smul_of_isVonNBounded`: continuity of `g ↦ L (g • m)` when
  `Set.range L` is von Neumann bounded over `K`.
* `TauCeti.AdicAction.isVonNBounded_range_of_finite`,
  `TauCeti.AdicAction.continuous_comp_smul_of_finite`: boundedness and continuity for a finitely
  generated `R`-module into a normed `K`-space when `∀ r : R, ‖algebraMap R K r‖ ≤ 1`.
* `TauCeti.AdicAction.continuous_linearMap_lTensor_smul_of_isVonNBounded`,
  `TauCeti.AdicAction.continuous_linearMap_lTensor_smul`,
  `TauCeti.AdicAction.continuous_linearMap_lTensor_smul_of_compact`: continuity of
  `g ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)` on `K ⊗[R] M`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicComparison/Primitive/ComparisonTheorem.lean` (`ellAdicCohom.continuous_galoisAction`).
-/

public section

open Filter Topology
open scoped TensorProduct

namespace TauCeti.AdicAction

section VonNBounded

variable {G R K M E : Type*} [CommRing R] [NormedField K] [Algebra R K]
  [AddCommGroup M] [Module R M] [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module K E] [Module R E] [IsScalarTower R K E]

/-- If `L : M →ₗ[R] E` has von Neumann bounded range over `K`, `π : R` is topologically nilpotent
in `K`, and for every `k` a neighbourhood of `1 : G` moves `m` by a multiple of `π ^ k`, then
`g ↦ L (g • m)` is continuous at `1`. -/
theorem continuousAt_one_comp_smul_of_isVonNBounded [Monoid G] [TopologicalSpace G]
    [DistribMulAction G M] (L : M →ₗ[R] E) (hL : Bornology.IsVonNBounded K (Set.range L))
    {π : R} (hπ : Tendsto (fun k : ℕ ↦ (algebraMap R K π) ^ k) atTop (𝓝 0))
    {m : M} (hmod : ∀ k : ℕ, ∀ᶠ g : G in 𝓝 1, ∃ y : M, π ^ k • y = g • m - m) :
    ContinuousAt (fun g : G ↦ L (g • m)) 1 := by
  rw [ContinuousAt, one_smul]
  refine tendsto_sub_nhds_zero_iff.mp fun U hU ↦ Filter.mem_map.mpr ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Set.MapsTo ((algebraMap R K π) ^ k • ·) (Set.range L) U :=
    (hπ.eventually ((hL hU).eventually_nhds_zero (mem_of_mem_nhds hU))).exists
  filter_upwards [hmod k] with g ⟨y, hy⟩
  have hdiff : L (g • m) - L m = (algebraMap R K π) ^ k • L y := by
    rw [← map_sub, ← hy, map_smul, ← algebraMap_smul K (π ^ k), map_pow]
  simpa only [Set.mem_preimage, hdiff] using hk ⟨y, rfl⟩

/-- If a topological group `G` acts `R`-linearly on `M`, `L : M →ₗ[R] E` has von Neumann bounded
range over `K`, `π : R` is topologically nilpotent in `K`, and `m` is fixed modulo `π ^ k • M`
near `1`, then `g ↦ L (g • m)` is continuous on all of `G`. -/
theorem continuous_comp_smul_of_isVonNBounded [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [DistribMulAction G M] [SMulCommClass G R M]
    (L : M →ₗ[R] E) (hL : Bornology.IsVonNBounded K (Set.range L))
    {π : R} (hπ : Tendsto (fun k : ℕ ↦ (algebraMap R K π) ^ k) atTop (𝓝 0))
    {m : M} (hmod : ∀ k : ℕ, ∀ᶠ g : G in 𝓝 1, ∃ y : M, π ^ k • y = g • m - m) :
    Continuous (fun g : G ↦ L (g • m)) := by
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ ?_
  let L' : M →ₗ[R] E := L.comp (DistribSMul.toLinearMap R M g₀)
  have hrange : Set.range L' = Set.range L := Set.ext fun _ ↦
    ⟨fun ⟨y, hy⟩ ↦ ⟨g₀ • y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨g₀⁻¹ • y, by simpa [L'] using hy⟩⟩
  have h1 := continuousAt_one_comp_smul_of_isVonNBounded L' (hrange ▸ hL) hπ hmod
  rw [ContinuousAt, ← map_mul_left_nhds_one g₀, tendsto_map'_iff]
  simpa [ContinuousAt, L', Function.comp_def, mul_smul] using h1

/-- If `l : K ⊗[R] M →ₗ[K] E` sends `1 ⊗ₜ M` to a von Neumann bounded subset of `E`, `π : R` is
topologically nilpotent in `K`, and every `m : M` is fixed modulo `π ^ k • M` near `1`, then
`g ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)` is continuous for every `x`. -/
theorem continuous_linearMap_lTensor_smul_of_isVonNBounded [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul K E]
    (l : K ⊗[R] M →ₗ[K] E) (hl : Bornology.IsVonNBounded K (Set.range fun m : M ↦ l (1 ⊗ₜ[R] m)))
    {π : R} (hπ : Tendsto (fun k : ℕ ↦ (algebraMap R K π) ^ k) atTop (𝓝 0))
    (hmod : ∀ (m : M) (k : ℕ), ∀ᶠ g : G in 𝓝 1, ∃ y : M, π ^ k • y = g • m - m) (x : K ⊗[R] M) :
    Continuous (fun g : G ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    have htmul : (fun g : G ↦
        l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) (a ⊗ₜ[R] m))) =
        fun g : G ↦ a • l (1 ⊗ₜ[R] (g • m)) := funext fun g ↦ by
      rw [LinearMap.lTensor_tmul, DistribSMul.toLinearMap_apply, ← map_smul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [htmul]
    exact (continuous_comp_smul_of_isVonNBounded
      (l.restrictScalars R ∘ₗ TensorProduct.mk R K M 1) hl hπ (hmod m)).const_smul a
  | add x y hx hy => exact (hx.add hy).congr fun g ↦ by simp only [Pi.add_apply, map_add]

/-- Continuity of `g ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)` when `R` is a
compact ring acting continuously on `E`, `M` is finitely generated over `R`, and `π : R` is
topologically nilpotent in `K`. -/
theorem continuous_linearMap_lTensor_smul_of_compact [TopologicalSpace R] [CompactSpace R]
    [Module.Finite R M] [ContinuousSMul K E] [ContinuousSMul R E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [DistribMulAction G M] [SMulCommClass G R M] (l : K ⊗[R] M →ₗ[K] E)
    {π : R} (hπ : Tendsto (fun k : ℕ ↦ (algebraMap R K π) ^ k) atTop (𝓝 0))
    (hmod : ∀ (m : M) (k : ℕ), ∀ᶠ g : G in 𝓝 1, ∃ y : M, π ^ k • y = g • m - m) (x : K ⊗[R] M) :
    Continuous (fun g : G ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)) := by
  have hcomp : IsCompact (Set.range (l.restrictScalars R ∘ₗ TensorProduct.mk R K M 1)) := by
    simpa [Submodule.map_top, LinearMap.coe_range] using
      ((Module.Finite.fg_top (R := R) (M := M)).map
        (l.restrictScalars R ∘ₗ TensorProduct.mk R K M 1)).isCompact
  exact continuous_linearMap_lTensor_smul_of_isVonNBounded l (hcomp.isVonNBounded K) hπ hmod x

end VonNBounded

section Normed

variable {G R K M E : Type*} [CommRing R] [NontriviallyNormedField K] [Algebra R K]
  [AddCommGroup M] [Module R M] [SeminormedAddCommGroup E] [NormedSpace K E]
  [Module R E] [IsScalarTower R K E]

/-- An `R`-linear map from a finitely generated `R`-module into a normed `K`-vector space has von
Neumann bounded range whenever `‖algebraMap R K r‖ ≤ 1` for every `r : R`. -/
theorem isVonNBounded_range_of_finite [Module.Finite R M]
    (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1) (L : M →ₗ[R] E) :
    Bornology.IsVonNBounded K (Set.range L) := by
  rw [NormedSpace.isVonNBounded_iff, isBounded_iff_forall_norm_le]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine ⟨∑ m ∈ s, ‖L m‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp (hs.symm ▸ Submodule.mem_top : x ∈ _)
  rw [← hc, map_sum]
  refine (norm_sum_le s fun m ↦ L (c m • m)).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [map_smul, ← algebraMap_smul K (c m), norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hR (c m))

/-- Continuity of `g ↦ L (g • m)` for a finitely generated `R`-module `M` and a normed `K`-space
`E`, when `‖algebraMap R K r‖ ≤ 1` for all `r : R` and `‖algebraMap R K π‖ < 1`. -/
theorem continuous_comp_smul_of_finite [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [DistribMulAction G M] [SMulCommClass G R M] [Module.Finite R M]
    (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1) {π : R} (hπ : ‖algebraMap R K π‖ < 1) (L : M →ₗ[R] E)
    {m : M} (hmod : ∀ k : ℕ, ∀ᶠ g : G in 𝓝 1, ∃ y : M, π ^ k • y = g • m - m) :
    Continuous (fun g : G ↦ L (g • m)) :=
  continuous_comp_smul_of_isVonNBounded L (isVonNBounded_range_of_finite hR L)
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hπ) hmod

/-- Continuity of `g ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)` on `K ⊗[R] M`
into a normed `K`-space `E`, when `M` is finitely generated over `R`,
`∀ r : R, ‖algebraMap R K r‖ ≤ 1`, and `‖algebraMap R K π‖ < 1`. -/
theorem continuous_linearMap_lTensor_smul [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [DistribMulAction G M] [SMulCommClass G R M] [Module.Finite R M]
    (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1) {π : R} (hπ : ‖algebraMap R K π‖ < 1)
    (l : K ⊗[R] M →ₗ[K] E)
    (hmod : ∀ (m : M) (k : ℕ), ∀ᶠ g : G in 𝓝 1, ∃ y : M, π ^ k • y = g • m - m) (x : K ⊗[R] M) :
    Continuous (fun g : G ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)) :=
  continuous_linearMap_lTensor_smul_of_isVonNBounded l
    (isVonNBounded_range_of_finite hR (l.restrictScalars R ∘ₗ TensorProduct.mk R K M 1))
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hπ) hmod x

end Normed

end TauCeti.AdicAction
