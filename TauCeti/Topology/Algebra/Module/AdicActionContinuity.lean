/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import TauCeti.Analysis.LocallyConvex.Bounded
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
`g ↦ id_K ⊗ (g • ·)`, every `K`-linear map `l : K ⊗[R] M →ₗ[K] E` such that `m ↦ l (1 ⊗ₜ m)` has
von Neumann bounded range (in particular under either finiteness condition above) yields continuous
orbit maps `G → E`.

## Main results

* `LinearMap.continuousAt_one_comp_smul_of_isVonNBounded`,
  `LinearMap.continuous_comp_smul_of_isVonNBounded`: continuity of `g ↦ L (g • m)` when
  `Set.range L` is von Neumann bounded over `K`.
* `LinearMap.continuous_comp_smul_of_finite`: continuity for a finitely generated
  `R`-module into a normed `K`-space when `∀ r : R, ‖algebraMap R K r‖ ≤ 1`.
* `LinearMap.continuous_linearMap_lTensor_smul_of_isVonNBounded`,
  `LinearMap.continuous_linearMap_lTensor_smul_of_finite`,
  `LinearMap.continuous_linearMap_lTensor_smul_of_compact`: continuity of
  `g ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)` on `K ⊗[R] M`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicComparison/Primitive/ComparisonTheorem.lean` (`ellAdicCohom.continuous_galoisAction`).
-/

public section

open Filter Topology
open scoped TensorProduct

namespace LinearMap

section VonNBounded

variable {G R K M E : Type*} [CommSemiring R] [NormedField K] [Algebra R K]
  [AddCommGroup M] [Module R M] [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module K E] [Module R E] [IsScalarTower R K E]

/-- If `L : M →ₗ[R] E` has von Neumann bounded range over `K`, `π : R` is topologically nilpotent
in `K`, and for every `k` a neighbourhood of `1 : G` moves `m` by a multiple of `π ^ k`, then
`g ↦ L (g • m)` is continuous at `1`. -/
theorem continuousAt_one_comp_smul_of_isVonNBounded [Monoid G] [TopologicalSpace G]
    [MulAction G M] (L : M →ₗ[R] E) (hL : Bornology.IsVonNBounded K (Set.range L))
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

/-- If a group `G` with separately continuous multiplication acts `R`-linearly on `M`,
`L : M →ₗ[R] E` has von Neumann bounded range over `K`, `π : R` is topologically nilpotent in `K`,
and `m` is fixed modulo `π ^ k • M` near `1`, then `g ↦ L (g • m)` is continuous on all of `G`. -/
theorem continuous_comp_smul_of_isVonNBounded [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [DistribMulAction G M] [SMulCommClass G R M]
    (L : M →ₗ[R] E) (hL : Bornology.IsVonNBounded K (Set.range L))
    {π : R} (hπ : Tendsto (fun k : ℕ ↦ (algebraMap R K π) ^ k) atTop (𝓝 0))
    {m : M} (hmod : ∀ k : ℕ, ∀ᶠ g : G in 𝓝 1, ∃ y : M, π ^ k • y = g • m - m) :
    Continuous (fun g : G ↦ L (g • m)) := by
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ ?_
  let L' : M →ₗ[R] E := L.comp (DistribSMul.toLinearMap R M g₀)
  have hrange : Set.range L' = Set.range L := by
    have hfun : (L' : M → E) = L ∘ (g₀ • ·) := funext fun y ↦ by simp [L']
    rw [hfun]
    exact (MulAction.surjective g₀).range_comp L
  have h1 := continuousAt_one_comp_smul_of_isVonNBounded L' (hrange ▸ hL) hπ hmod
  have horbit : (fun g : G ↦ L' (g • m)) = (fun g : G ↦ L (g • m)) ∘ (g₀ * ·) :=
    funext fun g ↦ by
      simp only [L', Function.comp_apply, LinearMap.comp_apply, DistribSMul.toLinearMap_apply,
        mul_smul]
  have h1' : ContinuousAt ((fun g : G ↦ L (g • m)) ∘ (g₀ * ·)) (g₀⁻¹ * g₀) := by
    rw [inv_mul_cancel, ← horbit]
    exact h1
  have hcomp : ContinuousAt (((fun g : G ↦ L (g • m)) ∘ (g₀ * ·)) ∘ (g₀⁻¹ * ·)) g₀ :=
    h1'.comp (Homeomorph.mulLeft g₀⁻¹).continuous.continuousAt
  have hid : ((fun g : G ↦ L (g • m)) ∘ (g₀ * ·)) ∘ (g₀⁻¹ * ·) = fun g : G ↦ L (g • m) :=
    funext fun g ↦ by simp only [Function.comp_apply, mul_inv_cancel_left]
  exact hid ▸ hcomp

/-- If `l : K ⊗[R] M →ₗ[K] E` sends `1 ⊗ₜ M` to a von Neumann bounded subset of `E`, `π : R` is
topologically nilpotent in `K`, and every `m : M` is fixed modulo `π ^ k • M` near `1`, then
`g ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)` is continuous for every `x`. -/
theorem continuous_linearMap_lTensor_smul_of_isVonNBounded [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [DistribMulAction G M] [SMulCommClass G R M]
    (l : K ⊗[R] M →ₗ[K] E)
    (hl : Bornology.IsVonNBounded K (Set.range fun m : M ↦ l (1 ⊗ₜ[R] m)))
    {π : R} (hπ : Tendsto (fun k : ℕ ↦ (algebraMap R K π) ^ k) atTop (𝓝 0))
    (hmod : ∀ (m : M) (k : ℕ), ∀ᶠ g : G in 𝓝 1, ∃ y : M, π ^ k • y = g • m - m) (x : K ⊗[R] M) :
    Continuous (fun g : G ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    have htmul : (fun g : G ↦
        l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) (a ⊗ₜ[R] m))) =
        fun g : G ↦ (l.restrictScalars R ∘ₗ TensorProduct.mk R K M a) (g • m) :=
      funext fun g ↦ by
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          TensorProduct.mk_apply, LinearMap.lTensor_tmul, DistribSMul.toLinearMap_apply]
    have hbdd : Bornology.IsVonNBounded K
        (Set.range (l.restrictScalars R ∘ₗ TensorProduct.mk R K M a)) := by
      intro V hV
      rcases eq_or_ne a 0 with rfl | ha
      · exact Filter.Eventually.of_forall fun c _ ⟨m, hm⟩ ↦
          ⟨0, mem_of_mem_nhds hV, by simp [← hm]⟩
      · obtain ⟨r, _, hr⟩ := (hl hV).exists_pos
        rw [absorbs_iff_norm]
        refine ⟨‖a‖ * r, fun c hc _ ⟨m, hm⟩ ↦ ?_⟩
        have hc' : r ≤ ‖a⁻¹ * c‖ := by
          rw [norm_mul, norm_inv]
          exact (le_inv_mul_iff₀ (norm_pos_iff.mpr ha)).mpr hc
        obtain ⟨v, hv, hvm⟩ := hr (a⁻¹ * c) hc' ⟨m, rfl⟩
        refine ⟨v, hv, ?_⟩
        dsimp only at hvm ⊢
        rw [← hm, LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply,
          ← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, ← hvm,
          smul_smul, mul_inv_cancel_left₀ ha]
    rw [htmul]
    exact continuous_comp_smul_of_isVonNBounded
      (l.restrictScalars R ∘ₗ TensorProduct.mk R K M a) hbdd hπ (hmod m)
  | add x y hx hy => exact (hx.add hy).congr fun g ↦ by simp only [Pi.add_apply, map_add]

/-- Continuity of `g ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)` when `R` is a
compact ring acting continuously on `E`, `M` is finitely generated over `R`, `π : R` is
topologically nilpotent in `K`, and every `m : M` is fixed modulo `π ^ k • M` on a neighbourhood
of `1`. -/
theorem continuous_linearMap_lTensor_smul_of_compact [TopologicalSpace R] [CompactSpace R]
    [Module.Finite R M] [ContinuousSMul K E] [ContinuousSMul R E]
    [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
    [DistribMulAction G M] [SMulCommClass G R M] (l : K ⊗[R] M →ₗ[K] E)
    {π : R} (hπ : Tendsto (fun k : ℕ ↦ (algebraMap R K π) ^ k) atTop (𝓝 0))
    (hmod : ∀ (m : M) (k : ℕ), ∀ᶠ g : G in 𝓝 1, ∃ y : M, π ^ k • y = g • m - m) (x : K ⊗[R] M) :
    Continuous (fun g : G ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)) := by
  have hcomp : IsCompact (Set.range (l.restrictScalars R ∘ₗ TensorProduct.mk R K M 1)) := by
    simpa [Submodule.map_top, LinearMap.coe_range] using
      ((Module.Finite.fg_top (R := R) (M := M)).map
        (l.restrictScalars R ∘ₗ TensorProduct.mk R K M 1)).isCompact
  exact continuous_linearMap_lTensor_smul_of_isVonNBounded l
    (by simpa only [LinearMap.coe_comp, Function.comp_def, LinearMap.coe_restrictScalars,
      TensorProduct.mk_apply] using hcomp.isVonNBounded K) hπ hmod x

end VonNBounded

section Normed

variable {G R K M E : Type*} [CommSemiring R] [NormedField K] [Algebra R K]
  [AddCommGroup M] [Module R M] [SeminormedAddCommGroup E] [NormedSpace K E]
  [Module R E] [IsScalarTower R K E]

/-- Continuity of `g ↦ L (g • m)` for a finitely generated `R`-module `M` and a normed `K`-space
`E`, when `‖algebraMap R K r‖ ≤ 1` for all `r : R`, `‖algebraMap R K π‖ < 1`, and `m` is fixed
modulo `π ^ k • M` near `1` for every `k`. -/
theorem continuous_comp_smul_of_finite [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
    [DistribMulAction G M] [SMulCommClass G R M] [Module.Finite R M]
    (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1) {π : R} (hπ : ‖algebraMap R K π‖ < 1) (L : M →ₗ[R] E)
    {m : M} (hmod : ∀ k : ℕ, ∀ᶠ g : G in 𝓝 1, ∃ y : M, π ^ k • y = g • m - m) :
    Continuous (fun g : G ↦ L (g • m)) :=
  continuous_comp_smul_of_isVonNBounded L (L.isVonNBounded_range_of_finite hR)
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hπ) hmod

/-- Continuity of `g ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)` on `K ⊗[R] M`
into a normed `K`-space `E`, when `M` is finitely generated over `R`,
`∀ r : R, ‖algebraMap R K r‖ ≤ 1`, `‖algebraMap R K π‖ < 1`, and every `m : M` is fixed modulo
`π ^ k • M` near `1`. -/
theorem continuous_linearMap_lTensor_smul_of_finite [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [DistribMulAction G M] [SMulCommClass G R M] [Module.Finite R M]
    (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1) {π : R} (hπ : ‖algebraMap R K π‖ < 1)
    (l : K ⊗[R] M →ₗ[K] E)
    (hmod : ∀ (m : M) (k : ℕ), ∀ᶠ g : G in 𝓝 1, ∃ y : M, π ^ k • y = g • m - m) (x : K ⊗[R] M) :
    Continuous (fun g : G ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)) :=
  continuous_linearMap_lTensor_smul_of_isVonNBounded l
    (by simpa only [LinearMap.coe_comp, Function.comp_def, LinearMap.coe_restrictScalars,
      TensorProduct.mk_apply] using
      (l.restrictScalars R ∘ₗ TensorProduct.mk R K M 1).isVonNBounded_range_of_finite hR)
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hπ) hmod x

end Normed

end LinearMap
