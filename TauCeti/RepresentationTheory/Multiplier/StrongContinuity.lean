/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.CompactlySupported
public import TauCeti.RepresentationTheory.Multiplier.Rep
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Function.Lp.Slice
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Strong continuity of multiplier representations

Let a topological group `G` act continuously on a weakly locally compact `R₁` space `X`, let `μ` be
a measure on `X` that is finite on compact sets and inner regular for compact sets on sets of finite
measure (for instance a regular Borel measure on a locally compact Hausdorff space), and let
`α : G → X → 𝕜` be a jointly continuous multiplier. This file proves that a representation of `G`
on `Lᵖ(X, μ)`, `1 ≤ p < ∞`, whose operators are given by `(T(g) f)(x) = α(g, x) f(g⁻¹ • x)`, is
strongly continuous: every orbit `g ↦ T(g) f` is continuous.

For a continuous compactly supported `f` the functions `T(g) f`, `g` near `g₀`, vanish outside one
compact set, and they converge uniformly to `T(g₀) f`; so their `Lᵖ` classes depend continuously on
`g`. These classes are dense in `Lᵖ` for `p < ∞`, and the continuity passes to all of `Lᵖ` as soon
as the operators are bounded in norm near every point of `G`. That holds for unitary operators, and
for every representation of a locally compact group with a dense set of continuous orbits. No
unitarity is therefore needed for a locally compact `G`. Without local compactness it can fail: the
finitely supported real sequences with the topology of pointwise convergence act on `ℓ²(ℕ)` by the
multiplier `α(g, n) = exp (g n)` (and the trivial action on `ℕ`), but some orbits are not
continuous.

## Main results

* `TauCeti.multiplierAction_congr_ae`: the multiplier action of `g` respects almost everywhere
  equality when the action of `g⁻¹` pulls null sets back to null sets.
* `TauCeti.continuous_of_ae_eq_multiplierAction`: the `Lᵖ` classes of `T(g) f`, for a continuous
  compactly supported `f`, depend continuously on `g`, for `1 ≤ p ≤ ∞`.
* `TauCeti.continuous_apply_of_ae_eq_multiplierAction_of_isBoundedUnder`: strong continuity on `Lᵖ`,
  `p < ∞`, when the operators are bounded in norm near every point of `G`.
* `TauCeti.continuous_apply_of_ae_eq_multiplierAction`: strong continuity on `Lᵖ`, `p < ∞`, for a
  locally compact `G`.
* `TauCeti.continuous_multiplierRep_apply`: strong continuity of `TauCeti.multiplierRep μ α` for a
  locally compact `G`.

## References

* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §2.2,
  Proposition 2.2.4, pp. 108–109.

For a compact space `X`, an invariant finite measure and `p = 2`, strong continuity is proved in
B. Braams, `lean-SFVK` (<https://github.com/bjbraams/lean-SFVK>),
`SFVKMathlib/MeasureTheory/Group/MultiplierRepresentation.lean`
(`exists_stronglyContinuous_multiplierRepresentation`), also by density of continuous functions.
-/

public section

open MeasureTheory Filter Topology Pointwise
open scoped ENNReal CompactlySupported

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] {μ : Measure X}

/-- If the action of `g⁻¹` pulls `μ`-null sets back to `μ`-null sets, then the multiplier action of
`g` sends functions that agree almost everywhere to functions that agree almost everywhere. -/
theorem multiplierAction_congr_ae {R : Type*} [Monoid R] (α : G → X → R) {g : G}
    (hg : Tendsto (fun x : X ↦ g⁻¹ • x) (ae μ) (ae μ)) {f k : X → R} (hfk : f =ᵐ[μ] k) :
    multiplierAction α g f =ᵐ[μ] multiplierAction α g k := by
  filter_upwards [hg.eventually hfk] with x hx
  rw [multiplierAction_apply, multiplierAction_apply, hx]

variable [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X]
  [WeaklyLocallyCompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Orbits of compactly supported continuous functions.** Let `G` act continuously on `X`, let
`α` be a jointly continuous multiplier and let `f` be continuous with compact support. If `u g` is
the `Lᵖ` class of `x ↦ α(g, x) f(g⁻¹ • x)`, `1 ≤ p ≤ ∞`, then `u` is continuous. -/
theorem continuous_of_ae_eq_multiplierAction [ContinuousInv G] [IsFiniteMeasureOnCompacts μ]
    {R : Type*} [NormedRing R] {α : G → X → R} (hα : Continuous (Function.uncurry α))
    {f : X → R} (hf : Continuous f) (hfc : HasCompactSupport f) {u : G → Lp R p μ}
    (hu : ∀ g, u g =ᵐ[μ] multiplierAction α g f) : Continuous u := by
  refine continuous_iff_continuousAt.2 fun g₀ ↦ ?_
  -- For `g` near `g₀` the translates `g • tsupport f` lie in one compact set `K`.
  obtain ⟨K, hK, hKf⟩ := exists_compact_superset (hfc.isCompact.smul g₀)
  have hsub : ∀ᶠ g in 𝓝 g₀, ∀ x ∈ tsupport f, g • x ∈ K :=
    hfc.isCompact.eventually_forall_of_forall_eventually fun x hx ↦
      (continuous_smul.tendsto (g₀, x)).eventually
        (mem_interior_iff_mem_nhds.1 (hKf (Set.smul_mem_smul_set hx)))
  refine Lp.continuousAt_of_ae_eq_of_continuousAt_uncurry hK (fun x _ ↦ ?_) ?_ (.of_forall hu)
  · have hF : Continuous fun q : G × X ↦ α q.1 q.2 * f (q.1⁻¹ • q.2) := by fun_prop
    simpa only [Function.uncurry_def, multiplierAction_apply] using hF.continuousAt
  · filter_upwards [hsub] with g hg x hx
    have hfx : f (g⁻¹ • x) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      hx (by simpa using hg _ h)
    rw [multiplierAction_apply, hfx, mul_zero]

variable [R1Space X] [BorelSpace X] [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
  {𝕜 : Type*} [RCLike 𝕜] {α : G → X → 𝕜}

/-- **Strong continuity under a local bound.** Let `α` be a jointly continuous multiplier for a
continuous action of `G` on `X`, and let `U` be a representation on `Lᵖ(μ)`, `p < ∞`, that is given
by the multiplier formula `(T(g) f)(x) = α(g, x) f(g⁻¹ • x)` on continuous compactly supported
functions. If the operators `U g` are bounded in norm near every point of `G`, for instance because
they are isometries, then every orbit `g ↦ U g f` is continuous. -/
theorem continuous_apply_of_ae_eq_multiplierAction_of_isBoundedUnder [ContinuousInv G]
    (hp : p ≠ ∞) (hα : Continuous (Function.uncurry α)) {U : ContRepresentation 𝕜 G (Lp 𝕜 p μ)}
    (hU : ∀ g (f : C_c(X, 𝕜)), U g (f.toLp p μ 𝕜) =ᵐ[μ] multiplierAction α g f)
    (hbound : ∀ g₀, (𝓝 g₀).IsBoundedUnder (· ≤ ·) fun g ↦ ‖U g‖) (f : Lp 𝕜 p μ) :
    Continuous fun g ↦ U g f := by
  refine continuous_iff_continuousAt.2 fun g₀ ↦ ?_
  obtain ⟨C, hC⟩ := hbound g₀
  refine ContinuousLinearMap.tendsto_apply_of_dense
    (D := Set.range (CompactlySupportedContinuousMap.toLp (E := 𝕜) p μ 𝕜))
    (CompactlySupportedContinuousMap.denseRange_toLp hp μ 𝕜) (f := fun g ↦ U g) (g := U g₀)
    (eventually_map.1 hC) ?_ f
  rintro _ ⟨k, rfl⟩
  exact (continuous_of_ae_eq_multiplierAction hα k.continuous k.hasCompactSupport
    fun g ↦ hU g k).tendsto g₀

variable [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G]

/-- **Strong continuity for a locally compact group.** Let `α` be a jointly continuous multiplier
for a continuous action of a locally compact group `G` on `X`. A representation on `Lᵖ(μ)`,
`p < ∞`, that is given by the multiplier formula `(T(g) f)(x) = α(g, x) f(g⁻¹ • x)` on continuous
compactly supported functions has continuous orbits `g ↦ U g f`. -/
theorem continuous_apply_of_ae_eq_multiplierAction (hp : p ≠ ∞)
    (hα : Continuous (Function.uncurry α)) {U : ContRepresentation 𝕜 G (Lp 𝕜 p μ)}
    (hU : ∀ g (f : C_c(X, 𝕜)), U g (f.toLp p μ 𝕜) =ᵐ[μ] multiplierAction α g f)
    (f : Lp 𝕜 p μ) : Continuous fun g ↦ U g f := by
  refine ContRepresentation.continuous_apply_of_dense
    (CompactlySupportedContinuousMap.denseRange_toLp hp μ 𝕜) ?_ f
  rintro _ ⟨k, rfl⟩
  exact continuous_of_ae_eq_multiplierAction hα k.continuous k.hasCompactSupport fun g ↦ hU g k

/-- **Strong continuity of the multiplier representation.** Let `α` be a jointly continuous
multiplier for a continuous action of a locally compact group `G` on `X`, and let the translations
`g • ·` pull `μ`-null sets back to `μ`-null sets (for instance, let `μ` be quasi-invariant). Then
every orbit `g ↦ T(g) f` of `T = multiplierRep μ α` is continuous. When no representation on
`L²(μ)` realizes the multiplier formula, `T` is the trivial representation and the orbits are
constant. -/
theorem continuous_multiplierRep_apply
    (hμ : ∀ g : G, Tendsto (fun x : X ↦ g • x) (ae μ) (ae μ))
    (hα : Continuous (Function.uncurry α)) (f : Lp 𝕜 2 μ) :
    Continuous fun g ↦ multiplierRep μ α g f := by
  by_cases h : ∃ U : ContRepresentation 𝕜 G (Lp 𝕜 2 μ),
      ∀ g f, (U g f : X → 𝕜) =ᵐ[μ] multiplierAction α g f
  · obtain ⟨U, hU⟩ := h
    rw [multiplierRep_eq hU]
    exact continuous_apply_of_ae_eq_multiplierAction ENNReal.ofNat_ne_top hα (fun g k ↦
      (hU g _).trans (multiplierAction_congr_ae α (hμ g⁻¹) (k.coeFn_toLp 𝕜))) f
  · rw [multiplierRep_of_not_exists h]
    exact continuous_const

end TauCeti
