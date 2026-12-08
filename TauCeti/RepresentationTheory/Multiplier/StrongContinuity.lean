/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Multiplier.Rep
import TauCeti.Analysis.InnerProductSpace.Continuous
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Strong continuity of unitary multiplier representations

A jointly continuous multiplier for a continuous action gives continuous orbits in the unitary
`L²` realization. For a compactly supported test vector, one can test convergence of an orbit
against its value at the limit group element. This coefficient is an integral over the fixed
compact support of that value. The unitary norm bound then extends continuity to all of `L²`.

For the multiplier and quasi-regular models, see Wawrzyńczyk, *Group Representations and Special
Functions*, §2.2, and Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*,
vol. 1, §2.1.6.
-/

public section

open Filter Function MeasureTheory TauCeti
open scoped ENNReal InnerProductSpace Pointwise Topology

variable {G X 𝕜 : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  [RCLike 𝕜] {μ : Measure X} {α : G → X → 𝕜}

/-- A unitary representation on `L²` that realizes a jointly continuous multiplier along an
action preserving null sets is strongly continuous. Compactly supported continuous functions
are dense under the stated local compactness and measure regularity assumptions on `X`. -/
theorem ContRepresentation.IsUnitary.continuous_apply_of_ae_eq_multiplierAction
    [R1Space X] [WeaklyLocallyCompactSpace X] [IsFiniteMeasureOnCompacts μ]
    [μ.InnerRegularCompactLTTop] {U : ContRepresentation 𝕜 G (Lp 𝕜 2 μ)}
    (hU : U.IsUnitary) (hα : Continuous (uncurry α))
    (hq : ∀ g : G, Tendsto (fun x : X ↦ g • x) (ae μ) (ae μ))
    (hform : ∀ g f, (U g f : X → 𝕜) =ᵐ[μ] multiplierAction α g f) (v : Lp 𝕜 2 μ) :
    Continuous fun g ↦ U g v := by
  obtain ⟨C, hC⟩ := hU.exists_norm_le
  refine ContinuousLinearMap.continuous_apply_of_dense
    (Lp.dense_setOf_continuous_hasCompactSupport (μ := μ) (E := 𝕜) (p := 2) (by simp)) hC ?_ v
  rintro w ⟨f, hfc, hfs, hfw⟩
  have hrep (g : G) : (U g w : X → 𝕜) =ᵐ[μ] multiplierAction α g f := by
    filter_upwards [hform g w, (hq g⁻¹).eventually hfw] with x hx hfx
    simp only [hx, multiplierAction_apply, hfx]
  refine continuous_iff_continuousAt.mpr fun g₀ ↦
    tendsto_of_tendsto_inner_of_norm_eq (𝕜 := 𝕜)
      (Eventually.of_forall fun g ↦ by simp only [hU.norm_map]) ?_
  have hF : Continuous (uncurry (fun g x ↦ multiplierAction α g f x)) := by
    simp only [uncurry_def, multiplierAction_apply]
    exact hα.mul (hfc.comp' (continuous_fst.inv.smul continuous_snd))
  have hcoeff (g : G) : ⟪U g₀ w, U g w⟫_𝕜 =
      ∫ x, ⟪multiplierAction α g₀ f x, multiplierAction α g f x⟫_𝕜 ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hrep g₀, hrep g] with x hx hy
    rw [hx, hy]
  simp_rw [hcoeff]
  refine (continuous_integral_of_compact_support μ (hfs.smul g₀)
    ((hF.comp (continuous_const.prodMk continuous_snd)).inner hF) fun g x hx ↦ ?_).tendsto g₀
  have hx' : g₀⁻¹ • x ∈ support f := by
    rw [mem_support]
    intro hzero
    exact hx (by simp [multiplierAction_apply, hzero])
  simpa only [smul_inv_smul] using
    Set.smul_mem_smul_set (a := g₀) (subset_tsupport f hx')

namespace TauCeti

/-- A jointly continuous multiplier cocycle with squared modulus equal almost everywhere to the
translated measure's density has strongly continuous orbit maps on `L²`. -/
theorem continuous_multiplierRep_apply [R1Space X] [WeaklyLocallyCompactSpace X]
    [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop] {ρ : G → X → ℝ≥0∞}
    (hα : IsMultiplierCocycle α) (hαc : Continuous (uncurry α))
    (hρ : μ.IsQuasiInvariantWith ρ) (hu : ∀ g, ∀ᵐ x ∂μ, ‖α g x‖ₑ ^ 2 = ρ g x)
    (v : Lp 𝕜 2 μ) : Continuous fun g ↦ multiplierRep μ α g v := by
  have hαm (g : G) : AEMeasurable (α g) μ :=
    (hαc.comp (continuous_const.prodMk continuous_id)).aemeasurable
  obtain ⟨hform, hU⟩ := multiplierRep_spec hα hαm hρ hu
  exact hU.continuous_apply_of_ae_eq_multiplierAction hαc
    (fun g ↦ (hρ.quasiMeasurePreserving_smul g).tendsto_ae) hform v

end TauCeti
