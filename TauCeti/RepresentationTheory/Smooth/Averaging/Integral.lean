/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Averaging
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Group.Measure

/-!
# The averaging projector as an integral

For a smooth representation `ρ` of a group `G` and a compact subgroup `K`, the averaging projector
`e_K` is defined algebraically, by a finite sum over the `K`-orbit of a vector. If `μ` is a
right-invariant measure on `G`, then `e_K` is also given by integration over `K`: for every linear
form `φ`, `∫_K φ (ρ k v) dμ(k) = μ(K) φ (e_K v)`.

## Main results

* `Representation.integrableOn_apply_apply`: the matrix coefficient `g ↦ φ (ρ g v)` is integrable
  over every compact set of finite measure.
* `Representation.setIntegral_apply_apply_eq_measureReal_smul_smoothAverage`: the formula above.
-/

public section

open MeasureTheory

namespace Representation

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [AddCommGroup V] [Module 𝕜 V] (ρ : Representation 𝕜 G V) [IsSmooth ρ]
  (μ : Measure G)

/-- The matrix coefficients of a smooth representation are integrable over every compact set of
finite measure. -/
theorem integrableOn_apply_apply [ContinuousConstSMul G G] {K : Set G} (hK : IsCompact K)
    (hμK : μ K ≠ ⊤) (φ : V →ₗ[𝕜] 𝕜) (v : V) : IntegrableOn (fun g ↦ φ (ρ g v)) K μ := by
  have hc : Continuous fun g ↦ φ (ρ g v) := ((ρ.isLocallyConstant_orbit v).comp φ).continuous
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  refine .of_bound hμK.lt_top hc.measurable.aestronglyMeasurable C ?_
  rw [ae_restrict_iff (measurableSet_le hc.norm.measurable measurable_const)]
  exact .of_forall hC

/-- If a compact subgroup `K` has infinite measure for a right-invariant measure, the only matrix
coefficient that is integrable over `K` is zero on `K`. -/
private theorem apply_apply_eq_zero_of_integrableOn [SeparatelyContinuousMul G] [MeasurableMul G]
    [μ.IsMulRightInvariant] (K : Subgroup G) [CompactSpace K] (hμK : μ K = ⊤) {φ : V →ₗ[𝕜] 𝕜}
    {v : V} (hint : IntegrableOn (fun g ↦ φ (ρ g v)) K μ) {k : G} (hk : k ∈ K) :
    φ (ρ k v) = 0 := by
  by_contra hne
  let S : Set G := {g | ‖φ (ρ k v)‖ ≤ ‖φ (ρ g v)‖}
  have hS : IsOpen S := (ρ.isLocallyConstant_orbit v).comp φ
    {c | ‖φ (ρ k v)‖ ≤ ‖c‖}
  have hSK : μ (S ∩ K) < ⊤ := by
    rw [← Measure.restrict_apply hS.measurableSet]
    exact Integrable.measure_norm_ge_lt_top hint (norm_pos_iff.2 hne)
  refine (IsCompact.measure_lt_top_of_nhdsWithin (isCompact_iff_compactSpace.2 ‹_›)
    fun g hg ↦ ?_).ne hμK
  -- right translation by `k⁻¹ g` carries `S ∩ K` to a neighbourhood of `g` in `K`
  refine ⟨(· * (g⁻¹ * k)) ⁻¹' (S ∩ K), ?_, by rwa [measure_preimage_mul_right]⟩
  refine Filter.mem_of_superset (inter_mem_nhdsWithin _ ((hS.preimage
    (continuous_mul_const (g⁻¹ * k))).mem_nhds (by simp [S]))) fun x hx ↦ ⟨hx.2, ?_⟩
  exact K.mul_mem hx.1 (K.mul_mem (K.inv_mem hg) hk)

/-- **The averaging projector of a compact subgroup is an integral**: for a smooth representation
`ρ` of `G`, a compact subgroup `K`, a right-invariant measure `μ` on `G` and a linear form `φ`,
`∫_K φ (ρ k v) dμ(k) = μ(K) φ (e_K v)`. If `K` has infinite measure, both sides are `0`. -/
theorem setIntegral_apply_apply_eq_measureReal_smul_smoothAverage [SeparatelyContinuousMul G]
    [MeasurableMul G] [μ.IsMulRightInvariant] (K : Subgroup G) [CompactSpace K]
    (hK : TauCeti.HasUnitProOrder 𝕜 K) (φ : V →ₗ[𝕜] 𝕜) (v : V) :
    ∫ k in (K : Set G), φ (ρ k v) ∂μ =
      μ.real K • φ (smoothAverage (ρ.comp K.subtype) hK v) := by
  rcases eq_or_ne (μ K) ⊤ with hμK | hμK
  · rw [measureReal_def, hμK, ENNReal.toReal_top, zero_smul]
    by_cases hint : IntegrableOn (fun k ↦ φ (ρ k v)) K μ
    · exact setIntegral_eq_zero_of_forall_eq_zero fun k hk ↦
        ρ.apply_apply_eq_zero_of_integrableOn μ K hμK hint hk
    · exact integral_undef hint
  have hint := ρ.integrableOn_apply_apply μ (isCompact_iff_compactSpace.2 ‹_›) hμK φ
  -- the integral is a linear form in `v`, constant on orbits, so it is unchanged by averaging `v`
  let J : V →ₗ[𝕜] 𝕜 :=
    { toFun v := ∫ k in (K : Set G), φ (ρ k v) ∂μ
      map_add' v w := by
        simp only [map_add]
        exact integral_add (hint v) (hint w)
      map_smul' c v := by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, integral_const_mul] }
  have hJ (k : K) : J (ρ.comp K.subtype k v) = J v := by
    have hpre : (· * (k : G)) ⁻¹' (K : Set G) = K := by
      ext g
      exact K.mul_mem_cancel_right k.property
    have h := (MeasurableEquiv.mulRight (k : G)).restrict_map μ K
    rw [MeasurableEquiv.coe_mulRight, map_mul_right_eq_self, hpre] at h
    have h2 := integral_map_equiv (MeasurableEquiv.mulRight (k : G)) (μ := μ.restrict K)
      fun g ↦ φ (ρ g v)
    rw [MeasurableEquiv.coe_mulRight, ← h] at h2
    simpa [J] using h2.symm
  have hconst (w : V) (hw : ∀ k : K, ρ k w = w) : J w = μ.real K • φ w := by
    have h : Set.EqOn (fun g ↦ φ (ρ g w)) (fun _ ↦ φ w) K :=
      fun g hg ↦ congrArg φ (hw ⟨g, hg⟩)
    have hm : MeasurableSet {g | φ (ρ g w) = φ w} :=
      (((ρ.isLocallyConstant_orbit w).comp φ).isOpen_fiber (φ w)).measurableSet
    calc ∫ k in (K : Set G), φ (ρ k w) ∂μ = ∫ _ in (K : Set G), φ w ∂μ :=
          integral_congr_ae ((ae_restrict_iff hm).2 (.of_forall h))
      _ = μ.real K • φ w := setIntegral_const _
  calc ∫ k in (K : Set G), φ (ρ k v) ∂μ = J (smoothAverage (ρ.comp K.subtype) hK v) :=
        (map_smoothAverage_of_forall_apply_eq _ hK J hJ).symm
    _ = μ.real K • φ (smoothAverage (ρ.comp K.subtype) hK v) :=
        hconst _ fun k ↦ apply_smoothAverage_apply (ρ.comp K.subtype) hK k v

end Representation
