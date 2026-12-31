/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Unitary.DiscreteDecomposition
public import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.RightTranslation
import TauCeti.Analysis.Normed.Operator.Compact.Domination
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.HilbertSchmidt
import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
import TauCeti.MeasureTheory.Integral.Bochner.Lp
import TauCeti.MeasureTheory.Integral.Bochner.Orbit
import TauCeti.MeasureTheory.Integral.PeakFunction
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Discrete decomposition of `L²(H \ G, ω)` for a cocompact subgroup

Let `H` be a closed subgroup of a second countable locally compact Hausdorff group `G`, let `ω` be a
unitary character of `H`, and let `ρ` be a right invariant measure on `H \ G`, finite on compact
sets. If `H \ G` is compact, then `L²(H \ G, ω; ρ)` is a Hilbert direct sum of closed irreducible
subrepresentations for right translation, and each irreducible unitary representation occurs in it
with finite multiplicity. For the trivial character this is
`Subgroup.isDiscretelyDecomposable_lpRightTranslation`. The case needed for automorphic forms with
a fixed central character is that of a subgroup `H = Z Γ`, with `Z` central.

The proof is that of the Gelfand–Piatetski-Shapiro criterion. For `φ` continuous of compact support
on `G`, the operator `R(φ) = ∫ g, φ g • R(g) ∂μ` sends the class of `f` to the class of
`x ↦ ∫ g, φ g * f (x g) ∂μ`. The absolute value of this function is left `H`-invariant, so it is
enough to bound it on a compact set of representatives of `H \ G`, where it is at most `C ‖f‖₂` by
Hölder's inequality. The space embeds isometrically into `L²(G, m)`, for a finite measure `m` on `G`
with image `ρ`, and an operator into `L²(m)` whose values are bounded functions in this way is
Hilbert–Schmidt. So the operators `R(φ)` are compact.

## Main results

* `TauCeti.EquivariantL2.toLp_integral_smul_rightTranslation`: the function `R(φ) f`.
* `TauCeti.EquivariantL2.exists_norm_integral_mul_apply_mul_le`: it is bounded by `C ‖f‖₂`.
* `TauCeti.EquivariantL2.isCompactOperator_integral_smul_rightTranslation`: `R(φ)` is compact.
* `TauCeti.EquivariantL2.isDiscretelyDecomposable_rightTranslation`,
  `TauCeti.EquivariantL2.finiteDimensional_contIntertwiningMap_rightTranslation`: the discrete
  decomposition, with finite multiplicities.

## References

* I. M. Gelfand, M. I. Graev and I. I. Piatetski-Shapiro, *Representation Theory and Automorphic
  Functions*, Chapters 1 and 3.
* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §§10 and 14.
-/

public section

open MeasureTheory Measure MulAction Set
open scoped ContRepresentation ENNReal NNReal Topology

namespace TauCeti.EquivariantL2

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}
  [IsClosed (H : Set G)] {ω : H →* unitary ℂ} {ρ : Measure (orbitRel.Quotient H G)}
  [IsFiniteMeasureOnCompacts ρ] [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ]
  {μ : Measure G} {φ : G → ℂ} {f : G → ℂ}

/-- The integrand of the right convolution operator `R(φ)` is integrable. -/
private theorem integrable_smul_rightTranslation [IsFiniteMeasureOnCompacts μ] (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (u : EquivariantL2 ω ρ ℂ) :
    Integrable (fun g ↦ φ g • rightTranslation G ℂ ω ρ g u) μ :=
  (hφ.smul (continuous_rightTranslation_apply_of_isClosed u)).integrable_of_hasCompactSupport
    hc.smul_right

/-- **Right convolution on `L²(H \ G, ω; ρ)`.** For `φ` continuous of compact support, the operator
`∫ g, φ g • R(g) ∂μ` sends the class of `f` to the class of `x ↦ ∫ g, φ g * f (x * g) ∂μ`. This is
an equality almost everywhere for any measure `m` on `G` with image `ρ`. -/
theorem toLp_integral_smul_rightTranslation [IsFiniteMeasureOnCompacts μ] {m : Measure G}
    [SFinite m] (hm : MeasurePreserving (Quotient.mk (orbitRel H G)) m ρ) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hf : IsEquivariantL2 ω ρ f) :
    toLp hm (∫ g, φ g • rightTranslation G ℂ ω ρ g hf.toEquivariantL2 ∂μ) =ᵐ[m]
      fun x ↦ ∫ g, φ g * f (x * g) ∂μ := by
  have hint := integrable_smul_rightTranslation (μ := μ) hφ hc hf.toEquivariantL2
  let T := (toLp (𝕜 := ℂ) (ω := ω) (E := ℂ) hm).toContinuousLinearMap
  refine (T.integral_comp_comm hint).symm ▸ (T.integrable_comp hint).coeFn_integral_Lp
    (X := fun g x ↦ φ g * f (x * g)) ?_ (ae_of_all _ fun g ↦ ?_)
  · exact ((hφ.stronglyMeasurable.comp_measurable measurable_fst).mul
      (hf.stronglyMeasurable.comp_measurable
        (measurable_snd.mul measurable_fst))).aestronglyMeasurable
  · simp only [T, LinearIsometry.coe_toContinuousLinearMap, map_smul,
      rightTranslation_toEquivariantL2, toLp_toEquivariantL2]
    filter_upwards [Lp.coeFn_smul (φ g) ((hf.comp_smul (MulOpposite.op g)).memLp hm).toLp,
      ((hf.comp_smul (MulOpposite.op g)).memLp hm).coeFn_toLp] with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul, op_smul_eq_mul]

variable (ω ρ μ) in
/-- **Right convolution operators are bounded into the bounded functions.** Let `H \ G` be compact
and `φ` continuous of compact support. For `f` in `L²(H \ G, ω; ρ)`, the function
`x ↦ ∫ g, φ g * f (x * g) ∂μ` is bounded by a multiple of the norm of `f`. -/
theorem exists_norm_integral_mul_apply_mul_le [CompactSpace (orbitRel.Quotient H G)]
    [NeZero ρ] [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ≥0, ∀ {f : G → ℂ} (hf : IsEquivariantL2 ω ρ f) (x : G),
      ‖∫ g, φ g * f (x * g) ∂μ‖ ≤ C * ‖hf.toEquivariantL2‖ := by
  obtain rfl | _ := eq_zero_or_neZero μ
  · exact ⟨0, by simp⟩
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_regular
  have : μ.IsHaarMeasure := { }
  have hq := isOpenQuotientMap_quotientMk (Γ := H) (T := G)
  obtain ⟨L, hL, hLuniv⟩ := hq.isOpenMap.exists_isCompact_subset_image isCompact_univ
    hq.surjective.range_eq.ge
  obtain ⟨c, hcL⟩ := H.exists_eLpNorm_comp_mk_mul_le (E := ℝ) μ ρ 2 hL hc
  have hφ2 : eLpNorm φ 2 (μ.restrict (tsupport φ)) ≠ ∞ :=
    ((hφ.memLp_of_hasCompactSupport hc).restrict _).eLpNorm_ne_top
  refine ⟨(eLpNorm φ 2 (μ.restrict (tsupport φ))).toNNReal * c, fun {f} hf x ↦ ?_⟩
  -- Move `x` into the compact set `L` of representatives.
  obtain ⟨y, hy, hxy⟩ := hLuniv (mem_univ (Quotient.mk (orbitRel H G) x))
  obtain ⟨h, rfl⟩ := Quotient.exact hxy.symm
  have hh (g : G) : φ g * f (h • y * g) = (ω h : ℂ) * (φ g * f (y * g)) := by
    rw [smul_mul_assoc, hf.map_smul, smul_eq_mul, mul_left_comm]
  simp only [hh, integral_const_mul, norm_mul, CStarRing.norm_coe_unitary, one_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ) fun g hg ↦ by
    rw [image_eq_zero_of_notMem_tsupport hg, zero_mul]]
  have h₁ := hcL (fun q ↦ ‖f q.out‖) y hy
  simp only [hf.norm_apply_out_mk] at h₁
  rw [eLpNorm_norm (fun g ↦ f (y * g)) (hf.stronglyMeasurable.comp_measurable
    (measurable_const_mul y)).aestronglyMeasurable, ← eNorm_toEquivariantL2 hf] at h₁
  have h₂ := (enorm_integral_smul_le (μ := μ.restrict (tsupport φ)) (p := 2) (q := 2) (a := φ)
    (f := fun g ↦ f (y * g))).trans (mul_le_mul_right h₁ _)
  simpa [mul_assoc, ENNReal.coe_toNNReal_eq_toReal] using ENNReal.toReal_mono (by finiteness) h₂

/-- **Right convolution operators are compact.** Let `H \ G` be compact. For `φ` continuous of
compact support, the operator `∫ g, φ g • R(g) ∂μ` on `L²(H \ G, ω; ρ)` is compact. -/
theorem isCompactOperator_integral_smul_rightTranslation [CompactSpace (orbitRel.Quotient H G)]
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    IsCompactOperator fun u : EquivariantL2 ω ρ ℂ ↦
      ∫ g, φ g • rightTranslation G ℂ ω ρ g u ∂μ := by
  obtain rfl | _ := eq_zero_or_neZero ρ
  · have (u : EquivariantL2 ω (0 : Measure (orbitRel.Quotient H G)) ℂ) : u = 0 := by
      induction u using induction_on with | h f hf => simp [hf.toEquivariantL2_eq_zero_iff]
    exact ⟨{0}, isCompact_singleton, Filter.univ_mem' fun _ ↦ this _⟩
  have : IsFiniteMeasure ρ := ⟨isCompact_univ.measure_lt_top⟩
  obtain ⟨m, _, hm⟩ := H.exists_measurePreserving_quotient_mk ρ
  have : IsFiniteMeasure (m.map (Quotient.mk (orbitRel H G))) := hm.map_eq ▸ inferInstance
  have : IsFiniteMeasure m := isFiniteMeasure_of_map hm.aemeasurable
  obtain ⟨C, hC⟩ := exists_norm_integral_mul_apply_mul_le ω ρ μ hφ hc
  obtain ⟨T, hT⟩ : ∃ T : EquivariantL2 ω ρ ℂ →L[ℂ] EquivariantL2 ω ρ ℂ,
      ∀ u, T u = ∫ g, φ g • rightTranslation G ℂ ω ρ g u ∂μ :=
    ⟨orbitIntegralCLM (fun g ↦ φ g • rightTranslation G ℂ ω ρ g)
      (integrable_smul_rightTranslation (μ := μ) hφ hc), orbitIntegralCLM_apply _ _⟩
  have hb (u : EquivariantL2 ω ρ ℂ) : ∀ᵐ x ∂m, ‖toLp hm (T u) x‖ ≤ C * ‖u‖ := by
    obtain ⟨f, hf, rfl⟩ := u.exists_toEquivariantL2_eq
    filter_upwards [toLp_integral_smul_rightTranslation (μ := μ) hm hφ hc hf] with x hx
    rw [hT, hx]
    exact hC hf x
  have hS : IsCompactOperator ((toLp hm).toContinuousLinearMap.comp T) :=
    ContinuousLinearMap.isCompactOperator_of_ae_norm_le hb
  simp only [← hT]
  exact IsCompactOperator.of_norm_le_mul_norm (C := 1) hS fun u ↦ by simp

variable [CompactSpace (orbitRel.Quotient H G)]

/-- If `H \ G` is compact, the von Neumann algebra generated by the right translations on
`L²(H \ G, ω; ρ)` has enough compact operators: none of the nonzero vectors is killed by all of
them. -/
theorem exists_isCompactOperator_apply_ne_zero_rightTranslation {u : EquivariantL2 ω ρ ℂ}
    (hu : u ≠ 0) :
    ∃ T ∈ VonNeumannAlgebra.adjoin (Set.range (rightTranslation G ℂ ω ρ)),
      IsCompactOperator T ∧ T u ≠ 0 := by
  refine ContRepresentation.exists_isCompactOperator_apply_ne_zero_of_integral
    continuous_rightTranslation_apply_of_isClosed haar (fun U hU ↦ ?_) hu
  obtain ⟨φ, hφ0, hφU, hφ1⟩ := exists_nonneg_tsupport_subset_integral_eq_one haar hU
  exact ⟨φ, φ.continuous, φ.hasCompactSupport, hφ0, fun h0 ↦ by simp [h0] at hφ1,
    (subset_tsupport _).trans hφU, isCompactOperator_integral_smul_rightTranslation
      (Complex.continuous_ofReal.comp φ.continuous)
      (φ.hasCompactSupport.comp_left Complex.ofReal_zero)⟩

variable (ω ρ) in
/-- **Discrete decomposition of `L²(H \ G, ω)`.** Let `H` be a closed subgroup of a second countable
locally compact Hausdorff group `G` with `H \ G` compact, let `ω` be a unitary character of `H`, and
let `ρ` be a right invariant measure on `H \ G`, finite on compact sets. Then `L²(H \ G, ω; ρ)` is a
Hilbert direct sum of closed irreducible subrepresentations for right translation. -/
theorem isDiscretelyDecomposable_rightTranslation :
    (rightTranslation G ℂ ω ρ).IsDiscretelyDecomposable :=
  isUnitary_rightTranslation.isDiscretelyDecomposable fun _ ↦
    exists_isCompactOperator_apply_ne_zero_rightTranslation

variable (ω ρ) in
/-- **Finite multiplicities in `L²(H \ G, ω)`.** If `H \ G` is compact, every irreducible unitary
representation `σ` of `G` has finite multiplicity in `L²(H \ G, ω; ρ)`: the space of continuous
intertwining maps is finite dimensional. -/
theorem finiteDimensional_contIntertwiningMap_rightTranslation {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {σ : ContRepresentation ℂ G W} (hσ : σ.IsUnitary) (hirr : σ.IsTopologicallyIrreducible) :
    FiniteDimensional ℂ (σ →ⁱL rightTranslation G ℂ ω ρ) :=
  isUnitary_rightTranslation.finiteDimensional_contIntertwiningMap
    (fun _ ↦ exists_isCompactOperator_apply_ne_zero_rightTranslation) hσ hirr

end TauCeti.EquivariantL2
