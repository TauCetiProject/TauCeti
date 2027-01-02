/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Unitary.DiscreteDecomposition
public import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.RightTranslation
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.InvariantFunction
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.MeasureTheory.Function.Lp.HilbertSchmidt
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Quotient
import TauCeti.MeasureTheory.Group.Convolution.RightRegularIntegral
import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
import TauCeti.MeasureTheory.Integral.Bochner.Lp
import TauCeti.MeasureTheory.Integral.PeakFunction
import TauCeti.RepresentationTheory.Continuous.Integrated.CompactSupport

/-!
# Discrete decomposition of `L²(H \ G, ω)` for a cocompact subgroup

Let `H` be a closed subgroup of a second countable locally compact Hausdorff group `G`, let `ω` be a
unitary character of `H`, and let `ρ` be a right invariant measure on `H \ G`, finite on compact
sets. If `H \ G` is compact, then `L²(H \ G, ω; ρ)` is a Hilbert direct sum of closed irreducible
subrepresentations for right translation, and each irreducible unitary representation occurs in it
with finite multiplicity. For the trivial character this is the decomposition of `L²(H \ G, ρ)`,
`Subgroup.isDiscretelyDecomposable_lpRightTranslation`. The case needed for automorphic forms with
a fixed central character is that of a subgroup `H = Z Γ`, with `Z` central.

The proof is that of the Gelfand–Piatetski-Shapiro criterion. Let `μ` be a left invariant measure on
`G`, finite on compact sets. For `φ` continuous of compact support on `G`, the operator
`R(φ) = ∫ g, φ g • R(g) ∂μ`, which is `ContRepresentation.integratedOperatorCc`, sends the class of
`f` to the class of `x ↦ ∫ g, φ g * f (x g) ∂μ`. The absolute value of this function is left
`H`-invariant, so it is enough to bound it on a compact set of representatives of `H \ G`, where it
is at most `C ‖f‖₂` by Hölder's inequality. The space embeds isometrically into `L²(G, m)`, for a
finite measure `m` on `G` with image `ρ`, and an operator into `L²(m)` whose values are bounded
functions in this way is Hilbert–Schmidt. So the operators `R(φ)` are compact.

## Main results

* `TauCeti.EquivariantL2.coeFn_toLp_integral_smul_rightTranslation`,
  `TauCeti.EquivariantL2.integral_smul_rightTranslation_toEquivariantL2`: the function `R(φ) f`.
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
  {μ : Measure G} {φ : G → ℂ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Right convolution on `L²(H \ G, ω; ρ)`.** Let `μ` be a measure on `G`, finite on compact
sets. For `φ` continuous of compact support, the operator `∫ g, φ g • R(g) ∂μ` sends the class of
`f` to the class of `x ↦ ∫ g, φ g • f (x * g) ∂μ`. This is an equality almost everywhere for any
s-finite measure `m` on `G` with image `ρ`. -/
theorem coeFn_toLp_integral_smul_rightTranslation [CompleteSpace E] [IsFiniteMeasureOnCompacts μ]
    {f : G → E} {m : Measure G} [SFinite m]
    (hm : MeasurePreserving (Quotient.mk (orbitRel H G)) m ρ) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hf : IsEquivariantL2 ω ρ f) :
    toLp hm (∫ g, φ g • rightTranslation G E ω ρ g hf.toEquivariantL2 ∂μ) =ᵐ[m]
      fun x ↦ ∫ g, φ g • f (x * g) ∂μ := by
  have hint := (toLp (𝕜 := ℂ) (ω := ω) (E := E) hm).toContinuousLinearMap.integrable_comp
    (ContRepresentation.integrable_compactlySupported_smul _
      continuous_rightTranslation_apply_of_isClosed μ ⟨⟨φ, hφ⟩, hc⟩ hf.toEquivariantL2)
  rw [← (toLp (𝕜 := ℂ) (ω := ω) (E := E) hm).integral_comp_comm]
  refine hint.coeFn_integral_Lp (X := fun g x ↦ φ g • f (x * g)) ?_ (ae_of_all _ fun g ↦ ?_)
  · exact ((hφ.stronglyMeasurable.comp_measurable measurable_fst).smul
      (hf.stronglyMeasurable.comp_measurable
        (measurable_snd.mul measurable_fst))).aestronglyMeasurable
  · simp only [CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk,
      LinearIsometry.coe_toContinuousLinearMap, map_smul, rightTranslation_toEquivariantL2,
      toLp_toEquivariantL2]
    filter_upwards [Lp.coeFn_smul (φ g) ((hf.comp_smul (MulOpposite.op g)).memLp hm).toLp,
      ((hf.comp_smul (MulOpposite.op g)).memLp hm).coeFn_toLp] with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, op_smul_eq_mul]

/-- For `φ` continuous of compact support and `f` in `L²(H \ G, ω; ρ)`, the function
`x ↦ ∫ g, φ g • f (x * g) ∂μ` lies in `L²(H \ G, ω; ρ)`. -/
theorem _root_.TauCeti.IsEquivariantL2.integral_smul_apply_mul [CompleteSpace E]
    [IsFiniteMeasureOnCompacts μ] {f : G → E} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hf : IsEquivariantL2 ω ρ f) : IsEquivariantL2 ω ρ fun x ↦ ∫ g, φ g • f (x * g) ∂μ := by
  have hm := stronglyMeasurable_integral_smul_apply_mul
    (hφ.integrable_of_hasCompactSupport (μ := μ) hc) hf.stronglyMeasurable
  have hω (h : H) (x : G) :
      ∫ g, φ g • f (h • x * g) ∂μ = (ω h : ℂ) • ∫ g, φ g • f (x * g) ∂μ := by
    simp only [smul_mul_assoc, hf.map_smul, smul_comm (φ _), integral_smul]
  have hnorm (h : H) (x : G) :
      ‖∫ g, φ g • f (h • x * g) ∂μ‖ = ‖∫ g, φ g • f (x * g) ∂μ‖ := by
    rw [hω, norm_smul, CStarRing.norm_coe_unitary, one_mul]
  have hout := hm.norm.comp_out_of_smul_invariant hnorm
  refine ⟨hm, hω, ?_⟩
  obtain ⟨m, _, hmρ⟩ := H.exists_measurePreserving_quotient_mk ρ
  rw [← hmρ.map_eq, memLp_map_measure_iff hout.aestronglyMeasurable hmρ.aemeasurable]
  have h : MemLp (fun x ↦ ∫ g, φ g • f (x * g) ∂μ) 2 m :=
    (memLp_congr_ae (coeFn_toLp_integral_smul_rightTranslation hmρ hφ hc hf)).1 (Lp.memLp _)
  exact h.norm.congr_norm (hout.comp_measurable measurable_quotient_mk'').aestronglyMeasurable
    (ae_of_all _ fun x ↦ congrArg norm (MulAction.apply_out_mk_of_smul_invariant
      (F := fun x ↦ ‖∫ g, φ g • f (x * g) ∂μ‖) hnorm x).symm)

/-- **Right convolution on `L²(H \ G, ω; ρ)`**: for `φ` continuous of compact support, the operator
`∫ g, φ g • R(g) ∂μ` sends the class of `f` to the class of `x ↦ ∫ g, φ g • f (x * g) ∂μ`. -/
theorem integral_smul_rightTranslation_toEquivariantL2 [CompleteSpace E]
    [IsFiniteMeasureOnCompacts μ] {f : G → E} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hf : IsEquivariantL2 ω ρ f) :
    ∫ g, φ g • rightTranslation G E ω ρ g hf.toEquivariantL2 ∂μ =
      (hf.integral_smul_apply_mul (μ := μ) hφ hc).toEquivariantL2 := by
  obtain ⟨m, _, hm⟩ := H.exists_measurePreserving_quotient_mk ρ
  refine (toLp hm).injective (Lp.ext ?_)
  rw [toLp_toEquivariantL2]
  exact (coeFn_toLp_integral_smul_rightTranslation hm hφ hc hf).trans (MemLp.coeFn_toLp _).symm

/-- **Right convolution operators are compact.** Let `H \ G` be compact, and let `μ` be a left
invariant measure on `G`, finite on compact sets. For `φ` continuous of compact support, the
operator `∫ g, φ g • R(g) ∂μ` on `L²(H \ G, ω; ρ)` is compact. -/
theorem isCompactOperator_integral_smul_rightTranslation [CompactSpace (orbitRel.Quotient H G)]
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    IsCompactOperator fun u : EquivariantL2 ω ρ ℂ ↦
      ∫ g, φ g • rightTranslation G ℂ ω ρ g u ∂μ := by
  obtain rfl | _ := eq_zero_or_neZero ρ
  · exact ⟨{0}, isCompact_singleton, Filter.univ_mem' fun _ ↦ Subsingleton.elim _ _⟩
  have : IsFiniteMeasure ρ := ⟨isCompact_univ.measure_lt_top⟩
  obtain ⟨m, _, hm⟩ := H.exists_measurePreserving_quotient_mk ρ
  have : IsFiniteMeasure (m.map (Quotient.mk (orbitRel H G))) := hm.map_eq ▸ inferInstance
  have : IsFiniteMeasure m := isFiniteMeasure_of_map hm.aemeasurable
  -- The functions in the image of `R(φ)` are bounded.
  obtain ⟨C, hC⟩ := H.exists_enorm_integral_smul_apply_mul_le (E := ℂ) μ ρ one_le_two hφ hc
    isCompact_univ
  let T := ContRepresentation.integratedOperatorCc (rightTranslation G ℂ ω ρ)
    continuous_rightTranslation_apply_of_isClosed μ ⟨⟨φ, hφ⟩, hc⟩
  have hT (u) : T u = ∫ g, φ g • rightTranslation G ℂ ω ρ g u ∂μ :=
    ContRepresentation.integratedOperatorCc_apply _ _ μ _ u
  have hb (u : EquivariantL2 ω ρ ℂ) : ∀ᵐ x ∂m, ‖toLp hm (T u) x‖ ≤ C * ‖u‖ := by
    obtain ⟨f, hf, rfl⟩ := u.exists_toEquivariantL2_eq
    filter_upwards [coeFn_toLp_integral_smul_rightTranslation (μ := μ) hm hφ hc hf] with x hx
    have h := hC hf.stronglyMeasurable hf.norm_map_smul x (mem_univ _)
    rw [← eNorm_toEquivariantL2 hf] at h
    rw [hT, hx]
    simpa using ENNReal.toReal_mono (by finiteness) h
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
