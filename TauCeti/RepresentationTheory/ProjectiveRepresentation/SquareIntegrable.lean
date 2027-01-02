/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.GroupExtension.FactorSet
public import TauCeti.MeasureTheory.Measure.Haar.Basic
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.CircleExtension
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.FormalDegree.Dimension
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.RepresentationTheory.Continuous.Unitary.AdmissibleWindows
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Orthogonality
import TauCeti.RepresentationTheory.ProjectiveRepresentation.Coefficient

/-!
# Square integrability of projective unitary lifts

The circle extension turns a projective unitary lift `D` into an ordinary unitary
representation, and the coefficient of `(z,x)` gains the factor `conj z`.
Any measure on the extension projecting to the original measure preserves squared
coefficient integrals and the paired products in Schur orthogonality. We use the product
with Haar probability on the circle for existence and the canonical section for a supplied
degree.

Let `D` be topologically irreducible on a second-countable group, with a measure invariant
under left translation and inversion. One square-integrable coefficient of two nonzero vectors
makes the measure locally finite and every coefficient square integrable. If the measure is
positive on nonempty open sets, it also gives a unique formal degree. This covers Haar measure
on a unimodular group. The mixed identity for a supplied degree needs neither irreducibility nor
invariance of the measure.

Compare P. Aniello, *Square integrable projective representations and square integrable
representations modulo a relatively central subgroup (I)*, arXiv:quant-ph/0302200v3,
(15)–(17) and Theorem 2, pp. 7–9. In his convention the multiplier is `conj m`
and the circle coordinate is `z⁻¹`.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace TauCeti.ProjectiveUnitaryLift

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : ProjectiveUnitaryLift G H)

open scoped CircleExtension

section Measure

variable [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} {ρ : Measure D.CircleExtension}

/-- Over any measure projecting to `μ`, the squared coefficient integral is unchanged. -/
theorem lintegral_enorm_inner_circleRepresentation_sq
    (hp : MeasurePreserving FactorSet.Extension.right ρ μ) (v u : H) :
    (∫⁻ x, ‖⟪D.circleRepresentation x v, u⟫_ℂ‖ₑ ^ 2 ∂ρ) =
      ∫⁻ x, ‖⟪D x v, u⟫_ℂ‖ₑ ^ 2 ∂μ := by
  have hm : Measurable fun x ↦ ‖⟪D x v, u⟫_ℂ‖ₑ ^ 2 :=
    ((D.continuous_apply v).inner continuous_const).measurable.eNorm.pow_const _
  rw [← hp.lintegral_comp hm]
  apply lintegral_congr
  intro x
  simp only [circleRepresentation_apply, inner_smul_left, ← ofReal_norm, norm_mul,
    RCLike.norm_conj, Circle.norm_coe, one_mul]

/-- Over any measure projecting to `μ`, a coefficient of the circle representation is in `Lᵖ`
exactly when the corresponding coefficient of the lift is. -/
theorem memLp_inner_circleRepresentation_iff {p : ℝ≥0∞}
    (hp : MeasurePreserving FactorSet.Extension.right ρ μ) (v u : H) :
    MemLp (fun x ↦ ⟪D.circleRepresentation x v, u⟫_ℂ) p ρ ↔
      MemLp (fun x ↦ ⟪D x v, u⟫_ℂ) p μ := by
  have hl : Continuous fun x ↦ ⟪D.circleRepresentation x v, u⟫_ℂ :=
    (D.continuous_circleRepresentation_apply v).inner continuous_const
  have hb : Continuous fun x ↦ ⟪D x v, u⟫_ℂ := (D.continuous_apply v).inner continuous_const
  conv_rhs => rw [← hp.map_eq, memLp_map_measure_iff hb.aestronglyMeasurable hp.aemeasurable]
  refine memLp_congr_norm hl.aestronglyMeasurable
    (hb.aestronglyMeasurable.comp_measurePreserving hp) (.of_forall fun x ↦ ?_)
  simp [inner_smul_left]

variable {d : ℝ}

/-- The ordinary and projective degree conditions coincide over a measure-preserving
projection from the circle extension. -/
theorem hasFormalDegree_circleRepresentation_iff
    (hp : MeasurePreserving FactorSet.Extension.right ρ μ) :
    D.circleRepresentation.HasFormalDegree ρ d ↔ D.HasFormalDegree μ d := by
  constructor
  · intro hd
    exact ⟨hd.pos, fun v u ↦ (D.lintegral_enorm_inner_circleRepresentation_sq hp v u).symm.trans
      (hd.lintegral_enorm_inner_sq v u)⟩
  · intro hd
    exact ⟨hd.pos, fun v u ↦ (D.lintegral_enorm_inner_circleRepresentation_sq hp v u).trans
      (hd.lintegral_enorm_inner_sq v u)⟩

/-- Over any measure projecting to `μ`, the integral of one coefficient of the circle representation
times the conjugate of another equals the corresponding integral for the lift. -/
theorem integral_inner_mul_conj_inner_circleRepresentation
    (hp : MeasurePreserving FactorSet.Extension.right ρ μ) (v u b a : H) :
    (∫ x, ⟪D.circleRepresentation x v, u⟫_ℂ * conj ⟪D.circleRepresentation x b, a⟫_ℂ
      ∂ρ) =
      ∫ x, ⟪D x v, u⟫_ℂ * conj ⟪D x b, a⟫_ℂ ∂μ := by
  have hf : Continuous fun x ↦ ⟪D x v, u⟫_ℂ * conj ⟪D x b, a⟫_ℂ := by fun_prop
  conv_rhs => rw [← hp.map_eq, integral_map hp.aemeasurable hf.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [circleRepresentation_apply, inner_smul_left, map_mul, starRingEnd_self_apply]
  rw [mul_mul_mul_comm, mul_comm (conj _), Circle.coe_mul_conj, one_mul]

variable {D}

/-- **Projective Schur orthogonality** in the convention linear in the second slot. -/
theorem HasFormalDegree.integral_inner_mul_conj_inner
    (hd : D.HasFormalDegree μ d) (v u b a : H) :
    (∫ x, ⟪D x v, u⟫_ℂ * conj ⟪D x b, a⟫_ℂ ∂μ) = ⟪a, u⟫_ℂ * ⟪v, b⟫_ℂ / d := by
  have hp := D.circleFactorSet.measurePreserving_right_map_canonicalSection μ
  have h := (D.hasFormalDegree_circleRepresentation_iff hp).2 hd
  rw [← D.integral_inner_mul_conj_inner_circleRepresentation hp]
  simpa only [mul_comm] using h.integral_conj_inner_mul_inner
    D.continuous_circleRepresentation_apply b v a u

end Measure

section Existence

variable [MeasurableSpace G] [IsTopologicalGroup G] [BorelSpace G] {μ : Measure G}

variable {D} in
/-- If a topologically irreducible lift has a coefficient of two nonzero vectors in `Lᵖ` of a
left-invariant measure for a finite exponent `p`, then the measure is locally finite. -/
theorem IsTopologicallyIrreducible.isLocallyFiniteMeasure_of_memLp_inner [μ.IsMulLeftInvariant]
    (h : D.IsTopologicallyIrreducible) {p : ℝ≥0∞} (hp : p ≠ ∞) {v₀ u₀ : H} (hv : v₀ ≠ 0)
    (hu : u₀ ≠ 0) (hsq : MemLp (fun x ↦ ⟪D x v₀, u₀⟫_ℂ) p μ) : IsLocallyFiniteMeasure μ := by
  obtain ⟨x, hx⟩ : ∃ x, ⟪D x v₀, u₀⟫_ℂ ≠ 0 := by
    by_contra! h₀
    have hle : Submodule.span ℂ (Set.range fun x ↦ D.circleRepresentation x v₀) ≤ (ℂ ∙ u₀)ᗮ :=
      Submodule.span_le.2 <| Set.range_subset_iff.2 fun x ↦
        Submodule.mem_orthogonal_singleton_iff_inner_left.2 (by simp [inner_smul_left, h₀])
    have hd := (D.isTopologicallyIrreducible_circleRepresentation_iff.mpr h).dense_span hv
    exact hu <| hd.eq_zero_of_inner_right ℂ fun w hw ↦
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hle hw)
  -- The coefficient exceeds some `ε > 0` in norm on a nonempty open set of finite measure.
  obtain ⟨ε, hε, hεx⟩ := exists_between (nnNorm_pos.2 hx)
  have hc : Continuous fun y ↦ ‖⟪D y v₀, u₀⟫_ℂ‖₊ :=
    ((D.continuous_apply v₀).inner continuous_const).nnNorm
  refine isLocallyFiniteMeasure_of_smulInvariant G (isOpen_lt continuous_const hc) ⟨x, hεx⟩ ?_
  rcases eq_or_ne p 0 with rfl | hp₀
  · refine ((measure_mono fun y hy ↦ ?_).trans_lt hsq.measure_support_lt_top).ne
    simpa using (hε.trans hy).ne'
  · exact ((measure_mono fun y hy ↦ le_of_lt hy).trans_lt
      (hsq.meas_ge_lt_top hp₀ hp hε.ne')).ne

variable [SecondCountableTopology G]

section Product

variable (μ)

/-- The product of Haar probability on the circle with base Haar measure is a Haar measure. -/
theorem isHaarMeasure_circleFactorSet [μ.IsHaarMeasure] [SFinite μ] :
    (D.circleFactorSet.prodMeasure (Measure.haarMeasure ⊤) μ).IsHaarMeasure := by
  apply FactorSet.isHaarMeasure_prodMeasure _ _ _ D.continuous_circleFactorSet.measurable
  exact fun _ ↦ MeasurePreserving.id _

/-- The product of Haar probability on the circle with a base measure invariant under left
translation and inversion is invariant under inversion. -/
theorem isInvInvariant_circleFactorSet [μ.IsMulLeftInvariant] [μ.IsInvInvariant] :
    (D.circleFactorSet.prodMeasure (Measure.haarMeasure ⊤) μ).IsInvInvariant := by
  by_cases hμ : SFinite μ
  swap
  · simp only [FactorSet.prodMeasure_def, Measure.prod_eq_zero_of_not_sfinite hμ, Measure.map_zero]
    exact ⟨Measure.map_zero _⟩
  have := D.circleFactorSet.isMulLeftInvariant_prodMeasure
    (Measure.haarMeasure ⊤) μ D.continuous_circleFactorSet.measurable
    (fun _ ↦ MeasurePreserving.id _)
  have := Measure.isMulRightInvariant_of_isInvInvariant μ
  have := D.circleFactorSet.isMulRightInvariant_prodMeasure
    (Measure.haarMeasure ⊤) μ D.continuous_circleFactorSet.measurable
    (fun _ ↦ measurable_const)
  have := ((D.circleFactorSet.measurePreserving_measurableEquivProd
    (Measure.haarMeasure ⊤) μ).symm _).sfinite
  exact Measure.isInvInvariant_of_isMulRightInvariant _

end Product

variable {D}

/-- **One-coefficient criterion.** If a topologically irreducible lift has a square-integrable
coefficient of two nonzero vectors, for a measure invariant under left translation and inversion,
then all its coefficients are square integrable. -/
theorem IsTopologicallyIrreducible.memLp_inner_of_memLp [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    (h : D.IsTopologicallyIrreducible) {v₀ u₀ : H} (hv : v₀ ≠ 0) (hu : u₀ ≠ 0)
    (hsq : MemLp (fun x ↦ ⟪D x v₀, u₀⟫_ℂ) 2 μ) (v u : H) :
    MemLp (fun x ↦ ⟪D x v, u⟫_ℂ) 2 μ := by
  have := h.isLocallyFiniteMeasure_of_memLp_inner ENNReal.ofNat_ne_top hv hu hsq
  let ν : Measure Circle := Measure.haarMeasure ⊤
  have := D.circleFactorSet.isMulLeftInvariant_prodMeasure ν μ
    D.continuous_circleFactorSet.measurable (fun _ ↦ MeasurePreserving.id _)
  have := D.isInvInvariant_circleFactorSet μ
  have hi := D.isTopologicallyIrreducible_circleRepresentation_iff.mpr h
  have hU := D.isUnitary_circleRepresentation
  have hp := D.circleFactorSet.measurePreserving_right ν μ
  have hw := hi.mem_squareIntegrableVectors_of_memLp hU hu
    ((D.memLp_inner_circleRepresentation_iff hp v₀ u₀).2 hsq)
  have htop := hi.squareIntegrableVectors_eq_top hU D.continuous_circleRepresentation_apply hv hw
  exact (D.memLp_inner_circleRepresentation_iff hp v u).1
    (ContRepresentation.mem_squareIntegrableVectors.1 (htop ▸ Submodule.mem_top) u)

/-- If a topologically irreducible lift has a square-integrable coefficient of two nonzero vectors,
for a measure invariant under left translation and inversion and positive on nonempty open sets,
then it has a formal degree for that measure. -/
theorem IsTopologicallyIrreducible.exists_hasFormalDegree [μ.IsMulLeftInvariant]
    [μ.IsInvInvariant] [μ.IsOpenPosMeasure] (h : D.IsTopologicallyIrreducible) {v₀ u₀ : H}
    (hv : v₀ ≠ 0) (hu : u₀ ≠ 0) (hsq : MemLp (fun x ↦ ⟪D x v₀, u₀⟫_ℂ) 2 μ) :
    ∃ d, D.HasFormalDegree μ d := by
  have := h.isLocallyFiniteMeasure_of_memLp_inner ENNReal.ofNat_ne_top hv hu hsq
  have : μ.IsHaarMeasure := {}
  have := D.isHaarMeasure_circleFactorSet μ
  have := D.isInvInvariant_circleFactorSet μ
  have hi := D.isTopologicallyIrreducible_circleRepresentation_iff.mpr h
  have hc := D.continuous_circleRepresentation_apply
  have hp := D.circleFactorSet.measurePreserving_right (Measure.haarMeasure ⊤) μ
  obtain ⟨d, hd⟩ := hi.exists_hasFormalDegree D.isUnitary_circleRepresentation hc hv fun v ↦
    (((hc v).inner continuous_const).aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top).1
      ((D.memLp_inner_circleRepresentation_iff hp v v₀).2 (h.memLp_inner_of_memLp hv hu hsq v v₀))
  exact ⟨d, (D.hasFormalDegree_circleRepresentation_iff hp).mp hd⟩

/-- If a topologically irreducible lift has a square-integrable coefficient of two nonzero vectors,
for a measure invariant under left translation and inversion and positive on nonempty open sets,
then it has exactly one formal degree for that measure. -/
theorem IsTopologicallyIrreducible.existsUnique_hasFormalDegree [μ.IsMulLeftInvariant]
    [μ.IsInvInvariant] [μ.IsOpenPosMeasure] (h : D.IsTopologicallyIrreducible) {v₀ u₀ : H}
    (hv : v₀ ≠ 0) (hu : u₀ ≠ 0) (hsq : MemLp (fun x ↦ ⟪D x v₀, u₀⟫_ℂ) 2 μ) :
    ∃! d, D.HasFormalDegree μ d := by
  have := h.nontrivial
  obtain ⟨d, hd⟩ := h.exists_hasFormalDegree hv hu hsq
  exact ⟨d, hd, fun _ hd' ↦ hd'.unique hd⟩

/-- For Haar probability, in particular on a compact group, a topologically irreducible lift acts on
a finite-dimensional space, and its dimension is a formal degree. -/
theorem IsTopologicallyIrreducible.finiteDimensional_and_hasFormalDegree_finrank
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (h : D.IsTopologicallyIrreducible) :
    FiniteDimensional ℂ H ∧ D.HasFormalDegree μ (Module.finrank ℂ H) := by
  have := h.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  obtain ⟨_, hd⟩ := h.exists_hasFormalDegree hv hv (D.memLp_inner_of_isFiniteMeasure μ v v)
  obtain ⟨hfin, rfl⟩ := hd.finiteDimensional_and_eq_finrank
  exact ⟨hfin, hd⟩

end Existence

end TauCeti.ProjectiveUnitaryLift
