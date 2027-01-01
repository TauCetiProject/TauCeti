/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.MeasureTheory.GroupExtension.FactorSet
public import TauCeti.MeasureTheory.Measure.Haar.Basic
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.FormalDegree.Dimension
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import TauCeti.RepresentationTheory.Continuous.Unitary.AdmissibleWindows
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Orthogonality

/-!
# Square integrability of projective unitary lifts

A strongly continuous projective lift `D` with continuous multiplier `m` becomes an ordinary
unitary representation of the circle extension with product
`(z,x) (w,y) = (z w m(x,y), xy)`. The coefficient of `(z,x)` gains the factor `conj z`.
Any measure on the extension projecting to the original measure preserves squared
coefficient integrals and the paired products in Schur orthogonality. We use product
Haar measure for existence and the canonical section for a supplied degree.
For coordinates, use `open scoped TauCeti.ProjectiveUnitaryLift.CircleExtension`.

For a topologically irreducible lift over a second-countable unimodular locally compact
group, one square-integrable coefficient of two nonzero vectors gives a unique formal
degree. Every coefficient is then square integrable. The mixed identity for a supplied
degree needs neither irreducibility nor Haar measure.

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

namespace CircleExtension

/-- Trivial circle action for the central extension. Restricting this instance to the
circle target leaves the ordinary action of circle scalars on unitaries intact. -/
scoped instance : MulDistribMulAction G Circle := trivialMulDistribMulAction G Circle

end CircleExtension

open scoped CircleExtension

/-- The normalized factor set of a lift for the trivial action on the circle. -/
def circleFactorSet : FactorSet G Circle where
  toFun := Function.uncurry D.multiplier
  isMulCocycle₂' x y z := by
    simp only [Function.uncurry_apply_pair, trivialMulDistribMulAction_smul]
    exact D.multiplier_mul_mul x y z
  map_one_one' := D.multiplier_one_left 1

@[simp]
theorem circleFactorSet_apply (x y : G) :
    D.circleFactorSet (x, y) = D.multiplier x y := (rfl)

@[fun_prop]
theorem continuous_circleFactorSet : Continuous ⇑D.circleFactorSet :=
  D.continuous_multiplier

/-- The central circle extension, with the trivial action supplied by the lift's factor set. -/
abbrev CircleExtension := D.circleFactorSet.Extension

instance [IsTopologicalGroup G] : IsTopologicalGroup D.CircleExtension :=
  have : ContinuousSMul G Circle := ⟨continuous_snd⟩
  FactorSet.Extension.isTopologicalGroup D.continuous_circleFactorSet

/-- The genuine homomorphism on the circle extension, given by `(z,x) ↦ z • D x`. -/
def circleExtensionHom : D.CircleExtension →ₜ* StrongUnitary ℂ H where
  toFun x := x.left • D x.right
  map_one' := by simp
  map_mul' x y := by
    apply StrongUnitary.ext
    intro v
    simp only [FactorSet.Extension.mul_left, FactorSet.Extension.mul_right,
      trivialMulDistribMulAction_smul, circleFactorSet_apply, StrongUnitary.mul_apply,
      StrongUnitary.circle_smul_apply, mul_smul]
    rw [← StrongUnitary.toCLM_apply (D x.right), map_smul, StrongUnitary.toCLM_apply,
      D.apply_apply]
  continuous_toFun := by
    apply StrongUnitary.continuous_iff_forall_continuous.mpr
    intro v
    simp only [StrongUnitary.circle_smul_apply]
    have hc : Continuous fun x : D.CircleExtension ↦ (x.left : ℂ) :=
      continuous_subtypeVal.comp (FactorSet.Extension.continuous_left
        (α := D.circleFactorSet))
    exact hc.smul ((D.continuous_apply v).comp FactorSet.Extension.continuous_right)

@[simp]
theorem circleExtensionHom_apply (x : D.CircleExtension) :
    D.circleExtensionHom x = x.left • D x.right := (rfl)

/-- The ordinary unitary representation on the central extension of the base group. -/
def circleRepresentation : ContRepresentation ℂ D.CircleExtension H :=
  StrongUnitary.toContRepresentation D.circleExtensionHom.toMonoidHom

@[simp]
theorem circleRepresentation_apply (x : D.CircleExtension) (v : H) :
    D.circleRepresentation x v = (x.left : ℂ) • D x.right v := by
  rw [circleRepresentation, StrongUnitary.toContRepresentation_apply_apply]
  exact StrongUnitary.circle_smul_apply _ _ _

theorem isUnitary_circleRepresentation : D.circleRepresentation.IsUnitary :=
  StrongUnitary.isUnitary_toContRepresentation _

@[fun_prop]
theorem continuous_circleRepresentation_apply (v : H) :
    Continuous fun x => D.circleRepresentation x v := by
  simp only [circleRepresentation, StrongUnitary.toContRepresentation_apply_apply]
  exact StrongUnitary.continuous_iff_forall_continuous.mp D.circleExtensionHom.continuous v

/-- Passing to the central extension preserves and reflects irreducibility. -/
@[simp]
theorem isTopologicallyIrreducible_circleRepresentation_iff :
    D.circleRepresentation.IsTopologicallyIrreducible ↔ D.IsTopologicallyIrreducible := by
  rw [ContRepresentation.isTopologicallyIrreducible_iff_forall_closed_invariant,
    isTopologicallyIrreducible_iff]
  refine and_congr_right fun _ => forall₂_congr fun V _ => imp_congr_left ⟨?_, ?_⟩
  · intro h x v hv
    simpa using h ⟨1, x⟩ v hv
  · intro h x v hv
    rw [circleRepresentation_apply]
    exact V.smul_mem _ (h _ v hv)

variable {D} in
/-- The dense span of an orbit on the circle extension gives separability of the space. -/
theorem IsTopologicallyIrreducible.separableSpace [TopologicalSpace.SeparableSpace G]
    (h : D.IsTopologicallyIrreducible) : TopologicalSpace.SeparableSpace H := by
  have := h.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have e := (FactorSet.Extension.homeomorphProd D.circleFactorSet).symm
  have : TopologicalSpace.SeparableSpace D.CircleExtension :=
    e.surjective.denseRange.separableSpace e.continuous
  have hd := (D.isTopologicallyIrreducible_circleRepresentation_iff.mpr h).dense_span hv
  apply hd.isSeparable_iff.mp
  exact (TopologicalSpace.isSeparable_range (D.continuous_circleRepresentation_apply v)).span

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

/-- The square-integrability test for a pair of vectors is unchanged by lifting. -/
theorem memLp_inner_circleRepresentation_iff
    (hp : MeasurePreserving FactorSet.Extension.right ρ μ) (v u : H) :
    MemLp (fun x ↦ ⟪D.circleRepresentation x v, u⟫_ℂ) 2 ρ ↔
      MemLp (fun x ↦ ⟪D x v, u⟫_ℂ) 2 μ := by
  have hl : Continuous fun x ↦ ⟪D.circleRepresentation x v, u⟫_ℂ :=
    (D.continuous_circleRepresentation_apply v).inner continuous_const
  have hb : Continuous fun x ↦ ⟪D x v, u⟫_ℂ := (D.continuous_apply v).inner continuous_const
  rw [hl.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top,
    hb.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top,
    D.lintegral_enorm_inner_circleRepresentation_sq hp]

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

/-- In a paired product the two circle phases cancel before integration. -/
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

variable [MeasurableSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [SecondCountableTopology G] (μ : Measure G) [μ.IsHaarMeasure] [SFinite μ]

/-- The product of Haar probability on the circle with base Haar measure is a Haar measure. -/
theorem isHaarMeasure_circleFactorSet :
    (D.circleFactorSet.prodMeasure (Measure.haarMeasure ⊤) μ).IsHaarMeasure := by
  apply FactorSet.isHaarMeasure_prodMeasure _ _ _ D.continuous_circleFactorSet.measurable
  exact fun _ ↦ MeasurePreserving.id _

/-- Unimodularity passes to the circle extension. -/
theorem isInvInvariant_circleFactorSet [μ.IsInvInvariant] :
    (D.circleFactorSet.prodMeasure (Measure.haarMeasure ⊤) μ).IsInvInvariant := by
  have := D.isHaarMeasure_circleFactorSet μ
  have := Measure.isMulRightInvariant_of_isInvInvariant μ
  have := D.circleFactorSet.isMulRightInvariant_prodMeasure
    (Measure.haarMeasure ⊤) μ D.continuous_circleFactorSet.measurable
    (fun _ ↦ measurable_const)
  have := ((D.circleFactorSet.measurePreserving_measurableEquivProd
    (Measure.haarMeasure ⊤) μ).symm _).sfinite
  exact Measure.isInvInvariant_of_isMulRightInvariant _

variable {D μ}

/-- **One-coefficient criterion** for an irreducible lift over a unimodular group.
The nonzero window gives all signals by irreducibility. Inversion then exchanges
the fixed and varying slots in the squared coefficient integrals. -/
theorem IsTopologicallyIrreducible.exists_hasFormalDegree [μ.IsInvInvariant]
    (h : D.IsTopologicallyIrreducible) {v₀ u₀ : H} (hv : v₀ ≠ 0) (hu : u₀ ≠ 0)
    (hsq : MemLp (fun x ↦ ⟪D x v₀, u₀⟫_ℂ) 2 μ) : ∃ d, D.HasFormalDegree μ d := by
  let ν : Measure Circle := Measure.haarMeasure ⊤
  have := D.isHaarMeasure_circleFactorSet μ
  have := D.isInvInvariant_circleFactorSet μ
  have hi := D.isTopologicallyIrreducible_circleRepresentation_iff.mpr h
  have hU := D.isUnitary_circleRepresentation
  have hc := D.continuous_circleRepresentation_apply
  have hp := D.circleFactorSet.measurePreserving_right ν μ
  have hsq' := (D.memLp_inner_circleRepresentation_iff hp v₀ u₀).2 hsq
  have hw := hi.mem_squareIntegrableVectors_of_memLp hU hu hsq'
  obtain ⟨d, hd⟩ := hi.exists_hasFormalDegree (μ := D.circleFactorSet.prodMeasure ν μ)
    hU hc hv fun v ↦ by
      rw [hU.lintegral_enorm_inner_sq_comm]
      exact (ContRepresentation.mem_squareIntegrableVectors_iff_lintegral_lt_top hc).mp hw v
  exact ⟨d, (D.hasFormalDegree_circleRepresentation_iff hp).mp hd⟩

/-- One nonzero square-integrable pair determines the formal degree uniquely. -/
theorem IsTopologicallyIrreducible.existsUnique_hasFormalDegree [μ.IsInvInvariant]
    (h : D.IsTopologicallyIrreducible) {v₀ u₀ : H} (hv : v₀ ≠ 0) (hu : u₀ ≠ 0)
    (hsq : MemLp (fun x ↦ ⟪D x v₀, u₀⟫_ℂ) 2 μ) : ∃! d, D.HasFormalDegree μ d := by
  have := h.nontrivial
  obtain ⟨d, hd⟩ := h.exists_hasFormalDegree hv hu hsq
  exact ⟨d, hd, fun _ hd' ↦ hd'.unique hd⟩

/-- Every coefficient is square integrable as soon as one nonzero pair is. -/
theorem IsTopologicallyIrreducible.memLp_inner_of_memLp [μ.IsInvInvariant]
    (h : D.IsTopologicallyIrreducible) {v₀ u₀ : H} (hv : v₀ ≠ 0) (hu : u₀ ≠ 0)
    (hsq : MemLp (fun x ↦ ⟪D x v₀, u₀⟫_ℂ) 2 μ) (v u : H) :
    MemLp (fun x ↦ ⟪D x v, u⟫_ℂ) 2 μ := by
  obtain ⟨_, hd⟩ := h.exists_hasFormalDegree hv hu hsq
  exact hd.memLp_inner v u

omit [SFinite μ] in
/-- For Haar probability, in particular on a compact group, the degree is the dimension. -/
theorem IsTopologicallyIrreducible.finiteDimensional_and_hasFormalDegree_finrank
    [IsProbabilityMeasure μ] (h : D.IsTopologicallyIrreducible) :
    FiniteDimensional ℂ H ∧ D.HasFormalDegree μ (Module.finrank ℂ H) := by
  have := h.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  obtain ⟨_, hd⟩ := h.exists_hasFormalDegree hv hv (D.memLp_inner_of_isFiniteMeasure μ v v)
  obtain ⟨hfin, rfl⟩ := hd.finiteDimensional_and_eq_finrank
  exact ⟨hfin, hd⟩

end Existence

end TauCeti.ProjectiveUnitaryLift
