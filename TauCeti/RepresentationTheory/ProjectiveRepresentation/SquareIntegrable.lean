/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.GroupExtension.FactorSet
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.CircleExtension
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.FormalDegree.Basic
import TauCeti.Analysis.Normed.Group.NormSqProduct
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Orthogonality
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.SquareIntegral
import TauCeti.RepresentationTheory.ProjectiveRepresentation.Coefficient
import TauCeti.RepresentationTheory.ProjectiveRepresentation.FormalDegree.Dimension

/-!
# Square integrability of projective unitary lifts

The circle extension turns a projective unitary lift `D` of `G` into an ordinary unitary
representation, and the coefficient at `(z, x)` gains the factor `conj z`. So a measure on the
extension that projects to a measure `μ` on `G` gives the same squared coefficient integrals, the
same `Lᵖ` conditions and the same paired products as `μ`. By `FactorSet.measurePreserving_right`
this applies to the product of Haar probability on the circle with an s-finite `μ`, which transfers
square integrability and formal degrees between `D` and its circle representation. Schur
orthogonality for a lift with a given formal degree follows by transfer along the canonical
section. It needs neither irreducibility nor invariance of `μ`.

Existence is proved on `G` itself. Let `D` be topologically irreducible and `μ` invariant under left
translation. Then `a ↦ ∫ ‖⟪D x v, a⟫‖² ∂μ` is invariant under every `D y`, and Schur's lemma for
invariant square integrals makes it a multiple of `‖a‖²` as soon as it is finite at one nonzero
vector. If `μ` is also invariant under inversion, the integral is symmetric in `v` and `a`. Hence
one square-integrable coefficient of two nonzero vectors makes every coefficient square integrable.
If moreover `μ` is positive on nonempty open sets, there is exactly one formal degree. This covers
regular Haar measure on a unimodular locally compact group. For a left-invariant probability measure
that is positive on nonempty open sets, the space is finite-dimensional and the degree is its
dimension, without a hypothesis on inversion.

Compare P. Aniello, *Square integrable projective representations and square integrable
representations modulo a relatively central subgroup (I)*, arXiv:quant-ph/0302200v3,
(15)–(17) and Theorem 2, pp. 7–9. In his convention the multiplier is `conj m`
and the circle coordinate is `z⁻¹`.
-/

public section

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

variable [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G] {μ : Measure G}

variable {D}

/-- Let `D` be topologically irreducible and `μ` left invariant. If the squared coefficient of `v`
and some nonzero vector `a₀` has finite integral, then the integral of the squared coefficient of
`v` and `a` is a constant multiple of `‖a‖ ^ 2`. -/
theorem IsTopologicallyIrreducible.exists_lintegral_enorm_inner_sq_eq [μ.IsMulLeftInvariant]
    (h : D.IsTopologicallyIrreducible) {v a₀ : H} (ha₀ : a₀ ≠ 0)
    (hfin : ∫⁻ x, ‖⟪D x v, a₀⟫_ℂ‖ₑ ^ 2 ∂μ < ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ∫⁻ x, ‖⟪D x v, a⟫_ℂ‖ₑ ^ 2 ∂μ = ENNReal.ofReal (C * ‖a‖ ^ 2) := by
  have hc := D.continuous_apply v
  refine (D.isTopologicallyIrreducible_circleRepresentation_iff.mpr h)
    |>.exists_lintegral_enorm_inner_sq_eq_of_lt_top D.isUnitary_circleRepresentation
    (fun a b ↦ ((continuous_const.inner hc).mul
      (hc.inner continuous_const)).aestronglyMeasurable) (fun g a ↦ ?_) ha₀ hfin
  rw [← D.lintegral_enorm_inner_map_right_sq g.right v a]
  refine lintegral_congr fun x ↦ ?_
  rw [circleRepresentation_apply, inner_smul_right, ← ofReal_norm, ← ofReal_norm, norm_mul,
    Circle.norm_coe, one_mul]

section Unimodular

variable [MeasurableInv G] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]

/-- If a topologically irreducible lift has a square-integrable coefficient of two nonzero vectors,
for a measure invariant under left translation and inversion, then the integral of the squared
coefficient of `v` and `u` is a constant multiple of `‖v‖ ^ 2 * ‖u‖ ^ 2`. -/
theorem IsTopologicallyIrreducible.exists_lintegral_enorm_inner_sq_eq_mul
    (h : D.IsTopologicallyIrreducible) {v₀ u₀ : H} (hv : v₀ ≠ 0) (hu : u₀ ≠ 0)
    (hsq : MemLp (fun x ↦ ⟪D x v₀, u₀⟫_ℂ) 2 μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v u, ∫⁻ x, ‖⟪D x v, u⟫_ℂ‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal (C * ‖v‖ ^ 2 * ‖u‖ ^ 2) := by
  obtain ⟨C₀, h₀, hC₀⟩ := h.exists_lintegral_enorm_inner_sq_eq hu
    (hsq.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.1 hsq)
  refine ⟨C₀ / ‖v₀‖ ^ 2, by positivity, fun v ↦ ?_⟩
  have hs := D.lintegral_enorm_inner_sq_comm (μ := μ) v v₀
  obtain ⟨C, -, hC⟩ := h.exists_lintegral_enorm_inner_sq_eq (μ := μ) (v := v) hv
    (by rw [hs, hC₀]; exact ENNReal.ofReal_lt_top)
  exact eq_ofReal_mul_norm_sq_mul_norm_sq (F := fun v u ↦ ∫⁻ x, ‖⟪D x v, u⟫_ℂ‖ₑ ^ 2 ∂μ)
    (norm_ne_zero_iff.2 hv) hs hC₀ hC

/-- **One-coefficient criterion.** If a topologically irreducible lift has a square-integrable
coefficient of two nonzero vectors, for a measure invariant under left translation and inversion,
then all its coefficients are square integrable. -/
theorem IsTopologicallyIrreducible.memLp_inner_of_memLp (h : D.IsTopologicallyIrreducible)
    {v₀ u₀ : H} (hv : v₀ ≠ 0) (hu : u₀ ≠ 0) (hsq : MemLp (fun x ↦ ⟪D x v₀, u₀⟫_ℂ) 2 μ)
    (v u : H) : MemLp (fun x ↦ ⟪D x v, u⟫_ℂ) 2 μ := by
  obtain ⟨C, -, hC⟩ := h.exists_lintegral_enorm_inner_sq_eq_mul hv hu hsq
  have hc : Continuous fun x ↦ ⟪D x v, u⟫_ℂ := (D.continuous_apply v).inner continuous_const
  rw [hc.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top, hC]
  exact ENNReal.ofReal_lt_top

variable [μ.IsOpenPosMeasure]

/-- If a topologically irreducible lift has a square-integrable coefficient of two nonzero vectors,
for a measure invariant under left translation and inversion and positive on nonempty open sets,
then it has a formal degree for that measure. -/
theorem IsTopologicallyIrreducible.exists_hasFormalDegree (h : D.IsTopologicallyIrreducible)
    {v₀ u₀ : H} (hv : v₀ ≠ 0) (hu : u₀ ≠ 0) (hsq : MemLp (fun x ↦ ⟪D x v₀, u₀⟫_ℂ) 2 μ) :
    ∃ d, D.HasFormalDegree μ d := by
  obtain ⟨C, hC₀, hC⟩ := h.exists_lintegral_enorm_inner_sq_eq_mul hv hu hsq
  have hpos : 0 < C := by
    refine hC₀.lt_of_ne ?_
    rintro rfl
    simpa [hC] using D.lintegral_enorm_inner_sq_pos (μ := μ) (inner_self_ne_zero.2 hv)
  exact ⟨C⁻¹, inv_pos.2 hpos, fun v u ↦ by rw [hC, div_inv_eq_mul, mul_comm _ C, mul_assoc]⟩

/-- If a topologically irreducible lift has a square-integrable coefficient of two nonzero vectors,
for a measure invariant under left translation and inversion and positive on nonempty open sets,
then it has exactly one formal degree for that measure. -/
theorem IsTopologicallyIrreducible.existsUnique_hasFormalDegree (h : D.IsTopologicallyIrreducible)
    {v₀ u₀ : H} (hv : v₀ ≠ 0) (hu : u₀ ≠ 0) (hsq : MemLp (fun x ↦ ⟪D x v₀, u₀⟫_ℂ) 2 μ) :
    ∃! d, D.HasFormalDegree μ d := by
  have := h.nontrivial
  obtain ⟨d, hd⟩ := h.exists_hasFormalDegree hv hu hsq
  exact ⟨d, hd, fun _ hd' ↦ hd'.unique hd⟩

end Unimodular

/-- For a left-invariant probability measure that is positive on nonempty open sets, for example
Haar probability on a compact group, a topologically irreducible lift acts on a finite-dimensional
space, and its dimension is a formal degree. -/
theorem IsTopologicallyIrreducible.finiteDimensional_and_hasFormalDegree_finrank
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [IsProbabilityMeasure μ]
    (h : D.IsTopologicallyIrreducible) :
    FiniteDimensional ℂ H ∧ D.HasFormalDegree μ (Module.finrank ℂ H) := by
  have key {v : H} (hv : v ≠ 0) :
      ∃ C : ℝ, 0 < C ∧ ∀ a, ∫⁻ x, ‖⟪D x v, a⟫_ℂ‖ₑ ^ 2 ∂μ = ENNReal.ofReal (C * ‖a‖ ^ 2) := by
    have hsq := D.memLp_inner_of_isFiniteMeasure (p := 2) μ v v
    obtain ⟨C, hC₀, hC⟩ := h.exists_lintegral_enorm_inner_sq_eq hv
      (hsq.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.1 hsq)
    refine ⟨C, hC₀.lt_of_ne ?_, hC⟩
    rintro rfl
    simpa [hC] using D.lintegral_enorm_inner_sq_pos (μ := μ) (inner_self_ne_zero.2 hv)
  have := h.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  obtain ⟨C₀, hC₀, h₀⟩ := key hv₀
  have hfin := (finiteDimensional_and_finrank_mul_eq hC₀ h₀).1
  have hn : 0 < (Module.finrank ℂ H : ℝ) := Nat.cast_pos.2 Module.finrank_pos
  refine ⟨hfin, hn, fun v u ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  obtain ⟨C, hC₀, hC⟩ := key hv
  rw [hC, ← (finiteDimensional_and_finrank_mul_eq hC₀ hC).2, mul_assoc,
    mul_div_cancel_left₀ _ hn.ne']

end Existence

end TauCeti.ProjectiveUnitaryLift
