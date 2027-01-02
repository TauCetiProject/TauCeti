/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Unitary
public import TauCeti.RepresentationTheory.Continuous.Unitary.FormalDegree
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Moyal normalization of projective unitary lifts

A lift has Moyal normalization for a measure if the squared norm of each matrix
coefficient integrates to the product of the squared vector norms. We use the
nonnegative integral so that finiteness is part of the identity. The coefficient
`⟪D x v, u⟫` is linear in the signal `u` and conjugate-linear in the window `v`.

Rephasing preserves this normalization. On a nonzero space the normalization
determines the scale of Haar measure. For genuine unitary representations it
amounts to formal degree one. Compare Fulsche–Galke, *Quantum harmonic analysis
on locally compact abelian groups*, Theorem 2.2, for the abelian case.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti.ProjectiveUnitaryLift

variable {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : ProjectiveUnitaryLift G H} {μ ν : Measure G}

/-- Moyal normalization for a prescribed measure. -/
def Moyal (D : ProjectiveUnitaryLift G H) (μ : Measure G) : Prop :=
  ∀ v u : H, (∫⁻ x, ‖⟪D x v, u⟫_ℂ‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (‖v‖ ^ 2 * ‖u‖ ^ 2)

/-- Moyal normalization is the nonnegative integral identity for all pairs of vectors. -/
theorem moyal_iff_lintegral_enorm_inner_sq :
    D.Moyal μ ↔ ∀ v u : H, (∫⁻ x, ‖⟪D x v, u⟫_ℂ‖ₑ ^ 2 ∂μ) =
      ENNReal.ofReal (‖v‖ ^ 2 * ‖u‖ ^ 2) :=
  Iff.rfl

/-- A normalized coefficient is square integrable. -/
theorem Moyal.memLp_inner [OpensMeasurableSpace G] (h : D.Moyal μ) (v u : H) :
    MemLp (fun x ↦ ⟪D x v, u⟫_ℂ) 2 μ := by
  have hm : Continuous (fun x ↦ ⟪D x v, u⟫_ℂ) :=
    (D.continuous_apply v).inner continuous_const
  rw [hm.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top, h v u]
  exact ENNReal.ofReal_lt_top

/-- The energy identity as a real integral. -/
theorem Moyal.integral_norm_inner_sq [OpensMeasurableSpace G] (h : D.Moyal μ) (v u : H) :
    (∫ x, ‖⟪D x v, u⟫_ℂ‖ ^ 2 ∂μ) = ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
  have hm := h.memLp_inner v u
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).mp
  rw [← hi.lintegral_enorm_pow_eq_ofReal_integral, h v u]

/-- The energy identity with explicit square integrability characterizes Moyal normalization. -/
theorem moyal_iff [OpensMeasurableSpace G] :
    D.Moyal μ ↔ ∀ v u : H, MemLp (fun x ↦ ⟪D x v, u⟫_ℂ) 2 μ ∧
      (∫ x, ‖⟪D x v, u⟫_ℂ‖ ^ 2 ∂μ) = ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
  refine ⟨fun h v u ↦ ⟨h.memLp_inner v u, h.integral_norm_inner_sq v u⟩, ?_⟩
  intro h v u
  obtain ⟨hm, he⟩ := h v u
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  rw [hi.lintegral_enorm_pow_eq_ofReal_integral, he]

/-- Rephasing by a continuous normalized phase preserves and reflects Moyal normalization
for the same measure. -/
@[simp]
theorem moyal_rephase_iff [ContinuousMul G] (c : G → Circle) (hc : Continuous c)
    (hc₁ : c 1 = 1) : (D.rephase c hc hc₁).Moyal μ ↔ D.Moyal μ := by
  simp only [Moyal, rephase_apply, StrongUnitary.circle_smul_apply, inner_smul_left,
    ← ofReal_norm, norm_mul, RCLike.norm_conj, Circle.norm_coe, one_mul]

/-- On a nonzero space at most one regular left-invariant measure is Moyal. -/
theorem Moyal.measure_eq [Nontrivial H] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [BorelSpace G] [μ.IsMulLeftInvariant] [μ.Regular] [ν.IsMulLeftInvariant] [ν.Regular]
    (h : D.Moyal μ) (h' : D.Moyal ν) : μ = ν := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hpos : 0 < ‖v‖ ^ 2 * ‖v‖ ^ 2 := by positivity
  have : NeZero μ := ⟨by
    rintro rfl
    simpa [hpos.ne] using h.integral_norm_inner_sq v v⟩
  have : μ.IsHaarMeasure := {}
  have he := h'.integral_norm_inner_sq v v
  have hν := Measure.isMulLeftInvariant_eq_smul_of_regular ν μ
  rw [hν, integral_smul_nnreal_measure, h.integral_norm_inner_sq, NNReal.smul_def,
    smul_eq_mul] at he
  have hc : Measure.haarScalarFactor ν μ = 1 :=
    NNReal.eq <| (mul_right_cancel₀ hpos.ne' (he.trans (one_mul _).symm))
  rw [hc, one_smul] at hν
  exact hν.symm

end TauCeti.ProjectiveUnitaryLift

namespace ContRepresentation

open TauCeti

variable {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {μ : Measure G}

/-- A genuine lift is Moyal precisely at formal degree one. -/
@[simp]
theorem moyal_ofContRepresentation_iff (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : ∀ v, Continuous fun x ↦ π x v) :
    (ProjectiveUnitaryLift.ofContRepresentation π hπ hcont).Moyal μ ↔ π.HasFormalDegree μ 1 := by
  simp only [ProjectiveUnitaryLift.Moyal, ProjectiveUnitaryLift.ofContRepresentation_apply]
  exact ⟨fun h ↦ ⟨one_pos, fun v u ↦ by simpa using h v u⟩,
    fun h v u ↦ by simpa using h.lintegral_enorm_inner_sq v u⟩

end ContRepresentation
