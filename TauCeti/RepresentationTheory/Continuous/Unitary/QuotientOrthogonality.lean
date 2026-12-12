/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.RankOne
import TauCeti.RepresentationTheory.Continuous.Schur
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Coordinate orthogonality for equivariant functions on an orbit space

A square-integrable vector-valued function equivariant for an irreducible unitary representation
has scalar second moment. This still holds for a quotient integral when the function transforms
by a phase along the orbits: its rank-one operator descends to the orbit space even though the
function itself need not. The trace of the second moment fixes the scalar. In particular, if the
integrated squared norm is the dimension, the coordinates in an orthonormal basis have identity
Gram matrix. If it is at most the dimension, the second moment is a scalar in `[0, 1]` times the
identity, and testing against a fixed vector is a contraction. This covers a cutoff equivariant
for the same representation with no greater squared norm.

This is the Schur lemma argument used for cut and uncut Bessel functions in
`New/Spanning/Bessel/Orthonormality.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/Orthonormality.lean
-/

public section

open MeasureTheory InnerProductSpace TauCeti
open scoped InnerProductSpace ComplexConjugate

namespace ContRepresentation.IsUnitary

variable {H K X V : Type*} [Group H] [Group K] [MeasurableSpace H] [MeasurableSpace X]
  [MeasurableInv H] [MulAction H X] [MeasurableSMul₂ H X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {ν : Measure H} [SFinite ν] [ν.IsInvInvariant] {μ : Measure X} [SFinite μ]
  [SMulInvariantMeasure H X μ] [HasOrbitCutoff ν X]
  {π : ContRepresentation ℂ K V} (hπ : π.IsUnitary)
  (hirr : π.toRepresentation.IsIrreducible)
  {σ : K → H → H} {T : K → X → X} {χ : H → Circle} {W : X → V}
  (hσ : ∀ k, MeasurePreserving (σ k) ν ν) (hT : ∀ k, MeasurePreserving (T k) μ μ)
  (hcompat : ∀ k h x, T k (h • x) = σ k h • T k x)
  (hphase : ∀ h x, W (h • x) = (χ h : ℂ) • W x)
  (hcov : ∀ k x, W (T k x) = π k (W x))
  (hW : StronglyMeasurable W) (hL2 : Integrable (fun x ↦ ‖W x‖ ^ 2) (ν.cutoffMeasure μ))

include hπ hirr hσ hT hcompat hphase hcov hW in
/-- The quotient second-moment operator is scalar for an equivariant function of irreducible
unitary type. The transformations `T k` may act nontrivially on the orbit group via `σ k`. -/
theorem integral_rankOne_cutoffMeasure_eq_smul_id :
    (∫ x, rankOne ℂ (W x) (W x) ∂ν.cutoffMeasure μ) =
      ((↑(∫ x, ‖W x‖ ^ 2 ∂ν.cutoffMeasure μ) : ℂ) / Module.finrank ℂ V) •
        ContinuousLinearMap.id ℂ V := by
  let F (x : X) := rankOne ℂ (W x) (W x)
  let _ : MeasurableSpace (V →L[ℂ] V) := borel _
  let _ : BorelSpace (V →L[ℂ] V) := ⟨rfl⟩
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have hFs : StronglyMeasurable F :=
    (continuous_id.rankOne continuous_id).comp_stronglyMeasurable hW
  have hiff := (hW.aestronglyMeasurable (μ := ν.cutoffMeasure μ)).integrable_rankOne_self_iff
    (𝕜 := ℂ)
  by_cases hn : ¬ Integrable F (ν.cutoffMeasure μ)
  · simpa only [integral_undef (mt hiff.mpr hn), Complex.ofReal_zero, zero_div, zero_smul] using
      integral_undef hn
  have hFi := not_not.mp hn
  have hFinv (h : H) (x : X) : F (h • x) = F x := by
    have hz : conj (χ h : ℂ) * (χ h : ℂ) = 1 := by
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    ext v
    simp only [F, hphase, rankOne_apply, inner_smul_left, smul_smul, mul_right_comm _ _ (χ h : ℂ),
      hz, one_mul]
  let A : ContIntertwiningMap π π :=
    { toContinuousLinearMap := ∫ x, F x ∂ν.cutoffMeasure μ
      isIntertwining' k := by
        ext v
        -- The normalizing transformation preserves the law of the orbit-invariant operator.
        have hd := identDistrib_cutoffMeasure_comp (hσ k) (hT k) (hcompat k) hFs.measurable hFinv
        have ht := congrArg (fun L : V →L[ℂ] V ↦ L (π k v)) hd.integral_eq.symm
        have hFt : Integrable (F ∘ T k) (ν.cutoffMeasure μ) := hd.integrable_iff.2 hFi
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.integral_apply hFi]
        rw [← (π k).integral_comp_comm (hFi.apply_continuousLinearMap v)]
        simp only [ContinuousLinearMap.integral_apply hFi, ContinuousLinearMap.integral_apply hFt]
          at ht
        simpa only [F, Function.comp_apply, hcov, rankOne_apply, hπ.inner_map_map, map_smul]
          using ht }
  have htrace : traceCLM ℂ V (∫ x, F x ∂ν.cutoffMeasure μ) =
      ↑(∫ x, ‖W x‖ ^ 2 ∂ν.cutoffMeasure μ) := by
    rw [← (traceCLM ℂ V).integral_comp_comm hFi, ← integral_complex_ofReal]
    simp [F, traceCLM_apply, trace_rankOne, inner_self_eq_norm_sq_to_K]
  have hA := π.eq_finrank_inv_mul_trace_smul_id_of_isIrreducible
    (Nat.cast_ne_zero.mpr hirr.finrank_pos.ne') hirr A
  simpa only [A, ← traceCLM_apply, htrace, div_eq_mul_inv, mul_comm] using hA

include hπ hirr hσ hT hcompat hphase hcov hW in
/-- If the total squared norm is at most the dimension, the quotient second-moment operator is `c`
times the identity for some `c ∈ [0, 1]`. No integrability is assumed: if `‖W‖²` is not
integrable, both integrals are `0`, `hle` holds trivially and the conclusion holds with
`c = 0`. -/
theorem exists_integral_rankOne_cutoffMeasure_eq_smul_id
    (hle : (∫ x, ‖W x‖ ^ 2 ∂ν.cutoffMeasure μ) ≤ Module.finrank ℂ V) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1,
      (∫ x, rankOne ℂ (W x) (W x) ∂ν.cutoffMeasure μ) = (c : ℂ) • ContinuousLinearMap.id ℂ V := by
  refine ⟨(∫ x, ‖W x‖ ^ 2 ∂ν.cutoffMeasure μ) / Module.finrank ℂ V,
    ⟨by positivity, div_le_one_of_le₀ hle (Nat.cast_nonneg _)⟩, ?_⟩
  rw [hπ.integral_rankOne_cutoffMeasure_eq_smul_id hirr hσ hT hcompat hphase hcov hW,
    Complex.ofReal_div, Complex.ofReal_natCast]

include hπ hirr hσ hT hcompat hphase hcov hW hL2 in
/-- The quotient Gram pairing in two test directions is their inner product times the mean
squared norm per coordinate. -/
theorem integral_inner_mul_inner_cutoffMeasure (v w : V) :
    (∫ x, ⟪v, W x⟫_ℂ * ⟪W x, w⟫_ℂ ∂ν.cutoffMeasure μ) =
      ((↑(∫ x, ‖W x‖ ^ 2 ∂ν.cutoffMeasure μ) : ℂ) / Module.finrank ℂ V) * ⟪v, w⟫_ℂ := by
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have hF := (hW.aestronglyMeasurable.integrable_rankOne_self_iff (𝕜 := ℂ)).mpr hL2
  calc
    _ = ∫ x, innerSL ℂ v (rankOne ℂ (W x) (W x) w) ∂ν.cutoffMeasure μ := by
      simp only [innerSL_apply_apply, rankOne_apply, inner_smul_right, mul_comm]
    _ = _ := by
      rw [(innerSL ℂ v).integral_comp_comm (hF.apply_continuousLinearMap w),
        ← ContinuousLinearMap.integral_apply hF,
        hπ.integral_rankOne_cutoffMeasure_eq_smul_id hirr hσ hT hcompat hphase hcov hW]
      simp

include hπ hirr hσ hT hcompat hphase hcov hW hL2 in
/-- If the total squared norm is at most the dimension, testing the vector-valued function
against a fixed vector is an `L²` contraction. This applies to cut Bessel functions. -/
theorem integral_norm_inner_sq_cutoffMeasure_le (v : V)
    (hle : (∫ x, ‖W x‖ ^ 2 ∂ν.cutoffMeasure μ) ≤ Module.finrank ℂ V) :
    (∫ x, ‖⟪v, W x⟫_ℂ‖ ^ 2 ∂ν.cutoffMeasure μ) ≤ ‖v‖ ^ 2 := by
  have heq := hπ.integral_inner_mul_inner_cutoffMeasure hirr hσ hT hcompat hphase hcov hW hL2 v v
  have hprod (x : X) : ⟪v, W x⟫_ℂ * ⟪W x, v⟫_ℂ = (↑(‖⟪v, W x⟫_ℂ‖ ^ 2) : ℂ) := by
    rw [← inner_conj_symm (W x) v, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hself : ⟪v, v⟫_ℂ = (↑(‖v‖ ^ 2) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  simp only [hprod, integral_complex_ofReal, hself] at heq
  have hreal : (∫ x, ‖⟪v, W x⟫_ℂ‖ ^ 2 ∂ν.cutoffMeasure μ) =
      ((∫ x, ‖W x‖ ^ 2 ∂ν.cutoffMeasure μ) / Module.finrank ℂ V) * ‖v‖ ^ 2 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast] using heq
  rw [hreal]
  exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one (Nat.cast_pos.mpr hirr.finrank_pos)).2 hle)

include hπ hirr hσ hT hcompat hphase hcov hW in
/-- The normalized quotient Gram matrix in any orthonormal basis is the identity. -/
theorem integral_inner_basis_mul_inner_eq_ite_cutoffMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ V) (i j : ι)
    (hnorm : (∫ x, ‖W x‖ ^ 2 ∂ν.cutoffMeasure μ) = Module.finrank ℂ V) :
    (∫ x, ⟪b i, W x⟫_ℂ * ⟪W x, b j⟫_ℂ ∂ν.cutoffMeasure μ) = if i = j then 1 else 0 := by
  have hd : (Module.finrank ℂ V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hirr.finrank_pos.ne'
  have hL2' : Integrable (fun x ↦ ‖W x‖ ^ 2) (ν.cutoffMeasure μ) := by
    by_contra hn
    exact hd (hnorm.symm.trans (integral_undef hn))
  rw [hπ.integral_inner_mul_inner_cutoffMeasure hirr hσ hT hcompat hphase hcov hW hL2', hnorm,
    Complex.ofReal_natCast, div_self (Nat.cast_ne_zero.mpr hirr.finrank_pos.ne'), one_mul,
    b.inner_eq_ite]

end ContRepresentation.IsUnitary
