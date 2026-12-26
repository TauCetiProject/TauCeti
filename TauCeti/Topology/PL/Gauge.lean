/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Gauge
public import TauCeti.Topology.PL.FiniteInf
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.ContinuousAffineEquiv

/-!
# Piecewise-linear gauges of convex polyhedra

The Minkowski functional of a convex polyhedral neighbourhood of zero is piecewise linear
on the whole ambient space. The proof normalizes the defining affine inequalities to linear
inequalities with right-hand side one. The gauge is the maximum of zero and the normalized linear
forms.
The statement includes unbounded polyhedra and redundant inequalities.

An arbitrary interior centre is handled by translating the polyhedron and its gauge. These
piecewise-linear radial coordinates supply a step in the polygon boundary extension argument of
[TeichmullerGeometry §0.0a][roadmap].

## Main results

* `TauCeti.IsConvexPolyhedron.isPLOn_gauge` gives the result for a neighbourhood of zero.
* `TauCeti.IsConvexPolyhedron.isPLOn_gauge_preimage_add_sub` allows any interior centre.

## References

* C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*,
  Springer (1972), Chapter 2, Pseudo-Radial Projection.

[roadmap]: https://github.com/TauCetiProject/TauCetiRoadmap/blob/f4e66f83ce6eb43090c3b99d4492ea8cfae08f80/TauCetiRoadmap/TeichmullerGeometry/README.md#L118-L134
-/

public section

noncomputable section

open Set Filter Topology
open scoped Pointwise

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousSMul ℝ E] {P : Set E}

private theorem exists_normalized_halfspaces (hP : IsConvexPolyhedron P)
    (hzero : P ∈ 𝓝 (0 : E)) :
    ∃ n, ∃ L : Fin n → E →L[ℝ] ℝ, P = {x | ∀ i, L i x ≤ 1} := by
  classical
  obtain ⟨n, g, hP⟩ := isConvexPolyhedron_iff.mp hP
  have habs : Absorbent ℝ P := absorbent_nhds_zero hzero
  have hgzero (i : Fin n) : g i 0 ≤ 0 := by
    have := mem_of_mem_nhds hzero
    rw [hP] at this
    exact this i
  have hglinear (i : Fin n) (x : E) : (g i).toAffineMap.linear x = g i x - g i 0 := by
    simpa using (g i).toAffineMap.linear_apply_vsub x 0
  have hgcont (i : Fin n) : Continuous ((g i).toAffineMap.linear : E → ℝ) := by
    rw [funext (hglinear i)]
    exact (g i).continuous.sub continuous_const
  have hvanish (i : Fin n) (hi : g i 0 = 0) (x : E) : g i x = 0 := by
    have hnonpos (y : E) : g i y ≤ 0 := by
      obtain ⟨r, hr, z, hz, rfl⟩ := habs.gauge_set_nonempty (x := y)
      have hzi : g i z ≤ 0 := by rw [hP] at hz; exact hz i
      have heq : g i (r • z) = r * g i z := by
        rw [← sub_zero (g i (r • z)), ← hi, ← hglinear, map_smul,
          smul_eq_mul, hglinear, hi, sub_zero]
      rw [heq]
      exact mul_nonpos_of_nonneg_of_nonpos hr.le hzi
    have hneg := hnonpos (-x)
    have heq : g i (-x) = -g i x := by
      rw [← sub_zero (g i (-x)), ← hi, ← hglinear, map_neg,
        hglinear, hi, sub_zero]
    rw [heq] at hneg
    exact le_antisymm (hnonpos x) (by linarith)
  let L (i : Fin n) : E →L[ℝ] ℝ :=
    (-g i 0)⁻¹ • (⟨(g i).toAffineMap.linear, hgcont i⟩ : E →L[ℝ] ℝ)
  refine ⟨n, L, ?_⟩
  ext x
  rw [hP]
  change (∀ i, g i x ≤ 0) ↔ ∀ i, L i x ≤ 1
  refine forall_congr' fun i => ?_
  by_cases hi : g i 0 = 0
  · simp [L, hi, hvanish i hi x]
  · have hpos : 0 < -g i 0 := neg_pos.mpr ((hgzero i).lt_of_ne hi)
    change (g i x ≤ 0) ↔ (-g i 0)⁻¹ * (g i).toAffineMap.linear x ≤ 1
    rw [hglinear, inv_mul_le_iff₀ hpos]
    constructor <;> intro h <;> linarith

private theorem exists_neg_infAffine_gauge {n : ℕ} (L : Fin n → E →L[ℝ] ℝ)
    (hnormalized : P = {x | ∀ i, L i x ≤ 1}) :
    ∃ A : Option (Fin n) → E →ᴬ[ℝ] ℝ, ∀ x,
      gauge P x = -Finset.univ.inf' Finset.univ_nonempty (fun i => A i x) := by
  classical
  have hP : IsConvexPolyhedron P := by
    refine isConvexPolyhedron_iff.mpr ⟨n, fun i => (L i).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ E 1, ?_⟩
    rw [hnormalized]
    ext x
    change (∀ i, L i x ≤ 1) ↔ ∀ i, L i x - 1 ≤ 0
    simp only [sub_nonpos]
  have hzero : P ∈ 𝓝 (0 : E) := by
    let U := ⋂ i, {x | L i x < 1}
    have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
      isOpen_lt (L i).continuous continuous_const
    refine mem_of_superset (hU.mem_nhds (by simp [U])) ?_
    rw [hnormalized]
    exact fun x hx i => (Set.mem_iInter.1 hx i).le
  have hunit {y : E} : gauge P y ≤ 1 ↔ y ∈ P := by
    refine ⟨fun hy => ?_, gauge_le_one_of_mem⟩
    have hyclosure := mem_closure_of_gauge_le_one hP.convex (mem_of_mem_nhds hzero)
      (absorbent_nhds_zero hzero) hy
    rwa [hP.isClosed.closure_eq] at hyclosure
  let A : Option (Fin n) → E →ᴬ[ℝ] ℝ :=
    Option.elim' 0 (fun i => -(L i).toContinuousAffineMap)
  refine ⟨A, fun x => ?_⟩
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i => A i x)
  change gauge P x = -m
  have hnonneg : 0 ≤ -m := by
    rw [neg_nonneg]
    change m ≤ A none x
    exact Finset.inf'_le (fun i => A i x) (Finset.mem_univ none)
  have hsublevel (r : ℝ) (hr : 0 < r) : gauge P x ≤ r ↔ -m ≤ r := by
    calc
      gauge P x ≤ r ↔ gauge P (r⁻¹ • x) ≤ 1 := by
        rw [gauge_smul_of_nonneg (inv_nonneg.2 hr.le), smul_eq_mul, inv_mul_le_iff₀ hr, mul_one]
      _ ↔ -m ≤ r := by
        rw [hunit, hnormalized, neg_le]
        change (∀ i, L i (r⁻¹ • x) ≤ 1) ↔ -r ≤ m
        simp [m, A, Option.forall, smul_eq_mul, inv_mul_le_iff₀ hr, hr.le]
  -- Comparing positive sublevels also handles points where the gauge vanishes.
  exact le_antisymm
    (le_of_forall_gt_imp_ge_of_dense fun r hr => (hsublevel r (hnonneg.trans_lt hr)).2 hr.le)
    (le_of_forall_gt_imp_ge_of_dense fun r hr =>
      (hsublevel r ((gauge_nonneg x).trans_lt hr)).1 hr.le)

/-- The gauge of a polyhedral neighbourhood of zero is piecewise linear everywhere.
No boundedness or finite-dimensionality assumption is needed. -/
theorem IsConvexPolyhedron.isPLOn_gauge (hP : IsConvexPolyhedron P)
    (hzero : P ∈ 𝓝 (0 : E)) : IsPLOn (gauge P) univ := by
  classical
  obtain ⟨n, L, hnormalized⟩ := exists_normalized_halfspaces hP hzero
  obtain ⟨A, hformula⟩ := exists_neg_infAffine_gauge L hnormalized
  let N : ℝ →ᴬ[ℝ] ℝ := (-ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
  exact ((isPLOn_continuousAffineMap N univ).comp
    (Finset.isPLOn_infAffine Finset.univ Finset.univ_nonempty A)
    (mapsTo_univ _ _)).congr fun x _ => hformula x

/-- The gauge of a convex polyhedron centred at an interior point gives a piecewise-linear
radial coordinate on the whole ambient space. -/
theorem IsConvexPolyhedron.isPLOn_gauge_preimage_add_sub [ContinuousConstVAdd E E]
    (hP : IsConvexPolyhedron P) {p : E} (hp : P ∈ 𝓝 p) :
    IsPLOn (fun x => gauge ((p + ·) ⁻¹' P) (x - p)) univ := by
  let A := ContinuousAffineEquiv.constVAdd ℝ E p
  have hA₀ : A 0 = p := add_zero p
  have hzero : A ⁻¹' P ∈ 𝓝 (0 : E) :=
    A.continuous.continuousAt.preimage_mem_nhds (hA₀.symm ▸ hp)
  refine (((hP.preimage A.toContinuousAffineMap).isPLOn_gauge hzero).comp
    (isPLOn_continuousAffineMap A.symm.toContinuousAffineMap univ) (mapsTo_univ _ _)).congr ?_
  intro x _
  change gauge (A ⁻¹' P) (x - p) = gauge (A ⁻¹' P) (-p + x)
  rw [sub_eq_add_neg, add_comm x]

end TauCeti
