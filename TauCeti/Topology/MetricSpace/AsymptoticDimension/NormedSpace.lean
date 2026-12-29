/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TauCeti.Topology.MetricSpace.AsymptoticDimension.Basic
public import TauCeti.Topology.MetricSpace.Coarse.QuasiIsometry
import TauCeti.Analysis.Convex.ClosedCover
import TauCeti.Topology.MetricSpace.AsymptoticDimension.CoarseEmbedding
import TauCeti.Topology.MetricSpace.AsymptoticDimension.Product

/-!
# The asymptotic dimension of Euclidean spaces and lattices

A finite-dimensional real normed space `E` has asymptotic dimension `Module.finrank ℝ E`, and so
does the lattice `ℤⁿ` in `ℝⁿ`. In particular the dimension of a finite-dimensional real normed
space is a quasi-isometry invariant.

The upper bound is the product theorem, as `E` is bi-Lipschitz to a power of the real line. The
lower bound is Lebesgue's covering theorem
(`TauCeti.exists_injective_forall_mem_of_convexHull_subset_iUnion`). A colouring of `E` with
`m + 1` colours by bounded patches covers a simplex so large that no patch meets all its facets, so
some point lies in the closures of `finrank ℝ E + 1` patches. Two patches of one colour are a
definite distance apart, so these patches have different colours.

## Main statements

* `Metric.asdim_eq_finrank`: `asdim E = finrank ℝ E`.
* `Metric.quasiIsometric_iff_finrank_eq`: finite-dimensional real normed spaces are quasi-isometric
  if and only if they have the same dimension.
* `Metric.asdim_pi_int`: the lattice `ι → ℤ` has asymptotic dimension the cardinality of `ι`.

## References

* G. Bell and A. Dranishnikov, *Asymptotic dimension*, Topology Appl. 155 (2008), 1265–1296.
* G. Bell, *Asymptotic dimension*, Office Hour 11 of M. Clay and D. Margalit (eds.),
  *Office Hours with a Geometric Group Theorist*, Princeton University Press (2017).
-/

public section

open Function Module Set
open scoped NNReal Topology

namespace Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-! ### Linear equivalences -/

/-- Real normed spaces related by a continuous linear equivalence are quasi-isometric. -/
theorem _root_.ContinuousLinearEquiv.quasiIsometric (e : E ≃L[ℝ] F) : QuasiIsometric E F := by
  let L : ℝ := max 1 (max ‖(e : E →L[ℝ] F)‖ ‖(e.symm : F →L[ℝ] E)‖)
  refine (CoarseInverseWith.quasiIsometryWith (L := L) (C := 0) (f := e) (g := e.symm)
    (coarseInverseWith_iff.2 ⟨by simp, by simp⟩) ?_ ?_).quasiIsometric <;>
    refine coarseLipschitzWith_iff.2 ⟨le_max_left _ _, le_rfl, fun x y ↦ ?_⟩ <;>
    rw [add_zero]
  · refine ((e : E →L[ℝ] F).dist_le_opNorm x y).trans ?_
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  · refine ((e.symm : F →L[ℝ] E).dist_le_opNorm x y).trans ?_
    gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)

/-! ### The lower bound -/

/-- Every finite-dimensional real normed space contains simplices so large that no set of diameter
at most `D` meets all the facets. -/
private theorem exists_affineBasis_forall_exists_disjoint [FiniteDimensional ℝ E] (D : ℝ) :
    ∃ b : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E, ∀ s : Set E,
      (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) → ∃ i, Disjoint s (convexHull ℝ (b '' {i}ᶜ)) := by
  obtain ⟨b₀⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (k := ℝ) (P := E)
    (Fintype.card_fin (finrank ℝ E + 1))
  choose K hK using fun i ↦ (b₀.coord i).lipschitzWith_of_finiteDimensional
  -- Dilate the simplex by a factor `R` which is large compared to the Lipschitz constants of the
  -- barycentric coordinates.
  obtain ⟨R, hR⟩ := exists_gt (max 0 (∑ i, K i * D))
  obtain ⟨hR₀, hRD⟩ := max_lt_iff.1 hR
  refine ⟨Units.mk0 R hR₀.ne' • b₀, fun s hs ↦ ?_⟩
  by_contra! h
  choose y hys hy using fun i ↦ not_disjoint_iff.1 (h i)
  have hcoord (i) : b₀.coord i (R⁻¹ • y i) = 0 := by
    refine convexHull_min (t := {x | b₀.coord i (R⁻¹ • x) = 0}) ?_ ?_ (hy i)
    · rintro _ ⟨k, hk, rfl⟩
      simp [Units.smul_def, smul_smul, hR₀.ne', b₀.coord_apply_ne (Ne.symm hk)]
    · exact (convex_singleton (0 : ℝ)).affine_preimage
        ((b₀.coord i).comp (LinearMap.lsmul ℝ E R⁻¹).toAffineMap)
  -- The barycentric coordinates of a point of `s` are too small to have sum `1`.
  have hsum := b₀.sum_coord_apply_eq_one (R⁻¹ • y 0)
  have hle (i) : b₀.coord i (R⁻¹ • y 0) ≤ R⁻¹ * (K i * D) := by
    calc b₀.coord i (R⁻¹ • y 0) ≤ dist (b₀.coord i (R⁻¹ • y 0)) (b₀.coord i (R⁻¹ • y i)) := by
          rw [hcoord, dist_zero_right]
          exact Real.le_norm_self _
      _ ≤ K i * dist (R⁻¹ • y 0) (R⁻¹ • y i) := (hK i).dist_le_mul _ _
      _ = R⁻¹ * (K i * dist (y 0) (y i)) := by
          rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hR₀.le)]
          ring
      _ ≤ R⁻¹ * (K i * D) := by
          gcongr
          exact hs _ (hys 0) _ (hys i)
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle i
  rw [hsum, ← Finset.mul_sum, ← div_eq_inv_mul, one_le_div hR₀] at this
  exact this.not_gt hRD

/-- The dimension of a real normed space is a lower bound for its asymptotic dimension. The
dimension `finrank ℝ E` is `0` if `E` is infinite-dimensional. -/
theorem AsdimLE.finrank_le {m : ℕ} (h : AsdimLE E m) : finrank ℝ E ≤ m := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · simp [finrank_of_not_finite hE]
  obtain ⟨c, hc, hdim⟩ := asdimLE_iff.1 h 1
  obtain ⟨D, 𝒰, hcov, hD, hdisj⟩ := forall_hasDimZeroAtScale_iff.1 hdim
  obtain ⟨b, hb⟩ := exists_affineBasis_forall_exists_disjoint (E := E) D
  let C : (Σ i, 𝒰 i) → Set E := fun p ↦ p.2
  -- Two patches of one colour with points within `1 / 2` of a common point coincide.
  have hfst {p q : Σ i, 𝒰 i} (hpq : p.1 = q.1) {x : E}
      (hp : (C p ∩ ball x (1 / 2)).Nonempty) (hq : (C q ∩ ball x (1 / 2)).Nonempty) : p = q := by
    obtain ⟨i, U, hU⟩ := p
    obtain ⟨_, V, hV⟩ := q
    obtain rfl : i = _ := hpq
    obtain ⟨u, hu, hxu⟩ := hp
    obtain ⟨v, hv, hxv⟩ := hq
    by_contra hne
    have huv : ((1 : ℝ≥0) : ℝ) < dist u v :=
      hdisj i hU hV (fun h ↦ hne (by subst h; rfl)) u hu v hv
    have := dist_triangle_right u v x
    rw [mem_ball] at hxu hxv
    rw [NNReal.coe_one] at huv
    linarith
  have hlf : LocallyFinite C := fun x ↦
    ⟨ball x (1 / 2), ball_mem_nhds x (by norm_num), .of_injOn (f := Sigma.fst)
      (mapsTo_univ _ _) (fun _ hp _ hq hpq ↦ hfst hpq hp hq) finite_univ⟩
  obtain ⟨x, -, j, hj, hx⟩ :=
    TauCeti.exists_injective_forall_mem_of_convexHull_subset_iUnion (a := b)
      hlf.closure (fun _ ↦ isClosed_closure) (fun x _ ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hc.ge (mem_univ x))
        obtain ⟨U, hU, hxU⟩ := hcov i hi
        exact mem_iUnion.2 ⟨⟨i, U, hU⟩, subset_closure hxU⟩)
      fun p ↦ hb _ fun y hy z hz ↦ isClosed_Iic.closure_eq.le <|
        map_mem_closure₂ continuous_dist hy hz (hD p.1 p.2 p.2.property)
  -- The patches found have different colours.
  have hinj : Injective fun i ↦ (j i).1 := fun i k hik ↦ hj <| by
    have hmem (i) : (C (j i) ∩ ball x (1 / 2)).Nonempty := by
      rw [inter_comm]
      exact mem_closure_iff_nhds.1 (hx i) _ (ball_mem_nhds x (by norm_num))
    exact hfst hik (hmem i) (hmem k)
  simpa using Fintype.card_le_of_injective _ hinj

/-! ### Euclidean spaces and lattices -/

/-- **The asymptotic dimension of a finite-dimensional real normed space** is its dimension. -/
@[simp]
theorem asdim_eq_finrank [FiniteDimensional ℝ E] : asdim E = finrank ℝ E := by
  refine le_antisymm ?_ ?_
  · have e : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) := .ofFinrankEq (by simp)
    rw [e.quasiIsometric.asdim_eq]
    exact asdim_pi_le.trans (by simp)
  · obtain h | h := eq_or_ne (asdim E) ⊤
    · simp [h]
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
      rw [← hm]
      exact_mod_cast (asdim_le_iff.1 hm.ge).finrank_le

/-- Finite-dimensional real normed spaces are quasi-isometric if and only if they have the same
dimension. -/
theorem quasiIsometric_iff_finrank_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    QuasiIsometric E F ↔ finrank ℝ E = finrank ℝ F :=
  ⟨fun h ↦ by simpa using h.asdim_eq, fun h ↦ (ContinuousLinearEquiv.ofFinrankEq h).quasiIsometric⟩

/-- **The asymptotic dimension of a lattice** `ι → ℤ` is its rank. -/
@[simp]
theorem asdim_pi_int {ι : Type*} [Fintype ι] : asdim (ι → ℤ) = Fintype.card ι := by
  have h : IsCoarseEquivalence fun (v : ι → ℤ) i ↦ (v i : ℝ) := by
    refine isCoarseEquivalence_iff.2 ⟨Isometry.isCoarseEmbedding
      (.piMap (fun _ ↦ Int.cast) fun _ ↦ Real.isometry_intCast), 1 / 2, fun y ↦ ?_⟩
    choose n hn using fun i ↦ exists_dist_intCast_le (y i)
    exact ⟨n, (dist_pi_le_iff (by norm_num)).2 hn⟩
  rw [h.asdim_eq, asdim_eq_finrank, finrank_fintype_fun_eq_card]

end Metric
